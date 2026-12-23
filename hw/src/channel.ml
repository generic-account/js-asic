(* Frame buffer: a FIFO of words between the host (register bus, via the
   SPI port) and one engine, in one single-port SRAM, that the engine can
   read again (rewind) until it commits. The protocol language's FIFOs of
   more than 16 entries use it (dsl/src/proto.mli: bits ~depth, stream).
   One instance per direction.

   Parameters (functor [Make]):
     entries    SRAM rows of 16 bits: a power of two, 4..2048 (the TT
                macros have 256, 512 or 1024; fewer rows are for proofs)
     width      word bits, 1..256. Words of <= 8 bits go two to a row
                (low byte first); wider ones take k = ceil(width / 16)
                rows, entry j (bits 16j..16j+15) in the j-th
     depth      words held at most, 1 .. capacity (2 * entries, or
                entries / k)
     direction  From_host: the host writes, the engine reads
                To_host: the engine writes, the host reads
     base       register bus address of offset 0

   Engine side. Outputs are combinational, from the state before the edge.
     data_out   From_host: the word at the cursor (the oldest not taken),
                while [ready], else 0; [take] samples it in its cycle
     ready      From_host: data_out is that word, all k entries
     take       take it; without [ready], ignored (underrun)
     commit     remove the words taken (with [take], that one too)
     rewind     untake them all: [data_out] is the oldest word again in the
                next cycle; wins over [commit], and undoes a [take] with it
     push       To_host: add entry [data_in] (16 bits; <= 8-bit words: the
                word) to the word being written: a word's k entries in
                order, entry 0 first. Entry 0 finding no room drops the
                word (overflow; its other entries are ignored).
     level      whole words held (not removed; taken ones count);
                available: not taken; room: depth - level - (1 while a
                word is being written). [has_data o ~words] (level >=
                words: taken, uncommitted words count) and [has_room o
                ~words] are the language's tests. A word counts, and can
                be read, from the cycle after its last entry: all at once.
   To_host takes at the host's reads: there level = available.

   Host side: register bus (Reg_bus), offsets from [base]; others read 0.
     | offset | read                         | write                    |
     | 0      | DATA: To_host's next byte    | DATA: From_host's byte   |
     | 1, 2   | level, words, low byte first |                          |
     | 3, 4   | room, words, low byte first  |                          |
     | 5      | status: bit 0 overflow,      | 1s clear bits 0, 1       |
     |        | 1 underrun, 2 inside a word  |                          |
   A DATA strobe moves one byte. A word is ceil(width / 8) bytes, low byte
   first (entry j: bytes 2j, 2j + 1; bits past width read 0). Writes: room is decided at a word's
   first byte (none: the word drops). Counts are live (no snapshot across
   their two bytes). A DATA read with nothing to read gives 0 (underrun).
   Errors are sticky until cleared.

   No waiting, no polling. The reader (the engine From_host, the host
   To_host) holds the entries it shows (From_host: the cursor's word;
   To_host: the entry of the host's next byte) and wins the SRAM port: it
   fetches the next entry in the cycle it moves on (a take, the host's
   last byte of an entry), one entry a cycle, or takes it from the writer
   as it is written. The writer's entry goes to the SRAM in its cycle, or
   waits in a 1-entry queue while the reader fetches (read from there if
   the reader wants it). A rewind needs no fetch: the oldest word is kept
   in a register while words are taken. Contract (formal props assume it):
     - the host: DATA strobes >= 32 cycles apart (Host_spi strobes on the
       8th SCLK rise of a byte, rises >= 4 cycles apart);
     - the engine: at most one entry a cycle: From_host, takes >= k
       cycles apart (busy: a take's cycle and the k - 1 after it); To_host,
       a push an entry (busy: its cycle); and busy at most 16 cycles
       running.
   Then:
     - a write is accepted iff there is room; no entry waits in the queue
       more than 17 cycles, so none is lost;
     - the host never waits: DATA's next byte shows in the cycle after a
       strobe, on rdata 2 cycles after it (the earliest Host_spi shows its
       bit 7);
     - the engine never waits: [ready] whenever available <> 0, from k
       cycles after its last take (at once after a rewind), so a ready
       pop of a word right after one of 1 entry, and a restarted stream's
       first take, are fine;
     - overflow and underrun mean misuse only: writing into a full buffer,
       reading an empty one (or breaking the contract: an entry lost sets
       overflow).
   So the host reads room or level once per frame, then moves the whole
   frame byte after byte with no status reads. Who keeps the engine's
   part: a stream moves one word per word time, >= its bits / lanes
   cycles (a bit takes >= 4 cycles on period and clocked lines, >= 1 on
   pulses ones), so a word of k entries takes >= k cycles unless 1-cycle
   bits on lanes carry it; pops and pushes are run steps, 1 cycle per 16
   bits: two pops or pushes of words of k >= 2 entries closer than k
   cycles, or more than 16 busy cycles running, the checker must rule out
   on a frame-buffer channel.

   Implementation. Positions are units (a row; a byte lane for <= 8-bit
   words) modulo 2 * units (the extra bit tells full from empty): head
   (oldest word), cursor (From_host: next to take), tail (the word being
   written); a word is k consecutive units. Counts of words held and
   taken. The reader's window (k entries, or 1) fills in order from the
   SRAM (the entry arrives the cycle after its fetch and shows at once),
   the queue, or the writer's entry of the cycle, as far as entries are
   written. The SRAM sees whole byte masks only, and never a read with a
   write. *)
open! Base
open Hardcaml
open Signal

type direction = From_host | To_host

(* Internal state, for the properties. *)
type monitor =
  { head : Signal.t
  ; cursor : Signal.t (* From_host; To_host: the unit of the host's next byte *)
  ; tail : Signal.t
  ; puts : Signal.t (* units written: tail + the entries of the word being written *)
  ; window : Signal.t list (* entries as registered *)
  ; shown : Signal.t list (* entries as shown (the arriving one from the SRAM) *)
  ; fill : Signal.t (* window entries filled or arriving *)
  ; fetched : Signal.t
  ; first : Signal.t list
  ; pending : Signal.t
  ; queued_unit : Signal.t
  ; queued : Signal.t
  ; fetch : Signal.t
  ; lost : Signal.t (* the writer's entry found the port and the queue taken *)
  ; wpos : Signal.t (* the writer's byte (From_host) / entry (To_host) in its word *)
  ; drop : Signal.t
  ; low : Signal.t (* From_host, words > 8 bits: an entry's first byte *)
  ; hb : Signal.t (* To_host: the host's byte in the head word *)
  ; overflow : Signal.t
  ; underrun : Signal.t
  }

module type Config = sig
  val entries : int
  val width : int
  val depth : int
  val direction : direction
  val base : int
end

module Make (C : Config) = struct
  let packed = C.width <= 8
  let k = if packed then 1 else (C.width + 15) / 16
  let units = if packed then 2 * C.entries else C.entries
  let capacity = units / k

  let () =
    if C.entries < 4 || C.entries > 2048 || not (Int.is_pow2 C.entries)
    then invalid_arg "Channel: entries";
    if C.width < 1 || C.width > 256 then invalid_arg "Channel: width";
    if C.depth < 1 || C.depth > capacity then invalid_arg "Channel: depth";
    if C.base < 0 || C.base > 65530 then invalid_arg "Channel: base"
  ;;

  let tx = match C.direction with From_host -> true | To_host -> false
  let entry_width = if packed then C.width else 16
  let bytes = (C.width + 7) / 8
  let bits = num_bits_to_represent C.depth
  let ub = Int.ceil_log2 units + 1
  let window_entries = if tx then k else 1
  let fb = num_bits_to_represent window_entries
  let entry_bits j = if packed then C.width else Int.min 16 (C.width - (16 * j))

  module I = struct
    type 'a t =
      { clock : 'a
      ; clear : 'a
      ; bus : 'a Reg_bus.Master.t [@rtlprefix "bus_"]
      ; take : 'a
      ; commit : 'a
      ; rewind : 'a
      ; push : 'a
      ; data_in : 'a [@bits entry_width]
      }
    [@@deriving hardcaml]
  end

  module O = struct
    type 'a t =
      { bus : 'a Reg_bus.Slave.t [@rtlprefix "bus_"]
      ; data_out : 'a [@bits C.width]
      ; ready : 'a
      ; level : 'a [@bits bits]
      ; available : 'a [@bits bits]
      ; room : 'a [@bits bits]
      }
    [@@deriving hardcaml]
  end

  let enough n words =
    let w = Int.max bits (width words) in
    uresize n w >=: uresize words w
  ;;

  let has_data (o : _ O.t) ~words = enough o.level words
  let has_room (o : _ O.t) ~words = enough o.room words
  let counter n = Int.max 1 (num_bits_to_represent (n - 1))

  let create_with_monitor ram (i : _ I.t) =
    let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
    let bus = i.bus in
    let at n = bus.addr ==:. C.base + n in
    let plus p n = p +: uresize n ub in
    let head = wire ub and cursor = wire ub and tail = wire ub in
    let words = wire bits and taken = wire bits in
    (* The writer: the host's bytes From_host, the engine's entries To_host;
       [wpos] the byte / entry of the word being written. *)
    let wn = if tx then bytes else k in
    let wpos = wire (counter wn) and drop = wire 1 in
    let wfirst = wpos ==:. 0 and wlast = wpos ==:. wn - 1 in
    let open_ = ~:wfirst &: ~:drop in
    let room = of_int ~width:bits C.depth -: words -: uresize open_ bits in
    let access = at 0 &: (if tx then bus.write else bus.read) in
    let wstrobe = if tx then access else i.push in
    let accept = wstrobe &: mux2 wfirst (room <>:. 0) ~:drop in
    let complete = accept &: wlast in
    if wn > 1
    then (
      wpos <== reg spec ~enable:wstrobe (mux2 wlast (zero (width wpos)) (wpos +:. 1));
      drop <== reg spec ~enable:(wstrobe &: wfirst) ~:accept)
    else (
      wpos <== zero (width wpos);
      drop <== gnd);
    (* the entry written this cycle, and entries written of the open word *)
    let low = if tx && not packed then reg spec ~enable:accept bus.wdata else zero 8 in
    let put, put_j, put_data, written =
      if not tx
      then accept, wpos, i.data_in, mux2 open_ wpos (zero (width wpos))
      else if packed
      then accept, gnd, sel_bottom bus.wdata C.width, gnd
      else (
        let odd = lsb wpos in
        let j = srl wpos 1 in
        ( accept &: (odd |: wlast)
        , j
        , mux2 odd (bus.wdata @: low) (uresize bus.wdata 16)
        , mux2 open_ j (zero (width j)) ))
    in
    let put_u = plus tail put_j in
    let puts = plus tail written in
    tail <== reg spec (mux2 complete (tail +:. k) tail);
    (* The reader. *)
    let f = wire fb and fetched = wire 1 in
    let window = List.init window_entries ~f:(fun _ -> wire entry_width) in
    let dout = wire 16 and lane = wire 1 in
    let arriving = if packed then sel_bottom (mux2 lane (sel_top dout 8) (sel_bottom dout 8)) C.width else dout in
    let shown =
      List.mapi window ~f:(fun e w -> mux2 (fetched &: (f ==:. e + 1)) arriving w)
    in
    let ready = f ==:. window_entries in
    let available = words -: taken in
    (* moves: [base'] the window's unit next cycle, [fill0] its entries kept *)
    let removed, base', fill0, rewinding, take_ok, underrun_event, hb_info =
      if tx
      then (
        let take_ok = i.take &: ready &: (available <>:. 0) in
        let removing = i.commit &: ~:(i.rewind) in
        let after = mux2 take_ok (cursor +:. k) cursor in
        let rewinding = i.rewind &: (cursor <>: head) in
        let base' = mux2 i.rewind head after in
        cursor <== reg spec base';
        head <== reg spec (mux2 removing after head);
        taken
        <== reg spec (mux2 (i.rewind |: i.commit) (zero bits) (taken +: uresize take_ok bits));
        let removed = mux2 removing (taken +: uresize take_ok bits) (zero bits) in
        let fill0 =
          mux2 rewinding (of_int ~width:fb k) (mux2 (take_ok &: ~:(i.rewind)) (zero fb) f)
        in
        removed, base', fill0, rewinding, take_ok, i.take &: ~:ready &: ~:(i.rewind), None)
      else (
        (* the host reads: [hb] its byte of the head word, [cursor] its unit *)
        let hb = wire (counter bytes) in
        let valid = (words <>:. 0) &: ready in
        let transfer = access &: valid in
        let wend = transfer &: (hb ==:. bytes - 1) in
        let boundary = transfer &: (if packed then vdd else lsb hb |: (hb ==:. bytes - 1)) in
        if bytes > 1
        then hb <== reg spec ~enable:transfer (mux2 wend (zero (width hb)) (hb +:. 1))
        else hb <== zero (width hb);
        let base' = mux2 boundary (cursor +:. 1) cursor in
        cursor <== reg spec base';
        head <== reg spec (mux2 wend (head +:. k) head);
        taken <== zero bits;
        ( uresize wend bits
        , base'
        , mux2 boundary (zero fb) f
        , gnd
        , gnd
        , access &: ~:valid
        , Some (hb, valid) ))
    in
    words <== reg spec (words +: uresize complete bits -: removed);
    (* fill the window's next entry: from the writer's entry of the cycle,
       the queue, or the SRAM, if it is written *)
    let pending = wire 1 and queued_unit = wire ub and queued = wire entry_width in
    let want = uresize fill0 ub in
    let want_u = base' +: want in
    let dist p = p -: head in
    let needed = fill0 <:. window_entries in
    let fresh = put &: (put_u ==: want_u) in
    let hit = pending &: (queued_unit ==: want_u) in
    let fill = needed &: ((dist want_u <: dist puts) |: fresh) in
    let forward = fill &: (fresh |: hit) in
    let fetch = fill &: ~:forward in
    let forwarded = mux2 fresh put_data queued in
    f <== reg spec (fill0 +: uresize fill fb);
    fetched <== reg spec fetch;
    lane <== reg spec (lsb want_u);
    let first =
      List.map shown ~f:(fun s -> if tx then reg spec ~enable:(cursor ==: head) s else zero (width s))
    in
    List.iteri window ~f:(fun e w ->
      let next =
        mux2
          rewinding
          (List.nth_exn first e)
          (mux2
             (forward &: (fill0 ==:. e))
             forwarded
             (mux2 (fetched &: (f ==:. e + 1)) arriving w))
      in
      w <== reg spec next);
    (* the writer's entry: to the SRAM now, or into the queue *)
    let store = pending &: ~:fetch in
    let direct = put &: ~:fetch &: ~:pending in
    let lost = put &: pending &: fetch in
    let enqueue = put &: ~:direct &: ~:lost in
    pending <== reg spec (enqueue |: (pending &: fetch));
    queued_unit <== reg spec ~enable:enqueue put_u;
    queued <== reg spec ~enable:enqueue put_data;
    let addr = mux2 fetch want_u (mux2 store queued_unit put_u) in
    let din = mux2 store queued put_data in
    let row = select addr (ub - 2) (if packed then 1 else 0) in
    dout
    <== ram
          { Sram.a_clk = i.clock
          ; a_men = fetch |: store |: direct
          ; a_ren = fetch
          ; a_wen = store |: direct
          ; a_addr = row
          ; a_din = (if packed then uresize din 8 @: uresize din 8 else din)
          ; a_bm =
              (if packed
               then mux2 (lsb addr) (of_int ~width:16 0xff00) (of_int ~width:16 0x00ff)
               else ones 16)
          };
    let data_out =
      if tx then mux2 ready (sel_bottom (concat_lsb shown) C.width) (zero C.width) else zero C.width
    in
    (* The host's registers. *)
    let sticky n event =
      reg_fb spec ~width:1 ~f:(fun q -> event |: (q &: ~:(bus.write &: at 5 &: bit bus.wdata n)))
    in
    let overflow = sticky 0 ((wstrobe &: wfirst &: ~:accept) |: lost) in
    let underrun = sticky 1 underrun_event in
    let inside, byte =
      match hb_info with
      | None -> wpos <>:. 0, zero 8
      | Some (hb, valid) ->
        let e = List.hd_exn shown in
        let b = if packed then uresize e 8 else mux2 (lsb hb) (sel_top e 8) (sel_bottom e 8) in
        (* the last byte's bits past [width] read 0 *)
        let b =
          if packed || C.width % 8 = 0
          then b
          else mux2 (hb ==:. bytes - 1) (b &: of_int ~width:8 ((1 lsl (C.width % 8)) - 1)) b
        in
        hb <>:. 0, mux2 valid b (zero 8)
    in
    let bytes_of n = [ select (uresize n 16) 7 0; select (uresize n 16) 15 8 ] in
    let regs =
      [ byte ]
      @ bytes_of words
      @ bytes_of room
      @ [ zero 5 @: inside @: underrun @: overflow ]
    in
    let rdata = List.foldi regs ~init:(zero 8) ~f:(fun n acc d -> mux2 (at n) d acc) in
    ignore take_ok;
    let hb = match hb_info with None -> gnd | Some (hb, _) -> hb in
    ( { O.bus = { rdata = reg spec rdata }; data_out; ready; level = words; available; room }
    , { head; cursor; tail; puts; window; shown; fill = f; fetched; first; pending; queued_unit
      ; queued; fetch; lost; overflow; underrun; wpos; drop; low; hb } )
  ;;

  let create_with_sram ram i = fst (create_with_monitor ram i)
  let create i = create_with_sram Sram.model i
end
