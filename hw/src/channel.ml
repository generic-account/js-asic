(* Frame buffer: a FIFO of words between the host (register bus, via the
   SPI port) and one engine, in one single-port SRAM, that the engine can
   read again (rewind) until it commits. The protocol language's FIFOs of
   more than 16 entries use it (dsl/src/proto.mli: bits ~depth, stream).
   One instance per direction.

   Parameters (functor [Make]):
     entries    SRAM rows: a power of two, 4..2048 (the TT macros have 256,
                512 or 1024 rows of 16 bits; fewer rows are for the proofs)
     width      8: two words per row, low byte first; 16: one word per row
     direction  From_host: the host writes, the engine reads
                To_host: the engine writes, the host reads
     base       register bus address of offset 0
   Capacity: entries words of 16 bits, or 2 * entries of 8 bits.

   Engine side. Outputs are combinational, from the state before the edge.
     data_out   From_host: the oldest word not taken, 0 if none; the engine
                samples it in the cycle it asserts [read]
     read       take that word; with none, ignored (underrun)
     commit     remove the words taken (with [read], that one too)
     rewind     untake them all: [data_out] is the oldest word again in the
                next cycle; wins over [commit], and undoes a [read] with it
     push       To_host: add [data_in]; dropped when full (overflow)
     level      words held (not removed); available: not taken; room:
                capacity - level. [has_data o ~words], [has_room o ~words]
                are the language's tests.
   To_host takes at the host's reads: there level = available.

   Host side: register bus (Reg_bus), offsets from [base]; others read 0.
     | offset | read                         | write                    |
     | 0      | DATA: To_host's next byte    | DATA: From_host's byte   |
     | 1, 2   | level, words, low byte first |                          |
     | 3, 4   | room, words, low byte first  |                          |
     | 5      | status: bit 0 overflow,      | 1s clear bits 0, 1       |
     |        | 1 underrun, 2 high byte next |                          |
   A DATA strobe moves one byte. 16-bit words go low byte first and move
   as a whole on the high byte. Counts are live (no snapshot across their
   two bytes). A DATA read with nothing to read gives 0 (underrun). Errors
   are sticky until cleared.

   No waiting, no polling. The reader's fetch of its next word wins the
   SRAM port. The writer's word waits in a 1-entry queue (forwarded to the
   reader if it wants it meanwhile). A rewind needs no fetch: the oldest
   word is kept in a register while words are taken. Contract (formal
   props assume it): the writer writes at most every other cycle, and the
   reader takes (read without rewind, or DATA read) at most every other
   cycle. Then:
     - a write is accepted iff there is room, and reaches the SRAM 1 or 2
       cycles after its strobe (the queue never waits 2 cycles running);
     - the reader never waits: the next word shows in the cycle after a
       take, so on DATA's rdata 2 cycles after the strobe: the earliest
       Host_spi shows its bit 7;
     - overflow and underrun mean misuse only: writing into a full buffer,
       reading an empty one (or breaking the contract).
   So the host reads room or level once per frame, then moves the whole
   frame byte after byte with no status reads. Who keeps the contract:
     - the host: Host_spi strobes on the 8th SCLK rise of a byte, rises
       >= 4 cycles apart (phases >= 2), so >= 32 cycles between strobes;
     - the engine: a stream reads or pushes one word per word time, and
       a bit takes >= 4 cycles on period and clocked lines (more on
       clocked_by), >= 1 on pulses ones; so a word takes >= 2 cycles
       unless one 1-cycle bit carries it all (pulses, lanes). A rewind (cut off, lost
       arbitration) costs no port cycle, so a restarted stream's first
       read is fine. Not kept by the language today: pop and push steps,
       which can run in consecutive cycles, and words under 2 cycles;
       the checker must rule them out on a frame-buffer channel.

   Implementation. Pointers count words modulo 2 * capacity (the extra bit
   tells full from empty): head (oldest), cursor (next to take), tail
   (next free). The word at cursor is kept in [held], or comes from the
   SRAM the cycle after a fetch ([front]). A cursor move fetches unless
   the word is the queued one, a fresh write (forwarded) or the head after
   a rewind ([first]). The SRAM sees whole byte masks only, and never a
   read with a write. *)
open! Base
open Hardcaml
open Signal

type direction = From_host | To_host

(* Internal state, for the properties. *)
type monitor =
  { head : Signal.t
  ; cursor : Signal.t
  ; tail : Signal.t
  ; pending : Signal.t
  ; store : Signal.t
  ; queued : Signal.t
  ; first : Signal.t
  ; front : Signal.t
  ; fetched : Signal.t
  ; overflow : Signal.t
  ; underrun : Signal.t
  }

module type Config = sig
  val entries : int
  val width : int
  val direction : direction
  val base : int
end

module Make (C : Config) = struct
  let () =
    if C.entries < 4 || C.entries > 2048 || not (Int.is_pow2 C.entries)
    then invalid_arg "Channel: entries";
    if C.width <> 8 && C.width <> 16 then invalid_arg "Channel: width";
    if C.base < 0 || C.base > 65530 then invalid_arg "Channel: base"
  ;;

  let tx = match C.direction with From_host -> true | To_host -> false
  let packed = C.width = 8
  let capacity = C.entries * (16 / C.width)
  let bits = num_bits_to_represent capacity

  module I = struct
    type 'a t =
      { clock : 'a
      ; clear : 'a
      ; bus : 'a Reg_bus.Master.t [@rtlprefix "bus_"]
      ; read : 'a
      ; commit : 'a
      ; rewind : 'a
      ; push : 'a
      ; data_in : 'a [@bits C.width]
      }
    [@@deriving hardcaml]
  end

  module O = struct
    type 'a t =
      { bus : 'a Reg_bus.Slave.t [@rtlprefix "bus_"]
      ; data_out : 'a [@bits C.width]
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

  let has_data (o : _ O.t) ~words = enough o.available words
  let has_room (o : _ O.t) ~words = enough o.room words

  let create_with_monitor ram (i : _ I.t) =
    let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
    let bus = i.bus in
    let at k = bus.addr ==:. C.base + k in
    let head = wire bits and cursor = wire bits and tail = wire bits in
    let level = tail -: head and available = tail -: cursor in
    let room = of_int ~width:bits capacity -: level in
    let valid = available <>:. 0 in
    (* The writer: accepted with room and the queue free or draining. *)
    let pending = wire 1 and store = wire 1 in
    let ready = (room <>:. 0) &: (~:pending |: store) in
    let access = at 0 &: (if tx then bus.write else bus.read) in
    let transfer = access &: (if tx then ready else valid) in
    let high = if packed then gnd else reg_fb spec ~width:1 ~f:(fun h -> h ^: transfer) in
    let whole = if packed then transfer else transfer &: high in
    let attempt = if tx then access else i.push in
    let put = if tx then whole else i.push &: ready in
    let input =
      if not tx then i.data_in
      else if packed then bus.wdata
      else bus.wdata @: reg spec ~enable:(transfer &: ~:high) bus.wdata
    in
    (* The reader. *)
    let take = if tx then i.read &: valid else whole in
    let advance = cursor +: uresize take bits in
    let next = if tx then mux2 i.rewind head advance else advance in
    head <== reg spec (if tx then mux2 (i.commit &: ~:(i.rewind)) next head else next);
    cursor <== reg spec next;
    tail <== reg spec (tail +: uresize put bits);
    (* Where the word at [next] comes from. *)
    let front = wire C.width in
    let queued = reg spec ~enable:put input in
    let first = reg spec ~enable:(cursor ==: head) front in
    let fresh = put &: (next ==: tail) in
    let buffered = pending &: (next ==: tail -:. 1) in
    let restore = if tx then i.rewind &: (cursor <>: head) else gnd in
    let fetch = (next <>: tail) &: (next <>: cursor) &: ~:buffered &: ~:restore in
    store <== (pending &: ~:fetch);
    pending <== reg spec (put |: (pending &: ~:store));
    let addr = mux2 fetch next (tail -:. 1) in
    let dout =
      ram
        { Sram.a_clk = i.clock
        ; a_men = fetch |: store
        ; a_ren = fetch
        ; a_wen = store
        ; a_addr = select addr (bits - 2) (if packed then 1 else 0)
        ; a_din = (if packed then queued @: queued else queued)
        ; a_bm =
            (if packed
             then mux2 (lsb addr) (of_int ~width:16 0xff00) (of_int ~width:16 0x00ff)
             else ones 16)
        }
    in
    let lane = if packed then mux2 (lsb cursor) (select dout 15 8) (select dout 7 0) else dout in
    let held = reg spec (mux2 fresh input (mux2 buffered queued (mux2 restore first front))) in
    let fetched = reg spec fetch in
    front <== mux2 fetched lane held;
    let data_out = mux2 valid front (zero C.width) in
    (* The host's registers. *)
    let sticky k event =
      reg_fb spec ~width:1 ~f:(fun q -> event |: (q &: ~:(bus.write &: at 5 &: bit bus.wdata k)))
    in
    let overflow = sticky 0 (attempt &: ~:ready) in
    let underrun = sticky 1 (if tx then i.read &: ~:valid &: ~:(i.rewind) else access &: ~:valid) in
    let byte = if packed then data_out else mux2 high (select data_out 15 8) (select data_out 7 0) in
    let bytes n = [ select (uresize n 16) 7 0; select (uresize n 16) 15 8 ] in
    let regs =
      [ (if tx then zero 8 else byte) ]
      @ bytes level
      @ bytes room
      @ [ zero 5 @: high @: underrun @: overflow ]
    in
    let rdata = List.foldi regs ~init:(zero 8) ~f:(fun k acc d -> mux2 (at k) d acc) in
    ( { O.bus = { rdata = reg spec rdata }; data_out; level; available; room }
    , { head; cursor; tail; pending; store; queued; first; front; fetched; overflow; underrun } )
  ;;

  let create_with_sram ram i = fst (create_with_monitor ram i)
  let create i = create_with_sram Sram.model i
end
