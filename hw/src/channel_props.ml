(* Properties of [Channel], by k-induction, for two channels on 8-row
   SRAMs, one per direction, each with its own free inputs; [Packed]:
   bytes, two to a row (depth 16, the whole ring); [Wide]: 24-bit words, 2
   entries and 3 host bytes (depth 3 of 4). The SRAM is a flop model whose
   rows the invariants can see; its output is a free value except in the
   cycle after a read.

   [legal]: the contract of channel.ml (the harness assumes it): DATA
   strobes >= 32 cycles apart; From_host takes when [c] = 0 (the busy
   cycles left of the last take, k - 1 after it) and with [run] + k <= 16
   ([run]: busy cycles running); To_host pushes with [run] <= 15.

   A model counts, with the rules of the spec written again: [count]
   words held, [used] taken (From_host), [pos] the writer's byte / entry
   in its word, [lost] that word dropped, [hb] the host's byte (To_host).
   Checked every cycle:
     1. level = count, available = count - used, room = depth - count -
        (1 while a word is open); data_out = 0 unless ready;
     2. order: the free input [watch] picks one accepted word; the model
        keeps its pieces and, once whole, how many words are [ahead] of
        it. While it is held, ahead < count; From_host, when ahead = used
        and ready, data_out is the whole word; To_host, when ahead = 0,
        DATA reads preview its byte [hb] one cycle later (0 with nothing
        held);
     3. no waiting: From_host, ready when c = 0 and a word is unread;
        To_host, the host's next byte shown while count <> 0;
     4. overflow and underrun are set exactly by a word's first piece
        when there is no room, and a take / DATA read with nothing
        unread (cleared by a status write of 1s); no entry is lost.
   Helpers, for induction: positions (tail, cursor, the written frontier)
   agree with the counts; mem u, a unit's content (the queue's if it
   holds u, else the SRAM's): the watched word's entries; the window's
   entries filled (and the arriving one: the SRAM read the row in the
   cycle before); From_host, while words are taken, [first] is the head
   word, and fill + c >= k or the window has every written entry of its
   word (so a fetch only in a busy cycle); the queue holds a written
   unit, and waits only while busy since the strobe that filled it. *)
open! Base
open Hardcaml
open Signal

module type P = sig
  val name : string
  val width : int
  val depth : int
end

let entries = 8

(* Rows never cleared: they start arbitrary. Output: the row read in the
   cycle before, else [noise]. Returns the output, whether the cycle
   before read, and the row it read. *)
let flop_sram ~clock ~noise rows (p : Sram.port) =
  let spec = Reg_spec.create ~clock () in
  List.iteri rows ~f:(fun r row ->
    let write lo = p.a_men &: p.a_wen &: (p.a_addr ==:. r) &: bit p.a_bm lo in
    let lane lo = reg spec ~enable:(write lo) (select p.a_din (lo + 7) lo) in
    row <== lane 8 @: lane 0);
  let read = p.a_men &: p.a_ren in
  let did = reg spec read and out = reg spec ~enable:read (mux p.a_addr rows) in
  mux2 did out noise, did, out
;;

module Make (P : P) = struct
  let name = P.name

  module Tx = Channel.Make (struct
      let entries = entries
      let width = P.width
      let depth = P.depth
      let base = 0
      let direction = Channel.From_host
    end)

  module Rx = Channel.Make (struct
      let entries = entries
      let width = P.width
      let depth = P.depth
      let base = 0
      let direction = Channel.To_host
    end)

  let k = Tx.k
  let packed = Tx.packed
  let bytes = Tx.bytes
  let ew = Tx.entry_width
  let ub = Tx.ub
  let bits = Tx.bits

  module I = struct
    type 'a t =
      { clock : 'a
      ; clear : 'a
      ; tx_addr : 'a [@bits 3]
      ; tx_write : 'a
      ; tx_data : 'a [@bits 8]
      ; tx_take : 'a
      ; tx_commit : 'a
      ; tx_rewind : 'a
      ; tx_watch : 'a
      ; tx_noise : 'a [@bits 16]
      ; rx_addr : 'a [@bits 3]
      ; rx_write : 'a
      ; rx_data : 'a [@bits 8]
      ; rx_read : 'a
      ; rx_push : 'a
      ; rx_entry : 'a [@bits Rx.entry_width]
      ; rx_watch : 'a
      ; rx_noise : 'a [@bits 16]
      }
    [@@deriving hardcaml]
  end

  module O = struct
    type 'a t =
      { ok : 'a
      ; legal : 'a
      }
    [@@deriving hardcaml]
  end

  let implies a b = ~:a |: b
  let all = List.fold ~init:vdd ~f:( &: )
  let units n = uresize (n *: of_int ~width:3 k) ub

  (* The contract's counters: cycles since the last DATA strobe (from
     63), busy cycles running. *)
  let counters ~spec ~strobe ~busy =
    let since = reg_fb (Reg_spec.override spec ~clear_to:(ones 6)) ~width:6 ~f:(fun s ->
      mux2 strobe (zero 6) (mux2 (s ==:. 63) s (s +:. 1)))
    in
    let run = reg_fb spec ~width:5 ~f:(fun r -> mux2 busy (mux2 (r ==:. 31) r (r +:. 1)) (zero 5)) in
    since, run
  ;;

  (* [sending]: From_host. [piece]: the writer's byte / entry. *)
  let check
    ~spec ~sending ~(o : Signal.t Tx.O.t) ~(m : Channel.monitor) ~rows ~did_read ~read_row
    ~wstrobe ~piece ~take ~commit ~rewind ~host_read ~addr0 ~watch ~clear_flags ~c ~since ~run ~reader
    =
    let wn = if sending then bytes else k in
    (* mem *)
    let row_of u = select u (ub - 2) (if packed then 1 else 0) in
    let sram_unit u =
      let r = mux (row_of u) rows in
      if packed then sel_bottom (mux2 (lsb u) (sel_top r 8) (sel_bottom r 8)) ew else r
    in
    let mem u = mux2 (m.pending &: (m.queued_unit ==: u)) m.queued (sram_unit u) in
    let dist p = p -: m.head in
    (* the writer *)
    let count = wire bits and pos = wire (width m.wpos) and lost = wire 1 in
    let first_p = pos ==:. 0 and last_p = pos ==:. wn - 1 in
    let open_ = ~:first_p &: ~:lost in
    let room = of_int ~width:bits P.depth -: count -: uresize open_ bits in
    let accepted = wstrobe &: mux2 first_p (room <>:. 0) ~:lost in
    let completed = accepted &: last_p in
    if wn > 1
    then (
      pos <== reg spec ~enable:wstrobe (mux2 last_p (zero (width pos)) (pos +:. 1));
      lost <== reg spec ~enable:(wstrobe &: first_p) ~:accepted)
    else (
      pos <== zero (width pos);
      lost <== gnd);
    let written =
      if not sending then mux2 open_ pos (zero (width pos))
      else if packed then gnd
      else mux2 open_ (srl pos 1) (zero (width pos))
    in
    (* the reader *)
    let used = wire bits and hb = wire (width m.hb) in
    let removed, underrun_event =
      if sending
      then (
        let took = take &: (used <: count) in
        let after = used +: uresize took bits in
        used <== reg spec (mux2 (commit |: rewind) (zero bits) after);
        hb <== zero (width hb);
        mux2 (commit &: ~:rewind) after (zero bits), take &: ~:rewind &: ~:(used <: count))
      else (
        let transfer = host_read &: (count <>:. 0) in
        let wend = transfer &: (hb ==:. bytes - 1) in
        if bytes > 1
        then hb <== reg spec ~enable:transfer (mux2 wend (zero (width hb)) (hb +:. 1))
        else hb <== zero (width hb);
        used <== zero bits;
        uresize wend bits, host_read &: (count ==:. 0))
    in
    count <== reg spec (count +: uresize completed bits -: removed);
    (* the watched word: its pieces, then its entries *)
    let filling = wire 1 and held = wire 1 and ahead = wire bits in
    let capture = watch &: ~:filling &: ~:held &: accepted &: first_p in
    let writing = (capture |: filling) &: accepted in
    let pieces =
      List.init wn ~f:(fun p -> reg spec ~enable:(writing &: (pos ==:. p)) piece)
    in
    let ents =
      if not sending then pieces
      else if packed then [ sel_bottom (List.hd_exn pieces) ew ]
      else
        List.init k ~f:(fun j ->
          let hi = if (2 * j) + 1 < bytes then List.nth_exn pieces ((2 * j) + 1) else zero 8 in
          hi @: List.nth_exn pieces (2 * j))
    in
    let done_ = writing &: last_p in
    filling <== reg spec ((capture |: filling) &: ~:done_);
    held <== reg spec (done_ |: (held &: (ahead >=: removed)));
    ahead <== reg spec (mux2 done_ (count -: removed) (ahead -: removed));
    let saved_word = sel_bottom (concat_lsb ents) P.width in
    (* flags *)
    let flag n event = reg_fb spec ~width:1 ~f:(fun q -> event |: (q &: ~:(bit clear_flags n))) in
    let overflow = flag 0 (wstrobe &: first_p &: (room ==:. 0)) in
    let underrun = flag 1 underrun_event in
    (* the window *)
    let f = m.fill in
    let base = m.cursor in
    let window_entries = List.length m.window in
    let in_word = mux2 (dist m.puts >: dist base) (dist m.puts -: dist base) (zero ub) in
    let written_w = mux2 (in_word >:. window_entries) (of_int ~width:ub window_entries) in_word in
    let fw = uresize f ub in
    let window_ok =
      all
        (List.mapi m.shown ~f:(fun e s -> implies (fw >:. e) (s ==: mem (base +:. e))))
      &: (fw <=: written_w)
      &: implies m.fetched
           (did_read
            &: (fw >=:. 1)
            &: (read_row ==: mux (row_of (base +: fw -:. 1)) rows))
    in
    let held_at j = m.head +: units ahead +:. j in
    let pos_ok =
      (m.tail ==: m.head +: units count)
      &: (m.puts ==: m.tail +: uresize written ub)
      &: (m.wpos ==: pos)
      &: (uresize pos 9 <:. wn)
      &: (uresize hb 9 <:. bytes)
      &: implies ~:first_p (m.drop ==: lost)
      &: implies open_ (count <:. P.depth)
      &: (if sending
          then m.cursor ==: m.head +: units used
          else m.cursor ==: m.head +: uresize (if packed then gnd else srl hb 1) ub)
      &: (if sending then vdd else m.hb ==: hb)
    in
    let watch_ok =
      implies held (ahead <: count)
      &: ~:(filling &: held)
      &: implies filling (~:lost &: ~:first_p &: (count <:. P.depth))
      &: all
           (List.mapi ents ~f:(fun j e ->
              implies (filling &: (uresize written ub >:. j)) (mem (m.tail +:. j) ==: e)
              &: implies held (mem (held_at j) ==: e)))
      &: (if sending && not packed
          then
            implies
              (filling &: lsb pos)
              (m.low ==: mux (srl pos 1) (List.filteri pieces ~f:(fun p _ -> p % 2 = 0)))
          else vdd)
    in
    let queue_ok =
      implies m.pending ((dist m.queued_unit <: dist m.puts) &: (since <: uresize run 6))
      &: ~:(m.lost)
      &: implies m.fetch reader
    in
    let flags_ok = (m.overflow ==: overflow) &: (m.underrun ==: underrun) in
    let counts_ok =
      (o.level ==: count)
      &: (count <=:. P.depth)
      &: (used <=: count)
      &: (o.available ==: count -: used)
      &: (o.room ==: room)
    in
    let side_ok =
      if sending
      then (
        let first_ok =
          all
            (List.mapi m.first ~f:(fun e x -> implies (m.cursor <>: m.head) (x ==: mem (m.head +:. e))))
        in
        implies ~:(o.ready) (o.data_out ==:. 0)
        &: implies (held &: (ahead ==: used) &: o.ready) (o.data_out ==: saved_word)
        &: implies ((c ==:. 0) &: (used <: count)) o.ready
        &: (((uresize f 3 +: uresize c 3) >=:. k) |: (fw >=: written_w))
        &: first_ok)
      else (
        let byte =
          let e = if k = 1 then List.hd_exn ents else mux (srl hb 1) ents in
          if packed then uresize e 8 else mux2 (lsb hb) (sel_top e 8) (sel_bottom e 8)
        in
        let byte =
          if packed || P.width % 8 = 0
          then byte
          else mux2 (hb ==:. bytes - 1) (byte &: of_int ~width:8 ((1 lsl (P.width % 8)) - 1)) byte
        in
        let known = (count ==:. 0) |: (held &: (ahead ==:. 0)) in
        let expected = mux2 (count ==:. 0) (zero 8) byte in
        implies (count <>:. 0) o.ready
        &: (fw ==: written_w)
        &: implies (reg spec (addr0 &: known)) (o.bus.rdata ==: reg spec expected))
    in
    let name n s = s -- Printf.sprintf "ok_%s_%s" (if sending then "tx" else "rx") n in
    name "1_counts" counts_ok
    &: name "2_order" watch_ok
    &: name "3_side" side_ok
    &: name "4_flags" flags_ok
    &: name "h_pos" pos_ok
    &: name "h_window" window_ok
    &: name "h_queue" queue_ok
  ;;

  let create (i : _ I.t) : _ O.t =
    let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
    let status_clear addr write data = mux2 (write &: (addr ==:. 5)) data (zero 8) in
    (* From_host: the host writes, the engine reads. *)
    let tx_rows = List.init entries ~f:(fun _ -> wire 16) in
    let tx_read = wire 1 and tx_row = wire 16 in
    let tx_bus =
      { Reg_bus.Master.addr = uresize i.tx_addr 16; wdata = i.tx_data; write = i.tx_write; read = gnd }
    in
    let tx, tx_m =
      Tx.create_with_monitor
        (fun p ->
          let out, did, row = flop_sram ~clock:i.clock ~noise:i.tx_noise tx_rows p in
          tx_read <== did;
          tx_row <== row;
          out)
        { clock = i.clock; clear = i.clear; bus = tx_bus; take = i.tx_take; commit = i.tx_commit
        ; rewind = i.tx_rewind; push = gnd; data_in = zero Tx.entry_width }
    in
    (* To_host: the engine pushes, the host reads. *)
    let rx_rows = List.init entries ~f:(fun _ -> wire 16) in
    let rx_read = wire 1 and rx_row = wire 16 in
    let rx_bus =
      { Reg_bus.Master.addr = uresize i.rx_addr 16; wdata = i.rx_data; write = i.rx_write; read = i.rx_read }
    in
    let rx, rx_m =
      Rx.create_with_monitor
        (fun p ->
          let out, did, row = flop_sram ~clock:i.clock ~noise:i.rx_noise rx_rows p in
          rx_read <== did;
          rx_row <== row;
          out)
        { clock = i.clock; clear = i.clear; bus = rx_bus; take = gnd; commit = gnd
        ; rewind = gnd; push = i.rx_push; data_in = i.rx_entry }
    in
    (* the contract *)
    let tx_strobe = i.tx_write &: (i.tx_addr ==:. 0) in
    let rx_strobe = i.rx_read &: (i.rx_addr ==:. 0) in
    let c = wire 2 in
    let tx_busy = i.tx_take |: (c <>:. 0) in
    c <== reg spec (mux2 i.tx_take (of_int ~width:2 (k - 1)) (mux2 (c <>:. 0) (c -:. 1) c));
    let tx_since, tx_run = counters ~spec ~strobe:tx_strobe ~busy:tx_busy in
    let rx_since, rx_run = counters ~spec ~strobe:rx_strobe ~busy:i.rx_push in
    let legal =
      implies tx_strobe (tx_since >=:. 31)
      &: implies rx_strobe (rx_since >=:. 31)
      &: implies i.tx_take ((c ==:. 0) &: (uresize tx_run 6 +:. k <=:. 16))
      &: implies i.rx_push (rx_run <=:. 15)
    in
    let rx_as_tx (o : _ Rx.O.t) : _ Tx.O.t =
      { bus = o.bus; data_out = o.data_out; ready = o.ready; level = o.level
      ; available = o.available; room = o.room }
    in
    { legal
    ; ok =
        check ~spec ~sending:true ~o:tx ~m:tx_m ~rows:tx_rows ~did_read:tx_read
          ~read_row:tx_row ~wstrobe:tx_strobe ~piece:i.tx_data ~take:i.tx_take
          ~commit:i.tx_commit ~rewind:i.tx_rewind ~host_read:gnd ~addr0:gnd ~watch:i.tx_watch
          ~clear_flags:(status_clear i.tx_addr i.tx_write i.tx_data) ~c ~since:tx_since
          ~run:tx_run ~reader:tx_busy
        &: check ~spec ~sending:false ~o:(rx_as_tx rx) ~m:rx_m ~rows:rx_rows ~did_read:rx_read
             ~read_row:rx_row ~wstrobe:i.rx_push ~piece:i.rx_entry ~take:gnd ~commit:gnd
             ~rewind:gnd ~host_read:rx_strobe ~addr0:(i.rx_addr ==:. 0) ~watch:i.rx_watch
             ~clear_flags:(status_clear i.rx_addr i.rx_write i.rx_data) ~c:(zero 2)
             ~since:rx_since ~run:rx_run ~reader:rx_strobe
    }
  ;;
end

module Packed = Make (struct
    let name = "channel_props"
    let width = 8
    let depth = 16
  end)

module Wide = Make (struct
    let name = "channel_wide_props"
    let width = 24
    let depth = 3
  end)
