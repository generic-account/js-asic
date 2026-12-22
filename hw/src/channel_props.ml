(* Properties of [Channel], by k-induction, for two 8-row byte channels
   (16 words), one per direction, each with its own free inputs. The SRAM
   is a flop model whose rows the invariants can see; its output is a free
   value except in the cycle after a read.

   [legal]: the contract of channel.ml (the harness assumes it): DATA
   writes / pushes, and takes (a read without rewind / a DATA read), each
   at most every other cycle.

   A model counts words: [count] held, [used] taken since the last commit
   (From_host). It accepts a write iff count <> capacity, a take iff
   used < count. Checked every cycle:
     1. level = count, available = count - used, room = capacity - count;
        data_out = 0 when nothing is unread;
     2. order: the free input [watch] picks one accepted word; the model
        keeps it and its [offset] from the oldest word. While it is held,
        offset < count, and when offset = used, data_out is that word;
     3. overflow and underrun are set exactly by a write when count =
        capacity and a take with nothing unread (cleared by a status
        write of 1s);
     4. the writer's queue never waits 2 cycles running (so a write
        reaches the SRAM within 2 cycles);
     5. To_host: DATA reads preview data_out one cycle later.
   Helper invariants, for induction, on the watched word at physical
   position p = head + offset: it is in the queue or in its SRAM lane;
   after a fetch, front is the cursor's SRAM word (not a queued one);
   From_host, while words are taken, [first] is the head word; the queue
   waits only right after a write. *)
open! Base
open Hardcaml
open Signal

let name = "channel_props"
let entries = 8

module Tx = Channel.Make (struct
    let entries = entries
    let width = 8
    let base = 0
    let direction = Channel.From_host
  end)

module Rx = Channel.Make (struct
    let entries = entries
    let width = 8
    let base = 0
    let direction = Channel.To_host
  end)

module I = struct
  type 'a t =
    { clock : 'a
    ; clear : 'a
    ; tx_addr : 'a [@bits 3]
    ; tx_write : 'a
    ; tx_data : 'a [@bits 8]
    ; tx_read : 'a
    ; tx_commit : 'a
    ; tx_rewind : 'a
    ; tx_watch : 'a
    ; tx_noise : 'a [@bits 16]
    ; rx_addr : 'a [@bits 3]
    ; rx_write : 'a
    ; rx_read : 'a
    ; rx_push : 'a
    ; rx_data : 'a [@bits 8]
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

(* Rows never cleared: they start arbitrary. Output: the row read in the
   cycle before, else [noise]. *)
let flop_sram ~clock ~noise rows (p : Sram.port) =
  let spec = Reg_spec.create ~clock () in
  List.iteri rows ~f:(fun r row ->
    let write lo = p.a_men &: p.a_wen &: (p.a_addr ==:. r) &: bit p.a_bm lo in
    let lane lo = reg spec ~enable:(write lo) (select p.a_din (lo + 7) lo) in
    row <== lane 8 @: lane 0);
  let read = p.a_men &: p.a_ren in
  mux2 (reg spec read) (reg spec ~enable:read (mux p.a_addr rows)) noise
;;

let capacity = Tx.capacity
let bits = Tx.bits

(* The SRAM word at position [p]. *)
let word rows p = mux2 (lsb p) (select (mux (select p (bits - 2) 1) rows) 15 8) (select (mux (select p (bits - 2) 1) rows) 7 0)

let check
  ~spec
  ~sending
  ~level
  ~available
  ~room
  ~data_out
  ~(m : Channel.monitor)
  ~rows
  ~attempt
  ~data
  ~read
  ~commit
  ~rewind
  ~watch
  ~clear_flags
  =
  let count = wire bits and used = wire bits in
  let full = count ==:. capacity in
  let add = attempt &: ~:full in
  let take = read &: (used <: count) in
  let after = used +: uresize take bits in
  let remove = if sending then mux2 (commit &: ~:rewind) after (zero bits) else after in
  used <== reg spec (if sending then mux2 (rewind |: commit) (zero bits) after else zero bits);
  count <== reg spec (count +: uresize add bits -: remove);
  let watching = wire 1 and offset = wire bits in
  let capture = watch &: add &: ~:watching in
  let saved = reg spec ~enable:capture data in
  watching <== reg spec (capture |: (watching &: (offset >=: remove)));
  offset <== reg spec (mux2 capture count offset -: remove);
  let flag k event =
    reg_fb spec ~width:1 ~f:(fun q -> event |: (q &: ~:(bit clear_flags k)))
  in
  let overflow = flag 0 (attempt &: full) in
  let underrun = flag 1 (read &: (used ==: count) &: ~:rewind) in
  let unread = used <: count in
  let p = m.head +: offset in
  let in_queue = m.pending &: (p ==: m.tail -:. 1) in
  let waits = m.pending &: ~:(m.store) in
  let implies a b = ~:a |: b in
  (* 1 *)
  (level ==: count)
  &: (used <=: count)
  &: (count <=:. capacity)
  &: (available ==: count -: used)
  &: (room ==: of_int ~width:bits capacity -: count)
  &: implies ~:unread (data_out ==:. 0)
  (* 2 *)
  &: implies watching (offset <: count)
  &: implies (watching &: (offset ==: used) &: unread) (data_out ==: saved)
  (* 3 *)
  &: (m.overflow ==: overflow)
  &: (m.underrun ==: underrun)
  (* 4 *)
  &: ~:(waits &: reg spec waits)
  (* helpers *)
  &: implies watching (mux2 in_queue m.queued (word rows p) ==: saved)
  &: implies m.fetched
       (unread
        &: ~:(m.pending &: (m.cursor ==: m.tail -:. 1))
        &: (m.front ==: word rows m.cursor))
  &: implies (watching &: (p ==: m.head) &: (m.cursor <>: m.head)) (m.first ==: saved)
  &: implies waits (reg spec attempt)
;;

let create (i : _ I.t) : _ O.t =
  let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
  (* From_host: the host writes, the engine reads. *)
  let tx_rows = List.init entries ~f:(fun _ -> wire 16) in
  let tx_bus = { Reg_bus.Master.addr = uresize i.tx_addr 16; wdata = i.tx_data; write = i.tx_write; read = gnd } in
  let tx, tx_m =
    Tx.create_with_monitor
      (flop_sram ~clock:i.clock ~noise:i.tx_noise tx_rows)
      { clock = i.clock; clear = i.clear; bus = tx_bus; read = i.tx_read; commit = i.tx_commit
      ; rewind = i.tx_rewind; push = gnd; data_in = zero 8 }
  in
  (* To_host: the engine pushes, the host reads. *)
  let rx_rows = List.init entries ~f:(fun _ -> wire 16) in
  let rx_bus = { Reg_bus.Master.addr = uresize i.rx_addr 16; wdata = i.rx_data; write = i.rx_write; read = i.rx_read } in
  let rx, rx_m =
    Rx.create_with_monitor
      (flop_sram ~clock:i.clock ~noise:i.rx_noise rx_rows)
      { clock = i.clock; clear = i.clear; bus = rx_bus; read = gnd; commit = gnd
      ; rewind = gnd; push = i.rx_push; data_in = i.rx_data }
  in
  let status_clear addr write data = mux2 (write &: (addr ==:. 5)) data (zero 8) in
  let tx_attempt = i.tx_write &: (i.tx_addr ==:. 0) in
  let tx_take = i.tx_read &: ~:(i.tx_rewind) in
  let rx_take = i.rx_read &: (i.rx_addr ==:. 0) in
  let twice x = reg spec x &: x in
  { legal = ~:(twice tx_attempt |: twice tx_take |: twice i.rx_push |: twice rx_take)
  ; ok =
      check ~spec ~sending:true ~level:tx.level ~available:tx.available ~room:tx.room
        ~data_out:tx.data_out ~m:tx_m ~rows:tx_rows ~attempt:tx_attempt ~data:i.tx_data
        ~read:i.tx_read ~commit:i.tx_commit ~rewind:i.tx_rewind ~watch:i.tx_watch
        ~clear_flags:(status_clear i.tx_addr i.tx_write i.tx_data)
      &: check ~spec ~sending:false ~level:rx.level ~available:rx.available ~room:rx.room
           ~data_out:rx.data_out ~m:rx_m ~rows:rx_rows
           ~attempt:i.rx_push ~data:i.rx_data ~read:rx_take ~commit:gnd ~rewind:gnd
           ~watch:i.rx_watch ~clear_flags:(status_clear i.rx_addr i.rx_write i.rx_data)
      &: (~:(reg spec (i.rx_addr ==:. 0)) |: (rx.bus.rdata ==: reg spec rx.data_out))
  }
;;
