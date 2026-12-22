(* An arbitrary accepted byte stays at its logical offset from the
   committed head, including across arbitrarily many rewinds. Compare
   every preview, not just reads. The model uses counts, not RAM addresses. *)
open! Base
open Hardcaml
open Signal

let name = "channel_props"

module Tx = Channel.Make (struct
    let entries = 256
    let width = 8
    let base = 0
    let direction = Channel.From_host
  end)

module Rx = Channel.Make (struct
    let entries = 256
    let width = 8
    let base = 0
    let direction = Channel.To_host
  end)

module I = struct
  type 'a t =
    { clock : 'a
    ; clear : 'a
    ; write : 'a
    ; data : 'a [@bits 8]
    ; read : 'a
    ; commit : 'a
    ; rewind : 'a
    ; watch : 'a
    }
  [@@deriving hardcaml]
end

module O = struct
  type 'a t = { ok : 'a } [@@deriving hardcaml]
end

let create (i : _ I.t) : _ O.t =
  let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
  let bus = { Reg_bus.Master.addr = zero 16; wdata = i.data; write = i.write; read = i.read } in
  let tx, tx_valid =
    Tx.create_with_monitor Sram.model
      { clock = i.clock; clear = i.clear; bus; read = i.read; commit = i.commit
      ; rewind = i.rewind; push = gnd; data_in = zero 8 }
  in
  let rx =
    Rx.create
      { clock = i.clock; clear = i.clear; bus; read = gnd; commit = gnd
      ; rewind = gnd; push = i.write; data_in = i.data }
  in
  let bits = Tx.bits in
  let check ~sending ~level ~available ~room ~ready ~front =
    let count = wire bits and used = wire bits in
    let add = i.write &: (if sending then ready else count <>:. Tx.capacity) in
    let take = i.read &: (if sending then used <: count else ready) in
    let after = used +: uresize take bits in
    let remove =
      if sending then mux2 (i.commit &: ~:(i.rewind)) after (zero bits)
      else after
    in
    used <== reg spec (if sending then mux2 (i.rewind |: i.commit) (zero bits) after else zero bits);
    count <== reg spec (count +: uresize add bits -: remove);
    let watching = wire 1 and offset = wire bits in
    let capture = i.watch &: add &: ~:watching in
    let saved = reg spec ~enable:capture i.data in
    watching <== reg spec (capture |: (watching &: (offset >=: remove)));
    offset <== reg spec (mux2 capture count offset -: remove);
    let visible = if sending then used <: count else ready in
    (level ==: count)
    &: (used <=: count)
    &: (count <=:. Tx.capacity)
    &: (room ==: of_int ~width:bits Tx.capacity -: count)
    &: (available ==: count -: used)
    &: (~:ready |: (if sending then count <>:. Tx.capacity else count <>:. 0))
    &: (visible |: (front ==:. 0))
    &: (~:watching |: ((offset <: count) &: ((offset <>: used) |: ~:visible |: (front ==: saved))))
  in
  { ok =
      (tx_valid ==: (tx.available <>:. 0))
      &: check ~sending:true ~level:tx.level ~available:tx.available ~room:tx.room
        ~ready:tx.host_ready ~front:tx.data_out
      &: check ~sending:false ~level:rx.level ~available:rx.available ~room:rx.room
           ~ready:rx.host_ready ~front:rx.data_out
      &: (rx.bus.rdata ==: reg spec rx.data_out)
  }
;;
