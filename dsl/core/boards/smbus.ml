(* dsl/interp/test_ext/t_ext_clock.ml's SMBus-like target's ACK (test
   "release_at_edge") in the core: SDA (open drain) clocked by SCL's net,
   read at the rise; a byte MSB first, then our ACK (0) queued behind it,
   which starts at the change edge after the byte's read (SCL's fall).
   Host names: var tb, pins scl sda, transactions ack_early (the ACK
   released once its bit is read, SCL still high: the old line's default)
   and ack_at_edge (released at the next fall: the word's own end). *)
open Jscore
open Core
open Lib

let smb_target () =
  let scl = pin "scl" and sda = pin "sda" in
  proc "smb_target" [ (scl, `In); (sda, `Od) ] (fun () ->
      let tb = result "tb" 8 and ack = var "ack" 1 in
      let cfg = Config (sda, Lib_od.od_coder ~msb:true (Clock_in { clock = scl; sample = Rise; hold = 0 })) in
      let ack_word ~read = Word { v = K 0; n = K 1; drive = true; read; check = `No; rep = false; last = true; raw = false; alt = false } in
      [ { tr_name = "ack_early";
          blocks = [ { name = "e"; body = [ cfg; Put (sda, rx_word 8, None); Put (sda, ack_word ~read:true, None); Get (sda, tb, 8); Get (sda, ack, 1); Abort (`Port sda); delay 4 ] } ] };
        { tr_name = "ack_at_edge"; blocks = [ { name = "a"; body = [ cfg; Put (sda, rx_word 8, None); Put (sda, ack_word ~read:false, None); Get (sda, tb, 8); delay 4 ] } ] } ])
