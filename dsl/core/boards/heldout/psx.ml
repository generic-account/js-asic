(* Held-out set 4: the PlayStation pad host (docs/studies/heldout-4-src/psx.ml,
   its spec notes) in the core. Host names: params motor_s motor_l,
   results id nbytes, FIFO pad, pins att clk cmd dat ack, transaction poll.

   SPI mode 3 LSB first, 2 us + 2 us (CMD's port: Clock_out on CLK, reads
   DAT). /SEL is a segment pin resting high (the old workaround's 1-bit
   send is gone: End leaves a pin's last level, so /SEL is put high on
   every way out, the fails too). /ACK within 100 us of the byte's last
   rise: a fall edge, cleared at the Get (that rise). *)
open Jscore
open Core
open Lib

let no_controller = 0 and bad_reply = 1

let psx_host () =
  let att = pin "att" and clk = pin "clk" and cmd = pin "cmd" and dat = pin "dat" and ack = pin "ack" in
  proc "psx_host" [ (att, `Out); (clk, `Out); (cmd, `Out); (dat, `In); (ack, `In) ] (fun () ->
      let motor_s = param "motor_s" 8 and motor_l = param "motor_l" 8 in
      let id = result "id" 8 and nbytes = result "nbytes" 6 in
      let pad = chan ~to_host:true ~depth:32 "pad" in
      let tx = var "tx" 8 and b = var "b" 8 and i = var "i" 6 in
      let ack_fall = falls ack in
      let psx = Lib_clocked.line ~idle:true ~data_idle:High ~msb:false ~rx:dat ~stretch:None ~sample:Rise ~t_low:(K 120) ~t_high:(K 120) clk in
      let deselect = [ Lib_clocked.set_level att `High ] in
      let fail e = deselect @ [ End (Some e) ] in
      (* a byte out, the reply in (its Get: the last rise) *)
      let xfer v into = [ Put (cmd, Lib_clocked.xfer_word ~last:true v 8, None); Get (cmd, into, 8); Abort (`Cond ack_fall) ] in
      (* the byte's last rise is the Get's: 100 us = 6000 cycles *)
      let ack_or_fail = [ Wait ([ (Fired ack_fall, None) ], Some (Within 6000, Some "nopad")) ] in
      [ { tr_name = "poll";
          blocks =
            [ { name = "go"; body = [ Config (att, Lib_clocked.seg_pin ~idle:High ()); Config (cmd, psx); Lib_clocked.set_level att `Low; delay 1200 ] @ xfer (K 0x01) b @ ack_or_fail @ xfer (K 0x42) id @ ack_or_fail @ xfer (K 0) b
                @ [ If (R b <>: K 0x5A, fail bad_reply, []); Push (pad, R id);
                    (* halfwords: the ID's low nibble, 0 = 16; bytes = 2 x halfwords *)
                    If (Ext (R id, 0, 4) ==: K 0, [ Set (nbytes, K 32) ], [ Set (nbytes, Ext (R id, 0, 4) <<: 1) ]); Set (i, K 0) ] };
              { name = "data";
                body =
                  [ If (R i ==: K 0, [ Set (tx, R motor_s) ], [ If (R i ==: K 1, [ Set (tx, R motor_l) ], [ Set (tx, K 0) ]) ]) ] @ ack_or_fail @ xfer (R tx) b
                  @ [ Push (pad, R b); Set (i, R i +: K 1); If (R i <>: R nbytes, [ Goto "data" ], []);
                      (* the last bit's high phase, then deselect *)
                      delay 120 ] @ deselect @ [ End None ] };
              { name = "nopad"; body = fail no_controller } ] } ])

let all = [ ("psx_host", psx_host, []) ]
