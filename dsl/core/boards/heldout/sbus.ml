(* Held-out set 1: Futaba S.BUS (docs/studies/heldout-1-src/sbus.ml, its
   spec notes; sbus_core.ml: no program copies) in the core. Host names:
   sbus_transmitter param high_speed, FIFOs tx_channels (11 bits)
   tx_flags, pin sbus_tx; sbus_receiver FIFOs rx_channels rx_status
   (status 2: Good 0, Bad_char 1, Bad_footer 2, Lost 3; flags 8), pin
   sbus_rx; sbus_receiver_raw FIFO rx_bytes (first, bad, byte), pin
   sbus_inv.

   100 kbaud 8E2 (600 cycles a bit), the line inverted: every port's code
   is the inverted NRZ (Linecoder.inverted: the wire the complement of
   the port's levels, idle too), so the old copy onto a second pin is
   gone: the transmitter's pin is the S.BUS line, and each receiver reads
   it (a character a 12-bit read word re-armed at each start, as
   boards/uart.ml). A frame is 25 characters: 0x0F, the 16 channels'
   176 bits LSB first in 22 bytes (packed on chip), the flags, 0x00.
   TX: a frame 7 ms (high_speed) or 14 ms after the last one's start
   (Lib_misc.until_long from its Stamp; at once if the host was later),
   once the host gave the flags; the channels popped as they go out.
   RX: a 300 us idle gap (Lib_async.stable_long), the header (0x0F, its
   parity), then 23 characters, a gap among them ending the frame (On:
   Lost); a bad stop bit is Bad_char at once, a bad parity at the end.
   Raw: the old raw receiver's bytes, flagged (first after a gap, bad
   stop or parity), 25 a frame. *)
open Jscore
open Core
open Lib

let bit_time = 600
let gap_cycles = 18_001 (* held 18000: a multiple of the counter tick, 16 *)

(* TX idle Low: the wire's level, idle low (an inverted code's idle is
   not complemented); RX idle Released: a port with a driven idle drives
   its pin (Core_interp: an RX on an inverted code with idle Low drove
   the line low) *)
let line ?start_on ?(idle = Released) () = coder ~idle ?start_on ~code:(Linecoder.inverted Linecoder.nrz) (rate (K (bit_time / 2)) (K (bit_time / 2)))
let char v = let w, n = Lib_async.char_word ~parity:`Even ~stop:2 v in (w, n)

(* the line idle (low on the wire: the port's high) for the gap *)
let gap pn = Lib_async.stable_long ~f:(fun a _ _ _ -> not a) (Spin pn) gap_cycles

(* a character word's checks: stop bits, then even parity over data and P *)
let stop_bad w = Op (Ne, Ext (R w, 10, 2), K 3)
let par_bad w = Par (Ext (R w, 1, 9))

let sbus_transmitter () =
  let tx = pin "sbus_tx" in
  proc "sbus_transmitter" [ (tx, `Out) ] (fun () ->
      let high_speed = param "high_speed" 1 in
      let chans = chan ~to_host:false ~depth:16 "tx_channels" and flags = chan ~to_host:false "tx_flags" in
      let f = var "f" 8 and ch = var "ch" 11 and acc = var "acc" 16 and hi = var "hi" 8 and nb = var "nb" 5 and k = var "k" 5 in
      let t = var "t" 16 and steps = var "steps" 6 in
      let put ?(last = false) v = let w, n = char v in Put (tx, Word { v = w; n = K n; drive = true; read = false; check = `No; rep = false; last; raw = false; alt = false }, None) in
      let s7, b7 = Lib_misc.until_long ~pre:"p7" ~t ~k:steps (7 * 60_000) and s14, b14 = Lib_misc.until_long ~pre:"p14" ~t ~k:steps (14 * 60_000) in
      [ { tr_name = "transmit";
          blocks =
            [ { name = "init"; body = [ Config (tx, line ~idle:Low ()); Stamp t ] };
              { name = "Next"; body = [ Pop (flags, f); If (R high_speed, s7 @ [ Goto "p7_long" ], s14 @ [ Goto "p14_long" ]) ] } ]
            @ b14 @ [ { name = "p14_end"; body = [ Goto "Frame" ] } ] @ b7
            @ [ { name = "Frame"; body = [ Stamp t; put (K 0x0F); Set (acc, K 0); Set (hi, K 0); Set (nb, K 0); Set (k, K 16) ] };
                (* a channel's 11 bits onto the bits not yet sent (nb < 8 of them) *)
                { name = "Chan";
                  body =
                    [ Pop (chans, ch);
                      If (Op (Ltu, K 5, R nb), [ Set (hi, Op (Shr, R ch, Op (Sub, K 16, R nb))) ], []);
                      Set (acc, Op (Or, R acc, Op (Shl, R ch, R nb))); Set (nb, Op (Add, R nb, K 11)) ] };
                { name = "Bytes";
                  body =
                    [ put (Ext (R acc, 0, 8)); Set (acc, Op (Or, Op (Shr, R acc, K 8), Op (Shl, R hi, K 8))); Set (hi, K 0); Set (nb, Op (Sub, R nb, K 8));
                      If (Op (Ltu, K 7, R nb), [ Goto "Bytes" ], []);
                      Set (k, Op (Sub, R k, K 1)); If (Op (Ne, R k, K 0), [ Goto "Chan" ], []);
                      put (R f); put ~last:true (K 0); Goto "Next" ] } ] } ])

let sbus_receiver () =
  let rx = pin "sbus_rx" in
  proc "sbus_receiver" [ (rx, `In) ] (fun () ->
      let chans = chan ~to_host:true ~depth:16 "rx_channels" and status = chan ~to_host:true "rx_status" in
      let w = var "w" 12 and acc = var "acc" 16 and hi = var "hi" 8 and nb = var "nb" 5 and k = var "k" 5 and bad = var "bad" 1 and fl = var "fl" 8 in
      let g = gap rx in
      let report s = Push (status, Op (Or, K (s lsl 8), R fl)) in
      [ { tr_name = "receive_frames";
          blocks =
            [ { name = "init"; body = [ Config (rx, line ~start_on:Rise ()); Put (rx, rx_word ~rep:true 12, None) ] };
              { name = "Sync"; body = [ On []; Wait ([ (Level g, None) ], None); Abort (`Port rx); Put (rx, rx_word ~rep:true 12, None) ] };
              { name = "Header";
                body =
                  [ Get (rx, w, 12); If (Op (Or, Op (Or, stop_bad w, par_bad w), Op (Ne, Lib_async.char_data w, K 0x0F)), [ Goto "Sync" ], []);
                    Set (acc, K 0); Set (hi, K 0); Set (nb, K 0); Set (k, K 22); Set (bad, K 0); Set (fl, K 0); On [ (Level g, "Lost") ] ] };
              (* 22 bytes to 16 channels, LSB first *)
              { name = "Byte";
                body =
                  [ Get (rx, w, 12); If (stop_bad w, [ report 1; Goto "Sync" ], []); Set (bad, Op (Or, R bad, par_bad w));
                    If (Op (Ltu, K 8, R nb), [ Set (hi, Op (Shr, Lib_async.char_data w, Op (Sub, K 16, R nb))) ], []);
                    Set (acc, Op (Or, R acc, Op (Shl, Lib_async.char_data w, R nb))); Set (nb, Op (Add, R nb, K 8));
                    If (Op (Ltu, K 10, R nb), [ Push (chans, Ext (R acc, 0, 11)); Set (acc, Op (Or, Op (Shr, R acc, K 11), Op (Shl, R hi, K 5))); Set (hi, K 0); Set (nb, Op (Sub, R nb, K 11)) ], []);
                    Set (k, Op (Sub, R k, K 1)); If (Op (Ne, R k, K 0), [ Goto "Byte" ], []) ] };
              { name = "Tail";
                body =
                  [ Get (rx, w, 12); If (stop_bad w, [ report 1; Goto "Sync" ], []); Set (bad, Op (Or, R bad, par_bad w)); Set (fl, Lib_async.char_data w);
                    Get (rx, w, 12); If (stop_bad w, [ report 1; Goto "Sync" ], []); Set (bad, Op (Or, R bad, par_bad w));
                    If (Op (Ne, Lib_async.char_data w, K 0), [ report 2; Goto "Sync" ], []);
                    If (R bad, [ report 1 ], [ report 0 ]); Goto "Sync" ] };
              { name = "Lost"; body = [ report 3; Goto "Sync" ] } ] } ])

let sbus_receiver_raw () =
  let rx = pin "sbus_inv" in
  proc "sbus_receiver_raw" [ (rx, `In) ] (fun () ->
      let bytes = chan ~to_host:true "rx_bytes" in
      let w = var "w" 12 and first = var "first" 1 and n = var "n" 5 in
      let g = gap rx in
      let push bad = Push (bytes, Op (Or, Op (Or, Op (Shl, R first, K 9), Op (Shl, bad, K 8)), Lib_async.char_data w)) in
      [ { tr_name = "receive_raw";
          blocks =
            [ { name = "init"; body = [ Config (rx, line ~start_on:Rise ()) ] };
              { name = "Sync"; body = [ Wait ([ (Level g, None) ], None); Abort (`Port rx); Put (rx, rx_word ~rep:true 12, None); Set (first, K 1); Set (n, K 0) ] };
              { name = "Byte";
                body =
                  [ Get (rx, w, 12); If (stop_bad w, [ push (K 1); Goto "Sync" ], []); push (par_bad w); Set (first, K 0); Set (n, Op (Add, R n, K 1));
                    If (Op (Eq, R n, K 25), [ Goto "Sync" ], []); Goto "Byte" ] } ] } ])

let all = [ ("sbus_transmitter", sbus_transmitter, []); ("sbus_receiver", sbus_receiver, []); ("sbus_receiver_raw", sbus_receiver_raw, []) ]
