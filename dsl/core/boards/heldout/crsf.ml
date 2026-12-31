(* Held-out set 3: the CRSF TX module's side (docs/studies/heldout-3-src/crsf.ml,
   its spec notes) in the core. Host names: FIFOs payload frames status
   reply, param plen, pins crsf_tx (driven, released at rest) crsf_rx
   (the same wire, tied on the board), transaction serve; status codes
   Other_frame 0, Framing 1, No_reply 2, Replied 3.

   420 kbaud at 143 cycles a bit, 8N1. A frame after 50 us of idle wire:
   one repeating 10-bit read word from each start fall; EE, len, type,
   len - 2 payload bytes to the host, the CRC byte; [type @ crc] to
   frames (the host checks it, as the old program: the core's Crc
   statement takes a byte's value MSB first whatever the wire's order,
   so the chip could, one statement a byte). An RC frame (type 16) with
   the answer queued: 20 us after the frame's end, EA, n, the n reply
   bytes, the wire released after them; the read stopped meanwhile.
   The old program's [has_data reply ~words:n] (n entries) has no core
   event (Data: one entry): the answer goes once one byte is queued. *)
open Jscore
open Core
open Lib

let bit = 143
let ha = bit / 2 and hb = bit - (bit / 2)

let crsf_module () =
  let crsf_tx = pin "crsf_tx" and crsf_rx = pin "crsf_rx" in
  proc "crsf_module" [ (crsf_tx, `Io); (crsf_rx, `In) ] (fun () ->
      let payload = chan ~depth:64 ~to_host:true "payload" and frames = chan ~to_host:true "frames" and status = chan ~to_host:true "status" in
      let reply = chan ~depth:64 ~to_host:false "reply" and plen = param "plen" 8 in
      let w = var "w" 16 and b = var "b" 8 and n = var "n" 8 and len = var "len" 8 and typ = var "typ" 8 and k = var "k" 8 in
      let idle = Lib_misc.held_long (Spin crsf_rx) 3000 in
      let report e = Push (status, K e) in
      (* the next character into b; a bad stop bit: Bad *)
      let char = [ Get (crsf_rx, w, 10); If (Op (Eq, Lib_async.char_stop w, K 0), [ Goto "Bad" ], []); Set (b, Lib_async.char_data w) ] in
      let cw, cn = Lib_async.char_word (R b) in
      let send = Put (crsf_tx, tx_word cw cn, None) in
      [ { tr_name = "serve";
          blocks =
            [ { name = "init"; body = [ Config (crsf_tx, coder ~idle:Released (rate (K ha) (K hb))); Config (crsf_rx, coder ~start_on:Fall (rate (K ha) (K hb))) ] };
              { name = "Hunt";
                body =
                  [ Abort (`Port crsf_rx); Set (n, Op (Add, R plen, K 2)); Wait ([ (Level idle, None) ], None); Put (crsf_rx, rx_word ~rep:true 10, None) ]
                  @ char
                  @ [ If (Op (Ne, R b, K 0xEE), [ report 0; Goto "Hunt" ], []) ]
                  @ char @ [ Set (len, R b) ] @ char @ [ Set (typ, R b); Set (k, Op (Sub, R len, K 2)) ] };
              { name = "Payload"; body = [ If (Op (Eq, R k, K 0), [ Goto "Crc" ], []) ] @ char @ [ Push (payload, R b); Set (k, Op (Sub, R k, K 1)); Goto "Payload" ] };
              { name = "Crc";
                body =
                  char
                  @ [ Push (frames, Op (Or, Op (Shl, R typ, K 8), R b)); If (Op (Ne, R typ, K 0x16), [ report 0; Goto "Hunt" ], []);
                      If (Ev (Data reply), [], [ report 2; Goto "Hunt" ]);
                      (* the turnaround: the CRC byte's stop bit read, its rest, 20 us, less the start's 3 *)
                      Abort (`Port crsf_rx); delay (hb + 1200 - 3); Set (b, K 0xEA); send; Set (b, R n); send; Set (k, R n) ] };
              { name = "Reply"; body = [ If (Op (Eq, R k, K 0), [ Goto "Sent" ], []); Pop (reply, b); send; Set (k, Op (Sub, R k, K 1)); Goto "Reply" ] };
              { name = "Sent"; body = [ Put (crsf_tx, Seg { level = `Released; len = K 0 }, None); report 3; Goto "Hunt" ] };
              { name = "Bad"; body = [ report 1; Goto "Hunt" ] } ] } ])

let all = [ ("crsf_module", crsf_module, []) ]
