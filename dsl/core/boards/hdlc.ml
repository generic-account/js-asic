(* HDLC framing in the core: dsl/fanout/hdlc.ml (bench t_fanout_sync.ml
   hdlc), with the old host names. Both lines clocked by the modem
   (Clock_in, sampled at the rise, changed after the fall), LSB first,
   under Linecoder's hdlc_nrz code (a 0 after five 1s; six 1s a
   violation: the port's mis flag); flags and the abort's 1s raw.

   Transmit: flags between frames, each as 7 bits and 1 (the next frame
   is decided as a flag's last bit starts, as the old Fill after each
   flag); a frame: a flag, its bytes and the FCS (CRC-CCITT, preset 1s,
   sent inverted) coded, a flag. A push to abort_request (any time:
   the ~on) cuts the frame, TxD high at once, sends 8 ones (raw) and
   drops the frame's other bytes.

   Receive: bytes coded, one word ahead; the violation (the sixth 1)
   ends them: the port aborted, the 7th bit read raw: 0 a flag (the
   frame's end: its status, its bytes already pushed), 1 an abort
   (status 3; idle 1s if no bytes). Before the first flag the same
   reads, not kept (a software hunt: Linecoder cannot hunt through
   hdlc's code, not one cell a bit). Status words (18 bits, low first):
   the count, then 0 good, 1 FCS error, 2 under 4 bytes (2.2.9), 3
   aborted.

   Rings: the old board's declaration sizes the image's: its 512-byte
   rings (a word a byte: 1040 words of rings, the data SRAM holds 1024)
   are 256 now (dsl/fanout/hdlc.ml, frames up to 256 bytes: a frame is
   queued whole before its length). *)
open Jscore
open Core
open Lib

let fcs16 = { width = 16; poly = 0x1021; lsb = true }

let transmitter () =
  let txc = pin "txc" and txd = pin "txd" in
  proc "hdlc_transmitter" [ (txc, `In); (txd, `Out) ] (fun () ->
      let length = var "length" 16 and sent = var "sent" 16 and b = var "b" 8 and crc = var "crc" 16 and request = var "request" 1 in
      let tx_bytes = chan ~to_host:false ~depth:256 "tx_bytes" and tx_length = chan ~to_host:false ~depth:4 "tx_length" in
      let abort_request = chan ~to_host:false ~depth:4 "abort_request" in
      let line = coder ~idle:High ~code:Linecoder.hdlc_nrz (Clock_in { clock = txc; sample = Rise; hold = 0 }) in
      let raw v n = Word { v = K v; n = K n; drive = true; read = false; check = `No; rep = false; last = false; raw = true; alt = false } in
      let put it = Put (txd, it, None) in
      let on_abort = On [ (Data abort_request, "Abort") ] in
      [ { tr_name = "transmit";
          blocks =
            [ (* a raw 1 first (TxD idles high: no edge), so the first flag starts
                 at a TxC fall, not at the thread's start *)
              { name = "Start"; body = [ Config (txd, line); put (raw 1 1) ] };
              { name = "Fill"; body = [ on_abort; If (Ev (Data tx_length), [ Goto "Frame" ], []); put (raw 0x7E 7); put (raw 0 1); Wait ([ (Taken txd, None) ], None); Goto "Fill" ] };
              { name = "Frame";
                body =
                  [ Pop (tx_length, length); put (raw 0x7E 8) (* the opening flag first: it continues the fill's grid *);
                    If (Op (Or, Op (Ltu, R length, K 2), Op (Ltu, K 256, R length)), [ End (Some 0) ], []);
                    Set (crc, K 0xFFFF); Set (sent, K 0) ] };
              { name = "Tx_byte";
                body =
                  [ If (Op (Eq, R sent, R length), [ Goto "Tx_fcs" ], []);
                    If (Op (Xor, Ev (Data tx_bytes), K 1), [ Goto "Aborting" ], []);
                    Pop (tx_bytes, b); put (tx_word (R b) 8); Crc (crc, None, fcs16, R b, 8); Set (sent, Op (Add, R sent, K 1)); Goto "Tx_byte" ] };
              { name = "Tx_fcs"; body = [ Set (crc, Op (Xor, R crc, K 0xFFFF)); put (tx_word (R crc) 16); put (raw 0x7E 8); Set (length, K 0); Set (sent, K 0); Goto "Fill" ] };
              (* the ~on: cut at once, TxD high *)
              { name = "Abort"; body = [ Abort (`Port txd); put (Seg { level = `High; len = K 0 }); Pop (abort_request, request) ] };
              (* last: TxD idles high after it (the drop may take long); the fill restarts from idle *)
              { name = "Aborting"; body = [ put (Word { v = K 0xFF; n = K 8; drive = true; read = false; check = `No; rep = false; last = true; raw = true; alt = false }) ] };
              { name = "Drop"; body = [ If (Op (Eq, R sent, R length), [ Set (length, K 0); Set (sent, K 0); Goto "Fill" ], []); Pop (tx_bytes, b); Set (sent, Op (Add, R sent, K 1)); Goto "Drop" ] } ] } ])

let receiver () =
  let rxc = pin "rxc" and rxd = pin "rxd" in
  proc "hdlc_receiver" [ (rxc, `In); (rxd, `In) ] (fun () ->
      let count = var "count" 16 and v = var "v" 16 and crc = var "crc" 16 and opened = var "opened" 1 in
      let rx_bytes = chan ~to_host:true ~depth:256 "rx_bytes" and rx_status = chan ~to_host:true ~depth:8 "rx_status" in
      let line = coder ~code:Linecoder.hdlc_nrz (Clock_in { clock = rxc; sample = Rise; hold = 0 }) in
      let put it = Put (rxd, it, None) in
      let report st = [ Push (rx_status, R count); Push (rx_status, K st); Goto "Opened" ] in
      [ { tr_name = "receive_frames";
          blocks =
            [ { name = "Start"; body = [ Config (rxd, line) ] };
              (* the first flag: words read (not kept) until six 1s and a 0
                 (Linecoder cannot hunt through hdlc's code: not one cell a bit) *)
              { name = "Hunt"; body = [ Set (opened, K 0) ] };
              { name = "Opened"; body = [ Abort (`Port rxd); put (rx_word 8); put (rx_word 8); Set (count, K 0); Set (crc, K 0xFFFF) ] };
              { name = "Bytes";
                body =
                  [ Wait ([ (Flag rxd, Some "Closing"); (Result rxd, None) ], None); Get (rxd, v, 8); put (rx_word 8);
                    If (R opened, [ Push (rx_bytes, R v); Crc (crc, None, fcs16, R v, 8); Set (count, Op (Add, R count, K 1)) ], []); Goto "Bytes" ] };
              (* six 1s: a 0 makes them a flag, a 1 an abort *)
              { name = "Closing";
                body =
                  [ Abort (`Port rxd); put (Word { v = K 0; n = K 1; drive = false; read = true; check = `No; rep = false; last = true; raw = true; alt = false });
                    Get (rxd, v, 1);
                    If (Op (Xor, R opened, K 1), [ If (R v, [ Goto "Hunt" ], []); Set (opened, K 1); Goto "Opened" ], []);
                    If (R v, [ If (Op (Eq, R count, K 0), [ Goto "Hunt" ], []); Push (rx_status, R count); Push (rx_status, K 3); Goto "Hunt" ], []);
                    If (Op (Eq, R count, K 0), [ Goto "Opened" ], []) ]
                  @ [ If (Op (Ltu, R count, K 4), report 2, []);
                      (* the residue of a good frame, its FCS included (X.25: 0xF0B8 before the inversion) *)
                      If (Op (Ne, R crc, K 0xF0B8), report 1, []) ]
                  @ report 0 } ] } ])
