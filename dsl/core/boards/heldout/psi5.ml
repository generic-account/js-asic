(* Held-out set 3: PSI5 synchronous mode, sensors answering the ECU's
   sync pulse in slots, and the ECU (docs/studies/heldout-3-src/psi5.ml,
   its spec notes) in the core. Host names: sensor param slot, FIFO
   sample, pins s_sync s_out, transaction answer; ECU FIFO frames, pins
   e_sync e_in, transaction ecu.

   125 kbit/s: 480 cycles a bit, Manchester cells of 240. PSI5's 0 is a
   rising edge mid-bit, Linecoder's manchester (IEEE 802.3) 1: the line's
   bits are PSI5's complement (one XOR in the thread; Linecoder's
   manchester_ii is the inverted wire). A frame: start bits 00, 10 data
   bits LSB first, CRC3 (x^3 + x + 1, start 111, over the data, MSB
   first): the barrel's CRC op, reflected (data LSB first; the reflected
   state's bit 0 is x^2's, sent first).
   Sensor: the frame worked out before the trigger (the sync's rise),
   put At the trigger's stamp + slot.
   ECU: a 1500-cycle sync pulse every 30000 cycles (exact, At); frames
   read from the first edge (resync on both edges: from idle the read
   starts at the first edge, S1's middle): a raw word of 3 cells (S1's
   second half, S2: high low high), then the 13 bits as 8 + 5 (the coder
   fresh after a raw word: at a bit's start; one 13-bit word behind the
   raw one reads its bits 9..12 as 0 on Core_interp, set3.md); the
   period's end (a deadline, Lib_misc.wait_by) cuts the reads. (A hunt for 00's cells is refused: compile/core hunts
   only on codes of one cell a bit.) *)
open Jscore
open Core
open Lib

let cell = 240
let crc3 = { width = 3; poly = 0b011; lsb = true }
let line ?start_on ?resync ?hunt ?idle () = coder ?start_on ?resync ?hunt ?idle ~code:Linecoder.manchester (rate (K (cell / 2)) (K (cell / 2)))

(* c := the CRC3 of the 10 bits of v, d0 first *)
let crc_of c v = [ Set (c, K 7); Crc (c, None, crc3, Ext (v, 0, 8), 8); Crc (c, None, crc3, Ext (v, 8, 2), 2) ]

let psi5_sensor () =
  let s_sync = pin "s_sync" and s_out = pin "s_out" in
  proc "psi5_sensor" [ (s_sync, `In); (s_out, `Out) ] (fun () ->
      let slot = param "slot" 16 and sample = chan ~to_host:false "sample" in
      let value = var "value" 10 and c3 = var "c3" 16 and w = var "w" 16 and t = var "t" 16 in
      let trig = rises s_sync in
      [ { tr_name = "answer";
          blocks =
            [ { name = "init"; body = require ~lo:200 ~hi:30000 slot 1 @ [ Config (s_out, line ~idle:Low ()); delay 8 (* the sync pin's reset rise *) ] };
              { name = "loop";
                body =
                  [ If (Ev (Data sample), [ Pop (sample, value) ], []) ]
                  @ crc_of c3 (R value)
                  @ [ Set (w, Op (Xor, Op (Or, Op (Or, K 0b11, Op (Shl, R value, K 2)), Op (Shl, Ext (R c3, 0, 3), K 12)), K 0x7FFC)) ]
                  @ wait_edge trig
                  @ [ Stamp t ] @ Lib_async.after t (R slot)
                  @ [ Put (s_out, tx_word ~last:true (R w) 15, Some t); Goto "loop" ] } ] } ])

let psi5_ecu () =
  let e_sync = pin "e_sync" and e_in = pin "e_in" in
  proc "psi5_ecu" [ (e_sync, `Out); (e_in, `In) ] (fun () ->
      let frames = chan ~to_host:true "frames" in
      let t = var "t" 16 and tn = var "tn" 16 and a = var "a" 3 and b = var "b" 8 and c = var "c" 5 and rdata = var "rdata" 10 and want = var "want" 16 in
      let quiet = stable_for (is_low e_in) 720 in
      let head = Word { v = K 0; n = K 3; drive = false; read = true; check = `No; rep = false; last = false; raw = true; alt = false } in
      let margin = 64 in
      let s = var "s" 16 and rem = var "rem" 16 in
      let by evs = Lib_misc.wait_by ~s ~rem tn evs ~late:"Next" in
      [ { tr_name = "ecu";
          blocks =
            [ { name = "init"; body = [ Config (e_sync, Lib_clocked.seg_pin ~idle:Low ()); Config (e_in, line ~resync:Both ()); Stamp t; Set (t, Op (Add, R t, K 100)) ] };
              { name = "Sync";
                body = [ Put (e_sync, Seg { level = `High; len = K 1500 }, Some t); Put (e_sync, Seg { level = `Low; len = K 0 }, None); Set (tn, Op (Add, R t, K (30_000 - margin))) ] };
              { name = "Frame";
                body =
                  [ Put (e_in, head, None); Put (e_in, rx_word 8, None) ]
                  @ by [ (Result e_in, None) ]
                  @ [ Get (e_in, a, 3); Put (e_in, rx_word ~last:true 5, None) ]
                  @ by [ (Result e_in, None) ]
                  @ [ Get (e_in, b, 8) ]
                  @ by [ (Result e_in, None) ]
                  @ [ Get (e_in, c, 5);
                      If (Op (Ne, R a, K 0b101), [ Push (frames, K 0); Goto "Quiet" ], []);
                      Set (rdata, Op (Xor, Op (Or, R b, Op (Shl, Ext (R c, 0, 2), K 8)), K 0x3FF)) ]
                  @ crc_of want (R rdata)
                  @ [ Push (frames, Op (Or, Op (Or, R rdata, K 0x400), Op (Shl, Op (Eq, Ext (R want, 0, 3), Op (Xor, Ext (R c, 2, 3), K 7)), K 11))) ] };
              { name = "Quiet"; body = by [ (Level quiet, Some "Frame") ] };
              { name = "Next"; body = [ Abort (`Port e_in); Set (t, Op (Add, R tn, K margin)) ] @ Lib_misc.at_by ~s ~rem t @ [ Goto "Sync" ] } ] } ])

let all = [ ("psi5_sensor", psi5_sensor, []); ("psi5_ecu", psi5_ecu, []) ]
