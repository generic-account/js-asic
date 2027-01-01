(* Pulse-width lines in the core: dsl/fanout/ws2812.ml and
   dsl/fanout/dshot.ml (bench: t_fanout_misc.ml ws2812,
   t_fanout_bus.ml dshot), with the old host names. A bit is a few
   cells of Linecoder's pulse codes (ws2812: high, the bit, low; dshot:
   3 high, 2 the bit, 1 the bit, 2 low, of 8), run by the port's coder
   (package R5: the bank). 60 MHz. *)
open Jscore
open Core
open Lib

(* ---- WS2812: 75 cycles a bit, 3 cells of 25 (T0H 25, T1H 50; the old
   board's 24 / 48: within the bench's slack). A pixel (24 bits) comes
   from the host as 2 words, low first (Bhost): bits 23..16 go first ---- *)

let strip () =
  let dout = pin "dout" in
  proc "strip" [ (dout, `Out) ] (fun () ->
      let count = param "count" 10 and sent = var "sent" 10 and lo = var "lo" 16 and hi = var "hi" 8 in
      let pixels = chan ~to_host:false ~depth:32 "pixels" in
      (* the latch: 300 us low after the last bit (a Seg behind it, then one
         more: its start is the hold's end) *)
      let latch = hold_for dout ~level:`Low 18000 @ [ Put (dout, Seg { level = `Low; len = K 0 }, None); Wait ([ (Taken dout, None) ], None) ] in
      [ { tr_name = "show";
          blocks =
            [ { name = "start"; body = [ Config (dout, coder ~idle:Low ~msb:true ~code:Linecoder.ws2812 (rate (K 12) (K 13))); Set (sent, K 0) ] };
              { name = "Pixel";
                body =
                  [ If (Op (Eq, R sent, R count), [ Goto "Latch" ], []);
                    (* the old stream's else: the host has no pixel *)
                    If (Op (Xor, Ev (Data pixels), K 1), [ End (Some 0) ], []);
                    Pop (pixels, lo); Pop (pixels, hi);
                    Put (dout, tx_word (R hi) 8, None);
                    Set (sent, Op (Add, R sent, K 1));
                    (* the strip's last pixel, or the host has no next one
                       now (the old board finds that a pixel later): the
                       word ends the frame (last: no next bit's high cell) *)
                    If (Op (Or, Op (Eq, R sent, R count), Op (Xor, Ev (Data pixels), K 1)),
                        [ Put (dout, tx_word ~last:true (R lo) 16, None); If (Op (Eq, R sent, R count), [ Goto "Latch" ], []); End (Some 0) ],
                        [ Put (dout, tx_word (R lo) 16, None) ]);
                    Goto "Pixel" ] };
              { name = "Latch"; body = latch } ] } ])

(* ---- DShot600: 100 cycles a bit, 5 cells of 20: high, high, the bit
   twice, low (a 0 high 40, a 1 80; the old 38 / 75: within the bench's
   slack; Linecoder's dshot, 8 cells, would need cells of 12.5). The word: repeat(4)
   throttle(11) telemetry(1); the frame its low 12 bits and the XOR of
   their nibbles, MSB first; a pause (at least 120 cycles, 2 us) low
   between frames. The last word is sent again until the next one: a word
   goes 1 + repeat times before the FIFO's next replaces it ---- *)

let dshot5 =
  let open Linecoder in
  mk ~ends:0 "dshot 5 cells" [| const true 1; const true 2; [| e false false 3; e true false 3 |]; [| e false true 4; e true true 4 |]; const false 0 |]

let esc_driver () =
  let esc = pin "esc" in
  proc "esc_driver" [ (esc, `Io) ] (fun () ->
      let pause = param "pause" 16 and word = var "word" 16 and left = var "left" 4 and f = var "f" 16 and p = var "p" 16 and r = var "r" 10 in
      let commands = chan ~to_host:false "commands" in
      let next =
        [ If (Op (Eq, R left, K 0), [ If (Ev (Data commands), [ Pop (commands, word); Set (left, Ext (R word, 12, 4)) ], []) ], [ Set (left, Op (Sub, R left, K 1)) ]);
          Set (f, Op (Xor, Op (Xor, Ext (R word, 8, 4), Ext (R word, 4, 4)), Ext (R word, 0, 4)));
          Set (f, Op (Or, Op (Shl, Ext (R word, 0, 12), K 4), R f)) ]
      in
      [ { tr_name = "run";
          blocks =
            [ { name = "start"; body = [ Config (esc, coder ~idle:Low ~msb:true ~code:dshot5 (rate (K 10) (K 10))) ] };
              (* the next frame is made while this one goes (the word for
                 it taken then: a frame before the old board takes it) *)
              { name = "First"; body = next };
              (* last: the frame ends after its last bit's cells (a
                 non-last word owns the next bit's leading cells) *)
              { name = "Frame"; body = Put (esc, tx_word ~last:true (R f) 16, None) :: next };
              { name = "Wait_pause";
                body =
                  [ (* the pause p = 1024 m + r + 120 low: m segments of 1024,
                       then r + 60 (r < 1024: at least 60 long, so the
                       next Put lands in it) and 60 *)
                    Set (p, R pause);
                    If (Op (Ltu, R p, K 120), [ Set (p, K 120) ], []);
                    Set (p, Op (Sub, R p, K 120));
                    Set (r, R p) ] };
              { name = "Pause";
                body =
                  [ If (Op (Geu, R p, K 1024), [ Put (esc, Seg { level = `Low; len = K 1024 }, None); Set (p, Op (Sub, R p, K 1024)); Goto "Pause" ], []);
                    Put (esc, Seg { level = `Low; len = Op (Add, R r, K 60) }, None);
                    Put (esc, Seg { level = `Low; len = K 60 }, None);
                    Goto "Frame" ] } ] } ])

(* ---- Bidirectional DShot (dsl/fanout/dshot.ml run_bidir; bench
   t_fanout_bus.ml dshot_bidir): the frame inverted (dshot5's cells
   complemented: low pulses; the pin idles released, high on the ESC's
   pull-up), its CRC nibble inverted. Then the ESC's answer on the same
   pin: 21 bits at 750 kbit/s (80 cycles, Nrzi, re-timed on falls),
   from its first fall (a read word from idle starts at a resync edge);
   no first 5 bits within 60 us (3600 cycles) and their 400 of the
   frame's end: No_answer (1). The start bit (the fall itself: not
   checked, the old board's [expect vdd]; its Nrzi value is the
   interpreter's and the RTL's point of difference: from idle the
   interpreter reads it against the idle level, a transition, 0, the RTL
   against the level at the edge, 1: docs/old-dsl-removal.md 4) and 4
   GCR quintets (read
   inverted: a transition a 0, as the old board's not_gcr), each a nibble
   by the table (16: no code, Bad_code 2);
   the 4 nibbles XOR to F (else Bad_crc 3); Good (0) @ the first 3
   nibbles. telemetry: status(2) @ value(12). After each answer the
   pause (at least 120 cycles), released: a timed wait ---- *)

let ungcr = [| 16; 16; 16; 16; 16; 16; 16; 16; 16; 9; 10; 11; 16; 13; 14; 15; 16; 16; 2; 3; 16; 5; 6; 7; 16; 0; 8; 1; 16; 4; 12; 16 |]

let esc_driver_bidir () =
  let esc = pin "esc" in
  proc "esc_driver_bidir" [ (esc, `Io) ] (fun () ->
      let pause = param "pause" 16 and word = var "word" 16 and left = var "left" 4 and f = var "f" 16 and p = var "p" 16 and t = var "t" 16 and s = var "s" 16 and rem = var "rem" 16 in
      let hi = var "hi" 5 and lo = var "lo" 16 and n3 = var "n3" 5 and n2 = var "n2" 5 and n1 = var "n1" 5 and n0 = var "n0" 5 in
      let commands = chan ~to_host:false "commands" and telemetry = chan ~to_host:true ~depth:4 "telemetry" in
      let gcr = table "ungcr" ungcr in
      let frame = coder ~idle:Released ~msb:true ~code:(Linecoder.inverted dshot5) (rate (K 10) (K 10)) in
      let reply = coder ~idle:Released ~msb:true ~resync:Fall ~code:Linecoder.nrzi (rate (K 40) (K 40)) in
      let report st v = [ Push (telemetry, Op (Or, K (st lsl 12), v)); Goto "Pause_wait" ] in
      let stamp = [ Stamp t; Set (p, R pause); If (Op (Ltu, R p, K 120), [ Set (p, K 120) ], []) ] in
      [ { tr_name = "run_bidir";
          blocks =
            [ { name = "Next";
                body =
                  [ If (Op (Eq, R left, K 0), [ If (Ev (Data commands), [ Pop (commands, word); Set (left, Ext (R word, 12, 4)) ], []) ], [ Set (left, Op (Sub, R left, K 1)) ]);
                    Set (f, Op (Xor, Op (Xor, Op (Xor, Ext (R word, 8, 4), Ext (R word, 4, 4)), Ext (R word, 0, 4)), K 0xF));
                    Set (f, Op (Or, Op (Shl, Ext (R word, 0, 12), K 4), R f));
                    Config (esc, frame);
                    Put (esc, tx_word ~last:true (R f) 16, None);
                    (* the reply's coder once the frame is out: a read word
                       from idle starts at the next resync edge, the
                       answer's first fall *)
                    Config (esc, reply);
                    Put (esc, rx_word 5, None);
                    Put (esc, rx_word ~last:true 16, None);
                    Wait ([ (Result esc, None) ], within (3600 + (5 * 80)) "No_answer");
                    Get (esc, hi, 5);
                    Wait ([ (Result esc, None) ], None);
                    Get (esc, lo, 16) ]
                  @ stamp
                  @ [ Set (n3, Idx (gcr, Op (Xor, Op (Or, Op (Shl, Ext (R hi, 0, 4), K 1), Ext (R lo, 15, 1)), K 31)));
                    Set (n2, Idx (gcr, Op (Xor, Ext (R lo, 10, 5), K 31)));
                    Set (n1, Idx (gcr, Op (Xor, Ext (R lo, 5, 5), K 31)));
                    Set (n0, Idx (gcr, Op (Xor, Ext (R lo, 0, 5), K 31)));
                    If (Ext (Op (Or, Op (Or, R n3, R n2), Op (Or, R n1, R n0)), 4, 1), report 2 (K 0), []);
                    If (Op (Ne, Ext (Op (Xor, Op (Xor, R n3, R n2), Op (Xor, R n1, R n0)), 0, 4), K 0xF), report 3 (K 0), []) ]
                  @ report 0 (Op (Or, Op (Or, Op (Shl, Ext (R n3, 0, 4), K 8), Op (Shl, Ext (R n2, 0, 4), K 4)), Ext (R n1, 0, 4))) };
              { name = "No_answer"; body = (Abort (`Port esc) :: stamp) @ report 1 (K 0) };
              (* the thread waits (the pin released at the reply coder's
                 idle) from the stamp taken at the answer's end (before
                 the decode, whose time is the target's) or the timeout:
                 At_t steps of at most 30000 (the rest at least 120), the
                 last by Lib_misc.wait_by, as the schedule check needs
                 after the reply's event *)
              { name = "Pause_wait";
                body =
                  [ If (Op (Geu, R p, K 30120), [ Set (t, Op (Add, R t, K 30000)); Wait ([], Some (At_t t, None)); Set (p, Op (Sub, R p, K 30000)); Goto "Pause_wait" ], []);
                    Set (t, Op (Add, R t, R p)) ]
                  @ Lib_misc.wait_by ~lead:64 ~s ~rem t [] ~late:"Next"
                  @ [ Goto "Next" ] } ] } ])
