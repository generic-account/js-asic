(* Family (e), timed and misc boards in the core (W7e): the old benches'
   processes (dsl/interp/test, dsl/fanout) by their old names and host
   names. Times in cycles. *)
open Jscore
open Core
open Lib
open Lib_misc

(* ---- t_paths "timers": stable (a run-time length; a flag's, restarted)
   and ~elapsed. Host: param plen, vars e1 e2 e3 (read), FIFO log; pin a.
   ~elapsed is exact where both ends are edges (e2: the rise to the fall,
   from a port stamping a's edges); e1 and e3 run from the wait's start
   (a Stamp: a window, the target's own cycle). *)
let timer () =
  let a = pin "a" in
  proc "timer" [ (a, `In) ] (fun () ->
      let plen = param "plen" 16 and len = var "len" 16 and f = flag "f" in
      let e1 = var "e1" 16 and e2 = var "e2" 16 and e3 = var "e3" 4 and t = var "t" 16 and x = var "x" 16 in
      let log = chan ~to_host:true "log" in
      let hi = is_high a and lo = is_low a in
      let fs = entry (Sflag f) ~mode:(Held 49) (fun a _ _ _ -> a) in
      let push v = Push (log, K v) in
      [ { tr_name = "timers";
          blocks =
            [ { name = "init"; body = [ Config (a, edges Rise); Set (len, R plen) ] } ]
            @ stable_rt ~pre:"stable" ~hi ~lo ~len ~t
            @ [ { name = "flag";
                  body =
                    [ push 1; Set (f, K 1); Wait ([ (Level fs, None) ], None); push 2 ]
                    (* f := vdd (a restart), hold 20, f := vdd: the last store restarts it *)
                    @ [ delay 20 ] @ restart f @ [ Wait ([ (Level fs, None) ], None); push 3 ] };
                { name = "elapsed";
                  body =
                    (* e1: the wait's start to a's rise *)
                    [ Stamp t ] @ next_edge a x @ [ Set (e1, Op (Sub, R x, R t)) ]
                    (* e2: the rise to the fall *)
                    @ [ Config (a, edges Fall); Get (a, e2, 16); Set (e2, Op (Sub, R e2, R x)) ]
                    @ [ delay 100; Config (a, edges Rise); Stamp t ] @ next_edge a x
                    @ saturate e3 4 (Op (Sub, R x, R t)) @ [ End None ] } ] } ])

(* ---- t_paths "long_stable": stables past one entry. Host: pins la
   (in), lq (out). lv := 1 at the start, a hold of 1200000, then a stable
   of lv for 2000000 (from its store): a deadline chain from the store's
   Stamp; la's stables of 1100000: a held cascade on the pin. *)
let long_timer () =
  let la = pin "la" and lq = pin "lq" in
  proc "long_timer" [ (la, `In); (lq, `Out) ] (fun () ->
      let t = var "t" 16 and k = var "k" 16 in
      let st = held_long (Spin la) 1_100_000 and lo = is_low la in
      let drive l len = Put (lq, Seg { level = l; len = K len }, None) in
      let pre, chain = until_long ~pre:"lv" ~t ~k 2_000_000 in
      [ { tr_name = "long_waits";
          blocks =
            [ { name = "init"; body = [ Config (lq, coder ~idle:Low (rate (K 1) (K 1))); Stamp t ] @ pre } ]
            @ chain
            @ [ { name = "s1"; body = [ drive `High 0; Wait ([ (Level st, None) ], None); drive `Low 0; Wait ([ (Level lo, None) ], None) ] };
                { name = "s2"; body = [ Wait ([ (Level st, None) ], None); drive `High 1000; drive `Low 0; End None ] } ] } ])

(* ---- t_fuzz Ctl20: an SPI controller, mode 0, SCK period 20, three
   bytes out. Host: params b0 b1 b2; pins sck mosi (out), cs_n (inout). *)
let ctl20 () =
  let sck = pin "sck" and mosi = pin "mosi" and cs_n = pin "cs_n" in
  proc "ctl20" [ (sck, `Out); (mosi, `Out); (cs_n, `Io) ] (fun () ->
      let b0 = param "b0" 8 and b1 = param "b1" 8 and b2 = param "b2" 8 and r = var "r" 8 in
      let spi = coder ~idle:High ~msb:true (Clock_out { clock = sck; a = 10; b = 10; cpol = false; cpha = false; od_clock = false; stretch = None }) in
      let seg l n = Put (cs_n, Seg { level = l; len = K n }, None) in
      [ { tr_name = "transfer";
          blocks =
            [ { name = "go";
                body =
                  [ Config (mosi, spi); Config (cs_n, coder (rate (K 1) (K 1))); delay 200; seg `Low 0; delay 20 ]
                  (* the last byte read back: its Get is the send's end *)
                  @ [ Put (mosi, tx_word (R b0) 8, None); Put (mosi, tx_word (R b1) 8, None);
                      Put (mosi, Word { v = R b2; n = K 8; drive = true; read = true; check = `No; rep = false; last = true; raw = false }, None);
                      Get (mosi, r, 8); delay 20; seg `High 20; seg `Released 0; End None ] } ] } ])

(* ---- dsl/fanout/sent.ml: SAE J2716 SENT transmitter. A tick is a bit
   of a Rate line (tick_cycles a bit); a pulse of v is 5 low ticks, 7
   high, then v more high: words of bits, queued back to back (one grid).
   Host: params tick_cycles num_nibbles pause_en frame_ticks legacy_crc,
   FIFO tx_frames (28 bits: two words, low first); pin sent_tx. Fails:
   Bad_config 0, Bad_pause 1. *)
let sent_transmitter () =
  let tx = pin "sent_tx" in
  proc "sent_transmitter" [ (tx, `Out) ] (fun () ->
      let tick = param "tick_cycles" 16 and nn = param "num_nibbles" 3 and pause_en = param "pause_en" 1 and frame_ticks = param "frame_ticks" 10
      and legacy = param "legacy_crc" 1 in
      let tx_frames = chan ~to_host:false "tx_frames" in
      let lo = var "lo" 16 and hi = var "hi" 16 and crc = var "crc" 4 and used = var "used" 10 and pad = var "pad" 10 and half = var "half" 16 and v = var "v" 16 in
      let tab = table "crc4" [| 0; 13; 7; 10; 14; 3; 9; 4; 1; 12; 6; 11; 15; 2; 8; 5 |] in
      let ones n = Put (tx, tx_word (K ((1 lsl n) - 1)) n, None) in
      let ones_e n = Put (tx, Word { v = K 0xFFFF; n; drive = true; read = false; check = `No; rep = false; last = false; raw = false }, None) in
      (* 5 low ticks then 7 high: LSB first *)
      let head = Put (tx, tx_word (K 0xFE0) 12, None) in
      let nibble x = [ Set (v, x); Set (used, Op (Add, R used, Op (Add, K 12, R v))); head; If (Op (Ne, R v, K 0), [ ones_e (R v) ], []) ] in
      let data k x = [ If (Op (Ltu, K k, R nn), [ Set (crc, Op (Xor, Idx (tab, R crc), x)) ] @ nibble x, []) ] in
      let nib w sh = Ext (R w, sh, 4) in
      [ { tr_name = "transmit";
          blocks =
            [ { name = "check";
                body =
                  [ Config (tx, coder ~idle:High (rate (K 1) (K 1)));
                    If (Op (Or, Op (Ltu, R tick, K 180), Op (Ltu, K 5400, R tick)), [ End (Some 0) ], []);
                    If (Op (Or, Op (Eq, R nn, K 0), Op (Ltu, K 6, R nn)), [ End (Some 0) ], []);
                    Set (half, Op (Shr, R tick, K 1));
                    Config (tx, coder ~idle:High (rate (R half) (Op (Sub, R tick, R half)))) ] };
              { name = "frame";
                body =
                  [ Pop (tx_frames, lo); Pop (tx_frames, hi); Set (crc, K 5); Set (used, K 56);
                    (* sync: 56 ticks *)
                    head; ones 16; ones 16; ones 12 ]
                  @ nibble (nib hi 8)
                  @ data 0 (nib hi 4) @ data 1 (nib hi 0) @ data 2 (nib lo 12) @ data 3 (nib lo 8) @ data 4 (nib lo 4) @ data 5 (nib lo 0)
                  @ [ If (Op (Eq, R legacy, K 0), [ Set (crc, Idx (tab, R crc)) ], []) ]
                  @ nibble (R crc)
                  @ [ If (Op (Eq, R pause_en, K 0), [ Goto "close" ], []);
                      If (Op (Ltu, R frame_ticks, Op (Add, R used, K 12)), [ End (Some 1) ], []);
                      Set (pad, Op (Sub, R frame_ticks, R used));
                      If (Op (Ltu, K 768, R pad), [ End (Some 1) ], []);
                      (* the pause: 5 low ticks, pad - 5 high *)
                      Put (tx, tx_word (K 0) 5, None); Set (pad, Op (Sub, R pad, K 5)) ] };
              { name = "pause"; body = [ If (Op (Ltu, R pad, K 17), [ Goto "pause_end" ], []); ones 16; Set (pad, Op (Sub, R pad, K 16)); Goto "pause" ] };
              { name = "pause_end"; body = [ ones_e (R pad) ] };
              (* no next frame yet: the last pulse's closing fall, then idle high *)
              { name = "close"; body = [ If (Ev (Data tx_frames), [ Goto "frame" ], []); Put (tx, tx_word ~last:true (K 0) 5, None); Goto "frame" ] } ] } ])

(* ---- dsl/fanout/wiegand.ml: a Wiegand 26-bit reader. The frame (26
   bits) in two registers; the old waits' ~elapsed checks are deadlines
   (a pulse shorter than 900 cycles, a gap shorter than 6000); the 25 ms
   quiet a held cascade on both lines high. Host: FIFO rx_cards (32 bits:
   two words, low first); pins d0 d1. *)
let wiegand_reader () =
  let d0 = pin "d0" and d1 = pin "d1" in
  proc "wiegand_reader" [ (d0, `In); (d1, `In) ] (fun () ->
      let rx = chan ~to_host:true "rx_cards" in
      let flo = var "flo" 16 and fhi = var "fhi" 10 and count = var "count" 5 and bit = var "bit" 1 and pe = var "p_even" 1 and po = var "p_odd" 1 in
      let both_low = levels2 d0 d1 (fun a b -> (not a) && not b) and any_low = levels2 d0 d1 (fun a b -> (not a) || not b) in
      let quiet = held_long ~b:(Spin d1) ~f:(fun a b -> a && b) (Spin d0) 1_500_000 in
      let d0hi = is_high d0 and d1hi = is_high d1 in
      (* status(3) count(5) frame[24:1] *)
      let report st =
        [ Push (rx, Op (Or, Op (Shl, Ext (R fhi, 0, 1), K 15), Op (Shr, R flo, K 1)));
          Push (rx, Op (Or, K (st lsl 13), Op (Or, Op (Shl, R count, K 8), Ext (R fhi, 1, 8)))) ]
      in
      let arm = [ Abort (`Cond both_low); On [ (Fired both_low, "Fault") ] ] in
      let ended ~ok ~late d =
        If (R bit, [ Wait ([ (Level d1hi, Some ok) ], Some (Within d, Some late)) ], [ Wait ([ (Level d0hi, Some ok) ], Some (Within d, Some late)) ])
      in
      let bad = report 4 @ [ Goto "Resync" ] in
      [ { tr_name = "read_cards";
          blocks =
            [ { name = "init"; body = arm };
              { name = "Resync"; body = [ Wait ([ (Level quiet, None) ], None) ] };
              { name = "Idle"; body = [ Set (flo, K 0); Set (fhi, K 0); Set (count, K 0); Set (pe, K 0); Set (po, K 0); Wait ([ (Level any_low, None) ], None) ] };
              (* 15..150 us low *)
              { name = "Pulse"; body = [ Set (bit, Op (Eq, Pin d1, K 0)); ended ~ok:"Short" ~late:"Pulse_long" 900 ] };
              { name = "Pulse_long"; body = [ ended ~ok:"Bit" ~late:"Bad" (9000 - 900) ] };
              { name = "Short"; body = bad };
              { name = "Bad"; body = bad };
              { name = "Bit";
                body =
                  [ Set (fhi, Op (And, Op (Or, Op (Shl, R fhi, K 1), Ext (R flo, 15, 1)), K 0x3FF));
                    Set (flo, Op (Or, Op (Shl, R flo, K 1), R bit));
                    If (Op (Ltu, R count, K 13), [ Set (pe, Op (Xor, R pe, R bit)) ], [ Set (po, Op (Xor, R po, R bit)) ]);
                    Set (count, Op (Add, R count, K 1)) ] };
              (* at least 100 us high; 25 ms ends the frame *)
              { name = "Gap"; body = [ Wait ([ (Level any_low, Some "Bad") ], Some (Within 6000, None)); Wait ([ (Level any_low, None) ], Some (Within (1_500_000 - 6000), Some "Done")) ] };
              { name = "Gap_end"; body = [ If (Op (Eq, R count, K 26), report 3 @ [ Goto "Resync" ], []); Goto "Pulse" ] };
              { name = "Done";
                body =
                  [ If (Op (Ne, R count, K 26), report 2 @ [ Goto "Idle" ], []);
                    If (Op (Or, R pe, Op (Eq, R po, K 0)), report 1 @ [ Goto "Idle" ], []);
                    Goto "Done_good" ] };
              { name = "Done_good"; body = report 0 @ [ Goto "Idle" ] };
              { name = "Fault"; body = report 5 @ arm @ [ Goto "Resync" ] } ] } ])

(* an entry's previous values are 0 at reset (Cond_spec.reset), so a pin
   high from reset shows a rise in cycle 1: a rise is armed after it *)
let after_reset = delay 2

(* ---- t_paths "frame_buffer": a frame from a host FIFO, cut by a pin
   and sent again. The frame is kept in a table (docs/arch.md 3.4: no
   FIFO cursor): popped once, then sent from the table, as often as it
   is cut. Host: param words, FIFOs fb_out (sender) / fb_in (receiver);
   pins tx abort / rx. A start bit 0, then the words, MSB first, 20
   cycles a bit. *)
let fb_line ?(hunt = false) ?resync idle = coder ~idle ~msb:true ~hunt ?resync (rate (K 10) (K 10))

let fb_sender () =
  let tx = pin "tx" and abort = pin "abort" in
  proc "fb_sender" [ (tx, `Out); (abort, `In) ] (fun () ->
      let words = param "words" 8 and i = var "i" 8 and x = var "x" 8 in
      let fb_out = chan ~depth:64 ~to_host:false "fb_out" in
      let buf = table "buf" (Array.make 64 0) in
      let cut = rises abort in
      let word ~last v = Word { v; n = K 8; drive = true; read = last; check = `No; rep = false; last; raw = false } in
      [ { tr_name = "fb_send";
          blocks =
            [ { name = "init"; body = [ Config (tx, fb_line High); Set (i, K 0) ] };
              { name = "load"; body = [ If (Op (Eq, R i, R words), [ Goto "Frame" ], []); Pop (fb_out, x); Store (buf, R i, R x); Set (i, Op (Add, R i, K 1)); Goto "load" ] };
              { name = "Frame";
                body = [ Set (i, K 0); Put (tx, tx_word (K 0) 1, None); after_reset; Abort (`Cond cut); On [ (Fired cut, "Cut") ] ] };
              { name = "next";
                body =
                  [ Set (i, Op (Add, R i, K 1));
                    If (Op (Eq, R i, R words), [ Put (tx, word ~last:true (Idx (buf, Op (Sub, R i, K 1))), None); Get (tx, x, 8); On []; End None ], []);
                    Put (tx, word ~last:false (Idx (buf, Op (Sub, R i, K 1))), None);
                    Goto "next" ] };
              { name = "Cut"; body = [ Abort (`Port tx); delay 100; Goto "Frame" ] } ] } ])

let fb_receiver () =
  let rx = pin "rx" in
  proc "fb_receiver" [ (rx, `In) ] (fun () ->
      let words = param "words" 8 and i = var "i" 8 and x = var "x" 8 and h = var "h" 1 in
      let fb_in = chan ~depth:64 ~to_host:true "fb_in" in
      [ { tr_name = "fb_receive";
          blocks =
            [ { name = "init"; body = [ Config (rx, fb_line ~hunt:true ~resync:Fall Released) ] };
              (* the start bit: a hunting word for a 0 that starts at rx's
                 fall (resync: the old wait for the fall; an RX word from
                 idle waits for its edge, which re-times the reads); it
                 then reads its 1 bit, the first word's first; the words
                 queued behind it keep its grid. The last word's tail is
                 cut first (a hunt starts from idle) *)
              { name = "frame";
                body =
                  [ Abort (`Port rx); Put (rx, Word { v = K 0; n = K 1; drive = false; read = true; check = `No; rep = false; last = false; raw = false }, None);
                    Put (rx, rx_word ~last:true 7, None); If (Op (Ltu, K 1, R words), [ Put (rx, rx_word ~last:true 8, None) ], []);
                    Get (rx, h, 1); Get (rx, x, 7); Push (fb_in, Op (Or, Op (Shl, R h, K 7), R x)); Set (i, K 1) ] };
              { name = "word";
                body =
                  [ If (Op (Eq, R i, R words), [ Goto "frame" ], []);
                    Set (i, Op (Add, R i, K 1));
                    If (Op (Ltu, R i, R words), [ Put (rx, rx_word ~last:true 8, None) ], []);
                    Get (rx, x, 8); Push (fb_in, R x); Goto "word" ] } ] } ])

(* the registry's entries (registry.ml): old name, core version, min periods *)
let all = [ ("timer", timer, []); ("long_timer", long_timer, []); ("ctl20", ctl20, []); ("sent_transmitter", sent_transmitter, []); ("wiegand_reader", wiegand_reader, []); ("fb_sender", fb_sender, []); ("fb_receiver", fb_receiver, []) ]
