(* dsl/fanout/i2s.ml (I2S / TDM, 24-bit samples) in the core: the
   receiver (audio_rx), the transmitter (audio_tx), both clock slaves
   (SD's port clocked by SCK: Clock_in, read at the rise, changed 1
   cycle after the fall), and the clock master (audio_clocks: WS the data
   of a line on our SCK, Clock_out). Host names as the old processes:
   params slots tdm padded (half_period), FIFOs rx_samples (28 bits: 2
   words), tx_samples (24 bits: 2 words), tx_lost, pins sck ws sd_in /
   sd_out / sck_out ws_out, transactions receive_audio / send_audio /
   make_clocks; audio_clocks' fail code Bad_param 0 (W5d: half_period
   under 16, the shortest SCK phase the schedule check is given,
   Lib.require).

   A slot is two words: the sample's top 16 bits, then its low 8 (and
   the 8 zeros of a 32-bit slot: n = 8 + 8 padded, a run-time length),
   each queued one ahead. SCK stopped for 20 us (no edge: one held
   entry) preempts (On), as the old machine's ~on.

   Stretch (audio_clocks): Some 0. SCK sets the sample rate (Philips
   I2S, 1996: one WS period is one sample of each channel); a pause
   moves every later sample, and a codec slave locks its PLL / MCLK to
   it. *)
open Jscore
open Core
open Lib

let stopped_for = 1200 (* 20 us *)

(* no SCK edge for 20 us *)
let clock_stopped sck = entry (Spin sck) ~mode:(Held (stopped_for - 1)) (fun a a' _ _ -> a = a')
let slot_coder ?(idle = Released) sck = coder ~idle ~msb:true (Clock_in { clock = sck; sample = Rise; hold = 1 })
let word ~drive ?(last = false) v n = Word { v; n; drive; read = not drive; check = `No; rep = false; last; raw = false; alt = false }
let lo_bits padded = K 8 +: (R padded <<: 3)
(* the slot after [slot]: 0 after the last *)
let next_of slot wrap = (R slot +: K 1) &: (R wrap -: K 1)

let rx () =
  let sck = pin "sck" and ws = pin "ws" and sd = pin "sd_in" in
  proc "audio_rx" [ (sck, `In); (ws, `In); (sd, `In) ] (fun () ->
      let slots = param "slots" 4 and tdm = param "tdm" 1 and padded = param "padded" 1 in
      let out = chan ~depth:128 ~to_host:true "rx_samples" in
      let last = var "last" 4 and slot = var "slot" 4 and next = var "next" 4 and wrap = var "wrap" 1 and hi = var "hi" 16 and lo = var "lo" 16 in
      let stop = clock_stopped sck and ws_rise = rises ws and ws_fall = falls ws in
      let arm = [ Abort (`Cond stop); On [ (Fired stop, "Lost") ] ] in
      [ { tr_name = "receive_audio";
          blocks =
            [ { name = "init"; body = [ Config (sd, slot_coder sck); Set (last, R slots -: K 1) ] @ arm };
              (* the frame's start edge, then the bit after it (the slot before's last) *)
              { name = "Sync";
                body =
                  [ If (R tdm, wait_edge ws_rise, wait_edge ws_fall); Set (next, K 0); Put (sd, word ~drive:false (K 0) (K 1), None); Put (sd, word ~drive:false (K 0) (K 16), None);
                    Get (sd, lo, 1) ] };
              { name = "Slot";
                body =
                  [ Put (sd, word ~drive:false (K 0) (lo_bits padded), None); Get (sd, hi, 16); Set (slot, R next); Set (wrap, R slot ==: R last); Set (next, next_of slot wrap);
                    Put (sd, word ~drive:false (K 0) (K 16), None); Get (sd, lo, 16);
                    If (R padded, [ Set (lo, R lo >>: 8) ], []);
                      (* slot (4) : sample (24), low word first *)
                      Push (out, Op (Or, Ext (R hi, 0, 8) <<: 8, R lo)); Push (out, Op (Or, R slot <<: 8, R hi >>: 8));
                      (* WS shows the next slot: out of place when (WS xor wrap) = tdm *)
                      If (Op (Eq, Op (Xor, Pin ws, R wrap), R tdm), [ Goto "Lost" ], []); Goto "Slot" ] };
              { name = "Lost"; body = [ Abort (`Port sd) ] @ arm @ [ Push (out, K 0); Push (out, K 0xF00); Goto "Sync" ] } ] } ])

let tx () =
  let sck = pin "sck" and ws = pin "ws" and sd = pin "sd_out" in
  proc "audio_tx" [ (sck, `In); (ws, `In); (sd, `Out) ] (fun () ->
      let slots = param "slots" 4 and tdm = param "tdm" 1 and padded = param "padded" 1 in
      let inp = chan ~depth:64 ~to_host:false "tx_samples" and lost = chan ~depth:16 ~to_host:true "tx_lost" in
      let last = var "last" 4 and slot = var "slot" 4 and wrap = var "wrap" 1 and s0 = var "s0" 16 and s1 = var "s1" 16 in
      let stop = clock_stopped sck and ws_rise = rises ws and ws_fall = falls ws in
      let arm = [ Abort (`Cond stop); On [ (Fired stop, "Lost") ] ] in
      (* the next sample, or silence when the host has none (the old stream's underrun) *)
      let sample = [ If (Ev (Data inp), [ Pop (inp, s0); Pop (inp, s1) ], [ Set (s0, K 0); Set (s1, K 0) ]) ] in
      let put_hi = Put (sd, word ~drive:true (Op (Or, R s1 <<: 8, R s0 >>: 8)) (K 16), None) in
      let put_lo = Put (sd, word ~drive:true (Op (Shl, Ext (R s0, 0, 8), R padded <<: 3)) (lo_bits padded), None) in
      [ { tr_name = "send_audio";
          blocks =
            [ { name = "init"; body = [ Config (sd, slot_coder ~idle:Low sck); Set (last, R slots -: K 1) ] @ arm };
              (* the frame's start edge, then the port aborted first (a word
                 left running by a lost frame stops there: Window.abort, the
                 Abort right after its WAIT) *)
              { name = "Sync";
                body = [ If (R tdm, wait_edge ws_rise @ [ Abort (`Port sd) ], wait_edge ws_fall @ [ Abort (`Port sd) ]); Set (slot, K 0); Put (sd, word ~drive:true (K 0) (K 1), None) ] @ sample @ [ put_hi ] };
              (* the slot's low word; the next slot's sample and top word
                 queued as it starts; WS checked as that starts (it changed
                 a bit before) *)
              { name = "Slot";
                body =
                  [ put_lo ] @ sample
                  @ [ put_hi; Wait ([ (Taken sd, None) ], None); Set (wrap, R slot ==: R last);
                      (* out of place: I2S (WS xor wrap) = 0, TDM = 1; the word
                         running goes on to the next frame edge (Sync aborts it
                         there: an Abort here, after the test, would land past
                         Window.abort) *)
                      If (Op (Eq, Op (Xor, Pin ws, R wrap), R tdm), [ Push (lost, R slot); Goto "Sync" ], []);
                      Set (slot, next_of slot wrap); Goto "Slot" ] };
              { name = "Lost"; body = [ Abort (`Port sd) ] @ arm @ [ Push (lost, K 15); Goto "Sync" ] } ] } ])

let clocks () =
  let sck = pin "sck_out" and ws = pin "ws_out" in
  proc "audio_clocks" [ (sck, `Out); (ws, `Out) ] (fun () ->
      let slots = param "slots" 4 and tdm = param "tdm" 1 and padded = param "padded" 1 and half = param "half_period" 8 in
      let k = var "k" 4 and last = var "last" 4 and m = var "m" 16 and f = var "f" 1 in
      let line = Lib_clocked.line ~data_idle:Low ~stretch:(Some 0) ~sample:Rise ~t_low:(R half) ~t_high:(R half) sck in
      [ { tr_name = "make_clocks";
          blocks =
            [ { name = "init";
                body = require half ~lo:16 0 @ [ Config (ws, line); Set (k, K 0); Set (last, R slots -: K 1); If (R tdm, [], [ Put (ws, Seg { level = `High; len = K 1 }, None) ]) ] };
              (* WS over slot k from its first bit: I2S low in slot 0, high
                 in slot 1; TDM high in slot 0's first bit only *)
              { name = "Slot";
                body =
                  [ Set (m, K 0 -: (bit (R k) 0 &: (R tdm ^: K 1))); If (R tdm, [ Set (f, R k ==: K 0) ], [ Set (f, bit (R k) 0) ]);
                    Put (ws, word ~drive:true (Op (Or, R f <<: 15, R m >>: 1)) (K 16), None); Put (ws, word ~drive:true (R m) (lo_bits padded), None);
                    Set (k, Op (And, R k +: K 1, Op (Eq, R k, R last) -: K 1)); Goto "Slot" ] } ] } ])
