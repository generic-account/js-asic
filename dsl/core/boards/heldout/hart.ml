(* Held-out set 4: HART / Bell 202 FSK (docs/studies/heldout-4-src/hart.ml,
   its spec notes and its cell grid) in the core. Host names: FIFOs
   tx_bytes rx_bytes, params n_bytes preamble, pins fsk_out (hart_tx),
   fsk_in demod_out (hart_demod), demod_in (hart_rx); transactions
   send_message, demodulate, receive_bytes.

   TX: the old chip form's cells: an NRZ line of 757-cycle cells, 66
   cells a bit, from a table of the 12 (bit, state) patterns (5 words
   each) and their next states, built in OCaml from the old coding's walk
   (the old form's 66-bit mux). (The walk run by the thread, a cell at a
   time, is too many paths for the schedule check's state budget.)
   Demodulator: a crossing within 19 318 cycles of the last is a space, a
   half period that lasts that long a mark (its own port drives
   demod_out, low from load).
   RX: demod_in is the same chip pin as demod_out, and a chip pin is one
   port (Core.Wiring.port_pins), so the receiver reads it without a port:
   a UART in software, the start fall a condition entry, each bit the
   pin's level (Pin) at its middle, deadlines from the fall's stamp. *)
open Jscore
open Core
open Lib

let cell = 757
let ncell = 66

(* the old coding's walk (hart.ml [wave]): a half period is 198 units, a
   cell adds 6 (1200 Hz) or 11 (2200 Hz), the level flips past 198; a bit
   starts at its state's third; returns the 66 cells and the next state *)
let wave ~bit ~state =
  let rec go c ph lv acc =
    if c = ncell then (List.rev acc, ((ph / 66) * 2) + if lv then 1 else 0)
    else
      let ph = ph + if bit then 6 else 11 in
      if ph >= 198 then go (c + 1) (ph - 198) (not lv) (lv :: acc) else go (c + 1) ph lv (lv :: acc)
  in
  go 0 (66 * (state / 2)) (state land 1 = 1) []

(* per (bit, state) (sel = bit x 6 + state): the 66 cells as 5 words of
   16, 16, 16, 16, 2 cells, the first cell at bit 0 *)
let waves =
  Array.concat
    (List.init 12 (fun sel ->
         let cells, _ = wave ~bit:(sel >= 6) ~state:(sel mod 6) in
         let a = Array.of_list cells in
         Array.init 5 (fun k -> let v = ref 0 in for i = 0 to (if k = 4 then 1 else 15) do if a.((16 * k) + i) then v := !v lor (1 lsl i) done; !v)))

let nexts = Array.init 12 (fun sel -> snd (wave ~bit:(sel >= 6) ~state:(sel mod 6)))

let hart_tx () =
  let out = pin "fsk_out" in
  proc "hart_tx" [ (out, `Out) ] (fun () ->
      let tx_bytes = chan ~to_host:false ~depth:32 "tx_bytes" and n_bytes = param "n_bytes" 6 and preamble = param "preamble" 5 in
      let wave_t = table "wave" waves and next_t = table "next" nexts in
      let tb = var "tb" 8 and k = var "k" 6 and pre = var "pre" 5 and sh = var "sh" 11 and nb = var "nb" 4 in
      let st = var "st" 3 and sel = var "sel" 4 and base = var "base" 6 and ret = var "ret" 1 in
      let c = Lib_async.code "go" in
      let e = Lib_async.emit c and l = Lib_async.label c in
      e [ Config (out, coder ~idle:Low (rate (K 378) (K (cell - 378)))); Set (st, K 0); Set (pre, R preamble); Set (k, K 0) ];
      l "Pre";
      e [ Set (tb, K 0xFF); Set (pre, R pre -: K 1); Set (ret, K 0); Goto "char" ];
      l "Pre_ret";
      e [ If (R pre ==: K 0, [ Goto "Data" ], [ Goto "Pre" ]) ];
      l "Data";
      e [ If (R k ==: R n_bytes, [ Goto "fin" ], []); Pop (tx_bytes, tb); Set (k, R k +: K 1); Set (ret, K 1) ];
      (* a character: start, data LSB first, odd parity, stop *)
      l "char";
      e [ Set (sh, Op (Or, Op (Or, R tb <<: 1, Op (Xor, Par (R tb), K 1) <<: 9), K 0x400)); Set (nb, K 11) ];
      l "bit";
      e [ Set (sel, Op (Add, R st, Op (And, Op (Sub, K 0, Ext (R sh, 0, 1)), K 6)));
          Set (base, Op (Add, R sel <<: 2, R sel));
          Put (out, tx_word (Idx (wave_t, R base)) 16, None); Put (out, tx_word (Idx (wave_t, R base +: K 1)) 16, None);
          Put (out, tx_word (Idx (wave_t, R base +: K 2)) 16, None); Put (out, tx_word (Idx (wave_t, R base +: K 3)) 16, None);
          Put (out, tx_word (Idx (wave_t, R base +: K 4)) 2, None);
          Set (st, Idx (next_t, R sel)); Set (sh, R sh >>: 1); Set (nb, R nb -: K 1); If (R nb <>: K 0, [ Goto "bit" ], []);
          If (R ret, [ Goto "Data" ], [ Goto "Pre_ret" ]) ];
      l "fin";
      e (Lib_misc.sent out `Low @ [ End None ]);
      [ { tr_name = "send_message"; blocks = Lib_async.blocks c } ])

let threshold = 19_318

let hart_demod () =
  let fsk_in = pin "fsk_in" and dout = pin "demod_out" in
  proc "hart_demod" [ (fsk_in, `In); (dout, `Out) ] (fun () ->
      let crossing = entry (Spin fsk_in) (fun a a' _ _ -> a <> a') in
      [ { tr_name = "demodulate";
          blocks =
            [ { name = "go"; body = [ Config (dout, Lib_clocked.seg_pin ~idle:Low ()); Lib_misc.after_reset ] };
              { name = "Half"; body = [ Abort (`Cond crossing); Wait ([ (Fired crossing, None) ], Some (Within threshold, Some "Long")); Lib_clocked.set_level dout `Low; Goto "Half" ] };
              { name = "Long"; body = [ Lib_clocked.set_level dout `High; Wait ([ (Fired crossing, None) ], None); Goto "Half" ] } ] } ])

let bit_rx = 50_000

let hart_rx () =
  let din = pin "demod_in" in
  proc "hart_rx" [ (din, `In) ] (fun () ->
      let rx_bytes = chan ~to_host:true ~depth:32 "rx_bytes" in
      let t = var "t" 16 and w = var "w" 10 and n = var "n" 4 and pok = var "pok" 1 in
      let fall = falls din in
      let half = [ Set (t, R t +: K (bit_rx / 2)); Wait ([], Some (At_t t, None)) ] in
      [ { tr_name = "receive_bytes";
          blocks =
            [ { name = "go"; body = [ Lib_misc.after_reset ] };
              { name = "start"; body = [ Abort (`Cond fall); Wait ([ (Fired fall, None) ], None); Stamp t ] @ half @ [ If (Pin din, [ Goto "start" ], []); Set (n, K 10) ] };
              (* data LSB first, parity, stop: into w from the top *)
              { name = "bit"; body = half @ half @ [ Set (w, Op (Or, R w >>: 1, Pin din <<: 9)); Set (n, R n -: K 1); If (R n <>: K 0, [ Goto "bit" ], []) ] };
              { name = "char";
                body =
                  [ (* odd parity over data and parity bit, and the stop bit *)
                    Set (pok, Op (And, Par (Ext (R w, 0, 9)), Ext (R w, 9, 1)));
                    Push (rx_bytes, Op (Or, R pok <<: 8, Ext (R w, 0, 8)));
                    Goto "start" ] } ] } ])

let all = [ ("hart_tx", hart_tx, []); ("hart_demod", hart_demod, []); ("hart_rx", hart_rx, []) ]
