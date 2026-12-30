(* Held-out set 4: the AS-i slave (docs/studies/heldout-4-src/asi.ml, the
   direct form; its spec notes) in the core. Host names: param addr,
   FIFOs inputs outputs, pins rx_n rx_p tx_n tx_p; transaction slave.

   The two pulse signs are two pins each way, so two ports each way: a
   core coder's lanes are 4 pins of NRZ only, and Linecoder.apm's pin
   pair (the aux output, bchip's ck route) has no core name (set4.md).
   RX: after 9 us with no pulse (a condition entry on both pins), the
   start pulse's rise (rx_n) is stamped and both ports read 27 half-bit
   cells At the stamp + 40 (each port two words, 16 + 11 cells, MSB
   first: cell 0 the start pulse), read 20 cycles into each 180-cycle
   cell. The check is word-wide (the old form compared a 54-bit word with
   its re-encoding): every bit middle (an even cell) has a pulse; the
   pulses alternate in sign from a negative one, i.e. with S = N | P and
   Q its exclusive prefix XOR (in cell order), P = S & Q and N = S & ~Q;
   ST 0, EB 1 (the pulses' signs), even parity over SB..PB (Par of P's
   even cells). A request's bit i is P's cell 2i: the address compared
   spread (a 32-entry table of the address's cell pattern), the info by
   a 128-entry table from its 7 cells.
   TX: the response's 13 cells, a word on each port (tables by info),
   both At the request's stamp + 5700 (the slave pause 2 bit times
   less the pin latency: bench-placed in 5580..5760). *)
open Jscore
open Core
open Lib

let cell = 180

(* the response's (neg, pos) cells for info I3..I0: ST I3..I0 PB EB *)
let cells_of bits =
  let rec go = function [] -> [] | [ b ] -> [ (not b, b) ] | b :: (c :: _ as r) -> (not b, b) :: (b && c, (not b) && not c) :: go r in
  go bits

let response info =
  let i = List.init 4 (fun k -> (info lsr (3 - k)) land 1 = 1) in
  let pb = List.fold_left ( <> ) false i in
  cells_of ((false :: i) @ [ pb; true ])

let word sel cs = List.fold_left (fun a c -> (a lsl 1) lor Bool.to_int (sel c)) 0 cs

(* a value's bits spread to every other bit (MSB at the top) *)
let spread ~n v = List.fold_left (fun a k -> (a lsl 2) lor ((v lsr (n - 1 - k)) land 1)) 0 (List.init n Fun.id)
let gather ~n x = List.fold_left (fun a k -> (a lsl 1) lor ((x lsr (2 * (n - 1 - k))) land 1)) 0 (List.init n Fun.id)

let resp_at = 5700

let asi_slave () =
  let rx_n = pin "rx_n" and rx_p = pin "rx_p" and tx_n = pin "tx_n" and tx_p = pin "tx_p" in
  proc "asi_slave" [ (rx_n, `In); (rx_p, `In); (tx_n, `Out); (tx_p, `Out) ] (fun () ->
      let addr = param "addr" 5 in
      let inputs = chan ~to_host:false ~depth:4 "inputs" and outputs = chan ~to_host:true ~depth:4 "outputs" in
      let resp_n = table "resp_n" (Array.init 16 (fun i -> word fst (response i))) and resp_p = table "resp_p" (Array.init 16 (fun i -> word snd (response i))) in
      let aspread = table "aspread" (Array.init 32 (spread ~n:5)) and info7 = table "info7" (Array.init 128 (gather ~n:4)) in
      let n1 = var "n1" 16 and p1 = var "p1" 16 and n2 = var "n2" 16 and p2 = var "p2" 16 and s = var "s" 16 and q = var "q" 16 in
      let t = var "t" 16 and cur = var "cur" 4 and info = var "info" 4 and ok = var "ok" 1 in
      let quiet = stable_for (levels2 rx_n rx_p (fun a b -> (not a) && not b)) 540 and start = rises rx_n in
      let rd = coder ~msb:true (rate (K 20) (K (cell - 20))) and wr = coder ~idle:Low ~msb:true (rate (K (cell / 2)) (K (cell / 2))) in
      (* q := the exclusive prefix XOR of s (MSB first, n bits), carried in from [cin] *)
      let prefix n cin =
        [ Set (q, R s >>: 1); Set (q, Op (Xor, R q, R q >>: 1)); Set (q, Op (Xor, R q, R q >>: 2)); Set (q, Op (Xor, R q, R q >>: 4)); Set (q, Op (Xor, R q, R q >>: 8));
          If (cin, [ Set (q, Op (Xor, R q, K ((1 lsl n) - 1))) ], []) ]
      in
      (* the sign rule on one word *)
      let signs n p = [ Set (s, Op (Or, R n, R p)) ] in
      let check n p = [ If (Op (Or, R p <>: Op (And, R s, R q), R n <>: Op (Andn, R s, R q)), [ Goto "Idle" ], []) ] in
      [ { tr_name = "slave";
          blocks =
            [ { name = "go"; body = [ Config (rx_n, rd); Config (rx_p, rd); Config (tx_n, wr); Config (tx_p, wr) ] };
              { name = "Idle";
                body =
                  [ Abort (`Port rx_n); Abort (`Port rx_p); Wait ([ (Level quiet, None) ], None); Abort (`Cond start); Wait ([ (Fired start, None) ], None); Stamp t; Set (t, R t +: K 40);
                    Put (rx_n, rx_word 16, Some t); Put (rx_p, rx_word 16, Some t); Put (rx_n, rx_word 11, None); Put (rx_p, rx_word 11, None);
                    Get (rx_n, n1, 16); Get (rx_p, p1, 16) ]
                  (* cells 0..15: the middles, the signs *)
                  @ [ If (Op (And, Op (Or, R n1, R p1), K 0xAAAA) <>: K 0xAAAA, [ Goto "Idle" ], []) ]
                  @ signs n1 p1 @ prefix 16 (K 0) @ check n1 p1
                  @ [ Set (ok, Par (R s)); Get (rx_n, n2, 11); Get (rx_p, p2, 11);
                      (* cells 16..26 *)
                      If (Op (And, Op (Or, R n2, R p2), K 0x555) <>: K 0x555, [ Goto "Idle" ], []) ]
                  @ signs n2 p2 @ prefix 11 (R ok) @ check n2 p2
                  @ [ (* ST 0 is the first pulse's sign (checked); EB 1: cell 26 positive; SB..PB even *)
                      If (Ext (R p2, 0, 1), [], [ Goto "Idle" ]);
                      If (Op (Xor, Par (Op (And, R p1, K 0x2AAA)), Par (Op (And, R p2, K 0x554))), [ Goto "Idle" ], []);
                      If (Ev (Data inputs), [ Pop (inputs, cur) ], []);
                      (* A4..A0 at cells 4..12 (p1 bits 11..3), I4 at cell 14 (p1 bit 1) *)
                      If (Op (Or, Op (And, Ext (R p1, 3, 9), K 0x155) <>: Idx (aspread, R addr), Ext (R p1, 1, 1)), [ Goto "Idle" ], []);
                      (* I3..I0 at cells 16..22 (p2 bits 10..4) *)
                      Set (info, Idx (info7, Ext (R p2, 4, 7)));
                      If (Ext (R p1, 13, 1), [ Push (outputs, Op (Or, R info, K 0x10)) ], [ Push (outputs, R info); Set (info, R cur) ]);
                      Set (t, R t +: K (resp_at - 40 - Lib_async.at_margin)); Wait ([], Some (At_t t, None)); Set (t, R t +: K Lib_async.at_margin);
                      Put (tx_n, tx_word (Idx (resp_n, R info)) 13, Some t); Put (tx_p, tx_word (Idx (resp_p, R info)) 13, Some t); Goto "Idle" ] } ] } ])

let all = [ ("asi_slave", asi_slave, []) ]
