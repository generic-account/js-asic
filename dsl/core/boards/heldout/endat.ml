(* Held-out set 3: an EnDat 2.2 master (docs/studies/heldout-3-src/endat.ml,
   its spec notes) in the core. Host names: params half mode pos_bits
   endat22 max_cal address value, results position (48 bits: three
   words, low first) f1 f2 rx_address rx_value, pins clk data_out de
   data_in, transactions read_position command; fail codes No_start 0,
   Crc_error 1, Encoder_error 2, Busy 3, Not_ready 4, Bad_half 5 (half
   outside ENDAT_MIN_HALF..255: the schedule check's range).

   One port: DATA's (data_out), CLOCK on clk (Clock_out, idle high,
   read at the fall, no pause), reading data_in (read_from). The 2T and
   the mode command are one 8-bit word put At a stamp + lead (the mode's
   bits as the transaction's bit order wants them: position LSB first,
   so the command's MSB-first bits reversed in the thread; command: the
   port MSB first); DE (a segment pin) high At that point, low after the
   request's last word, read back, is taken (its last bit's read; the
   old's drive after its send). The
   answer: a software hunt (as dsl/core/boards/biss.ml: one bit a word,
   the next queued ahead) for 0 then S within max_cal bits; then F1,
   and the rest (F2 and the position) in words of at most 16 bits (a
   table, the loop's Put and Get paired in each branch), the CRC5 last.
   CRC5 (x^5 + x^3 + x + 1, preset 1s, sent inverted, x^4 first): over
   the LSB-first data the barrel's CRC reflected (its state's bit 0 is
   x^4's: the received CRC as read); the last, short word's bits one at
   a time. Then t_m: DATA low, then high. *)
open Jscore
open Core
open Lib

(* the shortest half period (ENDAT_MIN_HALF): 15, 2 MHz, the base clock;
   the schedule check fails below it (set3.md) *)
let min_half = match Sys.getenv_opt "ENDAT_MIN_HALF" with Some s -> int_of_string s | None -> 15
let crc5r = { width = 5; poly = 0x0B; lsb = true }
let crc5m = { width = 5; poly = 0x0B; lsb = false }
let lead = 40
let us n = n * 60

let endat_master () =
  let clk = pin "clk" and data_out = pin "data_out" and de = pin "de" and data_in = pin "data_in" in
  proc "endat_master" [ (clk, `Out); (data_out, `Out); (de, `Out); (data_in, `In) ] (fun () ->
      let half = param "half" 9 and mode = param "mode" 3 and pos_bits = param "pos_bits" 6 and endat22 = param "endat22" 1 and max_cal = param "max_cal" 9 in
      let address = param "address" 8 and value = param "value" 16 in
      let p0 = result "position" 16 and p1 = result (Host.name "position" 1) 16 and p2 = result (Host.name "position" 2) 16 in
      let f1 = result "f1" 1 and f2 = result "f2" 1 and rx_address = result "rx_address" 8 and rx_value = result "rx_value" 16 in
      let x = var "x" 16 and prev = var "prev" 1 and k = var "k" 9 and t = var "t" 16 and c = var "c" 16 and m = var "m" 8 in
      let rem = var "rem" 6 and nb = var "nb" 5 and i = var "i" 2 and sh = var "sh" 16 in
      let pw = table "pw" (Array.make 4 0) in
      let line ~msb = coder ~idle:High ~msb ~read_from:data_in (Lib_clocked.clock_out ~stretch:(Some 0) ~sample:Fall ~t_low:(R half) ~t_high:(R half) clk) in
      let rx ?(last = false) n = Word { v = K 0; n; drive = false; read = true; check = `No; rep = false; last; raw = false; alt = false } in
      let data_high = is_high data_in in
      let ready = [ Wait ([ (Level data_high, None) ], Some (Within (us 50), Some "Busy")) ] in
      (* the request: the 8-bit word in m At t, DE high At t, [more];
         the last word read back (its last bit's read: DE low then, as
         the old's drive after its send); the hunt's first bit queued
         before *)
      let request ~more =
        let last = List.length more = 0 in
        [ Stamp t; Set (t, Op (Add, R t, K lead)); Put (data_out, (if last then Lib_clocked.xfer_word (R m) 8 else tx_word (R m) 8), Some t); Put (de, Seg { level = `High; len = K 0 }, Some t) ]
        @ more
        @ [ Put (data_out, rx (K 1), None); Get (data_out, x, if last then 8 else 16); Put (de, Seg { level = `Low; len = K 0 }, None); Set (k, R max_cal); Set (prev, K 1) ]
      in
      (* 0 then S within max_cal bits; the next bit queued ahead *)
      let hunt ~pre =
        [ { name = pre ^ "hunt";
            body =
              [ Put (data_out, rx (K 1), None); Get (data_out, x, 1); If (Op (Andn, R x, R prev), [ Goto (pre ^ "found") ], []); Set (prev, R x); Set (k, Op (Sub, R k, K 1));
                If (Op (Ne, R k, K 0), [ Goto (pre ^ "hunt") ], []); (* none: the queued bit cut (its high phase, or at the fastest its low) *)
                Stamp t; Set (t, Op (Add, Op (Add, R t, R half), K 8)); Wait ([], Some (At_t t, None)); Abort (`Port data_out); End (Some 0) ] } ]
      in
      (* t_m: DATA low (or already), then high *)
      let recover = [ Wait ([ (Level (is_low data_in), None) ], Some (Within 200, None)); Wait ([ (Level data_high, None) ], Some (Within (us 50), Some "Not_ready")) ] in
      let fails = [ { name = "Busy"; body = [ End (Some 3) ] }; { name = "Not_ready"; body = [ End (Some 4) ] } ] in
      let check_half = require ~lo:min_half ~hi:255 half 5 in
      let next_nb = [ Set (nb, R rem); If (Op (Ltu, K 16, R rem), [ Set (nb, K 16) ], []) ] in
      let read_position =
        { tr_name = "read_position";
          blocks =
            [ { name = "p:init";
                body =
                  check_half @ [ Config (data_out, line ~msb:false); Config (de, Lib_clocked.seg_pin ~idle:Low ()) ]
                  @ ready
                  (* 2T 0 0, then M2 M1 M0 ~M2 ~M1 ~M0 first on the wire *)
                  @ [ Set (m, Op (Or, Op (Or, Op (Shl, Ext (R mode, 2, 1), K 2), Op (Shl, Ext (R mode, 1, 1), K 3)), Op (Shl, Ext (R mode, 0, 1), K 4)));
                      Set (m, Op (Or, R m, Op (Shl, Op (Xor, Op (Shr, R m, K 2), K 7), K 5))) ]
                  @ request ~more:[] };
            ]
            @ hunt ~pre:"p:"
            @ [ { name = "p:found";
                  body =
                    [ Set (rem, Op (Add, R pos_bits, R endat22)); Set (i, K 0); Store (pw, K 0, K 0); Store (pw, K 1, K 0); Store (pw, K 2, K 0); Store (pw, K 3, K 0) ]
                    @ next_nb @ [ Put (data_out, rx (R nb), None); Get (data_out, f1, 1); Set (rem, Op (Sub, R rem, R nb)) ] };
                { name = "p:words";
                  body =
                    [ Set (sh, R nb); If (Op (Eq, R rem, K 0), [ Put (data_out, rx ~last:true (K 5), None); Get (data_out, x, 16); Store (pw, R i, R x); Goto "p:crc" ], []) ]
                    @ next_nb
                    @ [ Put (data_out, rx (R nb), None); Get (data_out, x, 16); Store (pw, R i, R x); Set (i, Op (Add, R i, K 1)); Set (rem, Op (Sub, R rem, R nb)); Goto "p:words" ] };
                { name = "p:crc";
                  body =
                    (* sh: the last word's bits; i: its index *)
                    (* the full words (i of them), then the last one's sh bits
                       in chunks of 16, 8, 4, 2, 1 from its bit 0 (no loop) *)
                    [ Get (data_out, m, 5); Set (c, K 0x1F); Crc (c, None, crc5r, R f1, 1) ]
                    @ List.map (fun j -> If (Op (Ltu, K j, R i), [ Crc (c, None, crc5r, Idx (pw, K j), 16) ], [])) [ 0; 1; 2 ]
                    (* an LSB-first word's result is at the top of its 16 bits (the newest bit at 15): the short last one shifted down *)
                    @ [ Set (x, Op (Shr, Idx (pw, R i), Op (Sub, K 16, R sh))); Store (pw, R i, R x) ]
                    @ List.map (fun b -> If (Ext (R sh, (match b with 16 -> 4 | 8 -> 3 | 4 -> 2 | 2 -> 1 | _ -> 0), 1), [ Crc (c, None, crc5r, R x, b); Set (x, Op (Shr, R x, K (b land 15))) ], [])) [ 16; 8; 4; 2; 1 ] };
                { name = "p:check";
                  body =
                    recover
                    @ [ If (Op (Ne, Op (Xor, Ext (R c, 0, 5), K 0x1F), R m), [ End (Some 1) ], []);
                        If (R endat22,
                            [ Set (f2, Ext (Idx (pw, K 0), 0, 1)); Set (p0, Op (Or, Op (Shr, Idx (pw, K 0), K 1), Op (Shl, Idx (pw, K 1), K 15)));
                              Set (p1, Op (Or, Op (Shr, Idx (pw, K 1), K 1), Op (Shl, Idx (pw, K 2), K 15))); Set (p2, Op (Or, Op (Shr, Idx (pw, K 2), K 1), Op (Shl, Idx (pw, K 3), K 15))) ],
                            [ Set (f2, K 1); Set (p0, Idx (pw, K 0)); Set (p1, Idx (pw, K 1)); Set (p2, Idx (pw, K 2)) ]);
                        If (Op (Or, R f1, Op (Eq, R f2, K 0)), [ End (Some 2) ], []); End None ] } ]
            @ fails }
      in
      (* mode 100011 etc.: MSB first; the address and 16 bits out, S, the
         address and 16 bits back, the CRC5 (MSB-first form: the state
         top-aligned) *)
      let command =
        { tr_name = "command";
          blocks =
            [ { name = "c:init";
                body =
                  check_half @ [ Config (data_out, line ~msb:true); Config (de, Lib_clocked.seg_pin ~idle:Low ()) ]
                  @ ready
                  @ [ Set (m, Op (Or, Op (Shl, R mode, K 3), Op (Xor, R mode, K 7))) ]
                  @ request ~more:[ Put (data_out, tx_word (R address) 8, None); Put (data_out, Lib_clocked.xfer_word (R value) 16, None) ] } ]
            @ hunt ~pre:"c:"
            @ [ { name = "c:found";
                  body =
                    (* the address's first bit queued by the hunt *)
                    [ Put (data_out, rx (K 7), None); Get (data_out, x, 1); Put (data_out, rx (K 16), None); Get (data_out, rx_address, 7); Set (rx_address, Op (Or, R rx_address, Op (Shl, R x, K 7)));
                      Put (data_out, rx ~last:true (K 5), None); Get (data_out, rx_value, 16); Get (data_out, m, 5);
                      Set (c, K 0xF800); Crc (c, None, crc5m, R rx_address, 8); Crc (c, None, crc5m, Op (Shr, R rx_value, K 8), 8); Crc (c, None, crc5m, R rx_value, 8) ]
                    @ recover
                    @ [ If (Op (Ne, Op (Xor, Op (Shr, R c, K 11), K 0x1F), R m), [ End (Some 1) ], []); End None ] } ]
            @ fails }
      in
      [ read_position; command ])

let all = [ ("endat_master", endat_master, []) ]
