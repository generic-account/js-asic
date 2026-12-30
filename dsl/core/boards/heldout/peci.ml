(* Held-out set 4: the PECI originator (docs/studies/heldout-4-src/peci.ml,
   its spec notes) in the core. Host names: params addr wl rl q aw,
   FIFOs wr rd, results tbit_m fcs_w, pin peci (open drain through the
   inverting shifter: chip low = PECI high); transaction message; errors
   Bad_write_fcs Bad_read_fcs Stuck_high (0, 1, 2).

   PECI's bit is a code of the port's coder (Linecoder.peci, inverted
   for the shifter: 4 cells of a quarter bit, high 1 of them for a 0 and
   3 for a 1; the old form expanded each bit to 4 NRZ bits by a 16-entry
   table and built the expanded words before the message). The quarter
   is a run-time Rate (the host's q, then the negotiated one; q <= 800,
   Lib.require: the MTN's start, 40 q after the ATN's, is an At_t, at
   most 2^15 ahead: tBIT <= 53 us here, the spec's slowest is 500 us). A client bit is the same word driving 0s and reading:
   the first quarter ours, read in the second cell at 3/4 of it (0.44
   tBIT: between a 0's 0.4 and a 1's 0.6). The MTN: the address
   word's last cell (a word not [last] owns the next bit's first, PECI
   high, cell), then the line watched until it falls (the client may
   stretch it): qm := the high time, and the message from T + 4 qm on
   the new quarter. A read word's bits come complemented (the chip
   level, bench-found: a PECI 1 reads 0). The FCS by the core's Crc (CRC-8 0x07, MSB first: the state
   top-aligned in 16 bits,
   bytes as they go: the old form's 8-step loop and arrays are gone). *)
open Jscore
open Core
open Lib

let bad_write_fcs = 0 and bad_read_fcs = 1 and stuck_high = 2

(* the wait's latency: a level seen this many cycles after the pin's change *)
let seen = 3

let peci_originator () =
  let pn = pin "peci" in
  proc "peci_originator" [ (pn, `Od) ] (fun () ->
      let addr = param "addr" 8 and wl = param "wl" 8 and rl = param "rl" 8 and q = param "q" 16 and aw = param "aw" 1 in
      let wr = chan ~to_host:false ~depth:16 "wr" and rd = chan ~to_host:true ~depth:16 "rd" in
      let tbit_m = result "tbit_m" 16 and fcs_w = result "fcs_w" 8 in
      let qm = var "qm" 16 and qa = var "qa" 16 and qb = var "qb" 16 and t = var "t" 16 and b = var "b" 8 and i = var "i" 8 and crc = var "crc" 16 and b16 = var "b16" 16 in
      let fcs = { width = 8; poly = 0x07; lsb = false } in
      let code = Linecoder.inverted Linecoder.peci in
      (* the cell q: read at 3/4 of it *)
      let line x = [ Set (qb, R x >>: 2); Set (qa, R x -: R qb) ] @ Lib.require ~lo:6 ~hi:3072 qa 0 @ Lib.require ~lo:2 ~hi:1023 qb 0 @ [ Config (pn, coder ~od:true ~idle:Released ~msb:true ~code (rate (R qa) (R qb))) ] in
      let byte v = Put (pn, tx_word v 8, None) in
      (* the message's last word is [last]: no PECI-high cell after it *)
      let client ?(last = false) () = Put (pn, Word { v = K 0; n = K 8; drive = true; read = true; check = `No; rep = false; last; raw = false }, None) in
      let released = is_high pn in
      [ { tr_name = "message";
          blocks =
            [ { name = "go";
                body =
                  Lib.require ~lo:8 ~hi:800 q 0
                  @ line q
                  @ [ Set (crc, K 0); Crc (crc, None, fcs, R addr, 8); Crc (crc, None, fcs, R wl, 8); Crc (crc, None, fcs, R rl, 8);
                      (* ATN (two 0s), the address At T. A word owns its cells up to
                         the next cell that needs a bit (tport section 7), so a word
                         that is not [last] ends with the next bit's first cell, PECI
                         high: the address word's is the MTN's, at T + 40 q. Then the
                         line is released; the client may stretch the high. *)
                      Stamp t; Set (t, R t +: K 16); Put (pn, tx_word (R addr) 10, Some t);
                      Set (qm, R q <<: 5); Set (t, R t +: R qm); Set (qm, R q <<: 3); Set (t, R t +: R qm);
                      Wait ([], Some (At_t t, None)); Wait ([ (Level (is_low pn), None) ], Some (Within 64, Some "stuck")); Stamp b16;
                      Wait ([ (Level released, None) ], Some (Within 60_000, Some "stuck")); Stamp qm;
                      Set (qm, R qm -: R b16); If (Op (Ltu, R qm, R q), [ Set (qm, R q) ], []); Set (tbit_m, R qm <<: 2) ]
                  @ line qm
                  @ Lib_async.after t (R tbit_m)
                  @ [ Put (pn, tx_word (R wl) 8, Some t); byte (R rl); Set (i, K 0) ] };
              { name = "write";
                body =
                  [ If (R i ==: R wl, [ Goto "wfcs" ], []);
                    If (Op (And, R aw, R i +: K 1 ==: R wl), [ Set (b, Op (Xor, R crc >>: 8, K 0x80)) ], [ Pop (wr, b) ]);
                    Crc (crc, None, fcs, R b, 8); byte (R b); Set (i, R i +: K 1); Goto "write" ] };
              { name = "wfcs";
                body =
                  [ If (R rl ==: K 0, [ client ~last:true () ], [ client () ]); Get (pn, b, 8); Set (b, Op (Xor, R b, K 0xFF)); Set (fcs_w, R b); If (R b <>: R crc >>: 8, [ Abort (`Port pn); End (Some bad_write_fcs) ], []);
                    Set (i, K 0); Set (crc, K 0); If (R rl ==: K 0, [ Goto "done" ], []); client () ] };
              (* each read byte's word queued before the last one's Get *)
              { name = "read";
                body = [ If (R i +: K 1 ==: R rl, [ client ~last:true () ], [ client () ]); Get (pn, b, 8); Set (b, Op (Xor, R b, K 0xFF)); Push (rd, R b); Crc (crc, None, fcs, R b, 8); Set (i, R i +: K 1); If (R i <>: R rl, [ Goto "read" ], []); Get (pn, b, 8); Set (b, Op (Xor, R b, K 0xFF));
                         If (R b <>: R crc >>: 8, [ Abort (`Port pn); End (Some bad_read_fcs) ], []) ] };
              (* >= 2 tBIT idle before the next message *)
              { name = "done"; body = Lib_misc.sent pn `Released @ [ Stamp t; Set (t, R t +: (R tbit_m <<: 1)); Wait ([], Some (At_t t, None)); End None ] };
              { name = "stuck"; body = [ Abort (`Port pn); End (Some stuck_high) ] } ] } ])

let all = [ ("peci_originator", peci_originator, []) ]
