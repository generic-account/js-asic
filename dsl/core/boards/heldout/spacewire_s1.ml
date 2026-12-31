(* Held-out set 1: a SpaceWire link end (ECSS-E-ST-50-12C) at the
   start-up rate (docs/studies/heldout-1-src/spacewire.ml, its spec notes)
   in the core. BIT (env, as the old source: cycles a bit, default 6).
   Host names: spw_tx: FIFO tx_chars (9 bits: bit 8 control, code in 1..0;
   else a data byte), param link_enabled, result state_now (0 ErrorReset
   .. 5 Run), pins dout sout (D, S), got_null_in got_fct_in rx_err_in (in),
   rx_enable (out); spw_rx: FIFO rx_tokens (10 bits, the old's), pins din
   sin, got_null got_fct rx_err (out), enabled (in). The two processes
   share the link state through the old's four uio status pins.

   TX: data-strobe as two NRZ ports in lockstep (the arinc429 idiom: the
   core cannot name a code's aux pin): D on dout, S = D xor the bit's
   phase on sout, a character one word on each (S's word is D's xor
   0x5555: every character has an even length, so bit j's phase is j mod
   2). The first character of a stream is put At one cycle on both, the
   rest queue behind the running one (2 items a port): a continuous
   stream, no gap and no hold workaround (the old's G-HOLD-LEVEL gone).
   The thread waits for room on both ports, then puts both words: the
   only blocking points are before a character, so a preemption never
   splits D from S. Characters: NULL one 8-bit word (ESC FCT: its FCT's
   parity is fixed), FCT / EOP / EEP / ESC 4 bits, data 10 bits; the
   parity bit from the previous character's (Par). The state machine as
   the old's: ErrorReset 6.4 us (ports aborted and reconfigured: D S low),
   ErrorWait 12.8 us (both exact from a stamp at ErrorReset), Ready (link_enabled, or a NULL received), Started
   (NULLs until gotNULL, On; the 12.8 us timer an entry held on a flag,
   an event of the room wait),
   Connecting (an FCT, then NULLs until gotFCT), Run (the host's tokens,
   else NULLs); rx_err_in at any time (On) -> ErrorReset.
   RX: a software bit loop, as the old's: one condition entry fires on an
   edge of D or S (D xor S toggles every bit: the receiver's clock), D's
   level from a second entry; 850 ns without an edge (a Within deadline
   from the last edge) is a disconnect. NULL hunt, parity, ESC rules,
   FCT / EOP / EEP / time-code as the old's.
   Gaps (as the old): no DS port (the RX clock is an edge on either of two
   pins; Clock_in takes one pin), so RX is a per-bit loop; FCT credit is
   the host's. R5: 6 ports, all used (D, S, rx_enable; the 3 status pins);
   din is read through an entry (a Pin read needs a port). Entries 8 of 8
   (1 held: the timer); a lockstep pair must use constant word lengths
   (a run-time n with another port's item open is refused by the
   schedule check), hence a Put pair per character kind.
   Status (BIT=13, R5): Core_interp bench PASS (also at BIT=6); TX
   checked at 4 slots (BIT=6, 10 Mbit/s: > 8, a 4-bit character is 24
   cycles); RX "checked at 1 slot" only vacuously: a loop on an entry's
   Fired has no rate promise (min_period is for Clock_in clocks), and on
   the RTL each bit is 12 (hunt) to 17 (data) ops, the registers in the
   data SRAM (LD / ST), ~50-70 cycles at the 2 slots it gets: it misses
   edges, the e2e FAILs (got_null late, the hunt on a later NULL). *)
open Jscore
open Core
open Lib

let bit = match Sys.getenv_opt "BIT" with Some s -> int_of_string s | None -> 6
let us_6_4 = 384 and us_12_8 = 768 and ns_850 = 51

let seg pn level = Put (pn, Seg { level; len = K 0 }, None)

let spw_tx () =
  let dout = pin "dout" and sout = pin "sout" and gnull = pin "got_null_in" and gfct = pin "got_fct_in" and err = pin "rx_err_in" and ren = pin "rx_enable" in
  proc "spw_tx" [ (dout, `Out); (sout, `Out); (gnull, `In); (gfct, `In); (err, `In); (ren, `Out) ] (fun () ->
      let tx = chan ~to_host:false "tx_chars" in
      let enabled = param "link_enabled" 1 and state = result "state_now" 3 in
      let tok = var "tok" 16 and w = var "w" 16 and par = var "par" 1 and t = var "t" 16 and tmr = flag "tmr" in
      let err_e = is_high err and null_e = is_high gnull and fct_e = is_high gfct in
      let line = coder ~idle:Low (rate (K (bit / 2)) (K (bit - (bit / 2)))) in
      let set s = Set (state, K s) in
      (* a character: w (a word sends its low n bits, n a constant) on
         both ports, then the parity it leaves *)
      let word v n = Word { v; n = K n; drive = true; read = false; check = `No; rep = false; last = false; raw = false; alt = false } in
      let put ?at n p = [ Put (dout, word (R w) n, at); Put (sout, word (Op (Xor, R w, K 0x5555)) n, at); Set (par, p) ] in
      let null ?at () = Set (w, Op (Or, K 0x2E, R par)) :: put ?at 8 (K 0) in
      let fct = Set (w, Op (Or, K 2, R par)) :: put 4 (K 0) in
      (* tok << 2: a control token's bit 8 lands past its 4 bits, a data
         byte's bits 2..9 *)
      let token =
        [ If (Ext (R tok, 8, 1),
            Set (w, Op (Or, Op (Or, R par, K 2), Op (Shl, R tok, K 2))) :: put 4 (Op (Xor, Par (R tok), K 1)),
            Set (w, Op (Or, Op (Xor, R par, K 1), Op (Shl, R tok, K 2))) :: put 10 (Par (R tok))) ]
      in
      (* the 12.8 us timer: an entry held on a flag, restarted (the flag drops a cycle) *)
      let expired = entry (Sflag tmr) ~mode:(Held (us_12_8 - 1)) (fun a _ _ _ -> a) in
      let room ?(timed = false) () =
        (* S's port is in lockstep with D's: room on D is room on S *)
        [ Wait ((Taken dout, None) :: (if timed then [ (Level expired, Some "Error_reset") ] else []), None) ] in
      let timer = Lib_misc.restart tmr in
      [ { tr_name = "link";
          blocks =
            [ { name = "init"; body = [ Config (dout, line); Config (sout, line); Config (ren, Lib_clocked.seg_pin ~idle:Low ()) ] };
              (* the start-up times exact from one stamp (the e2e compares the
                 first change's cycle): ErrorReset 6.4 us, ErrorWait 12.8 us,
                 the first NULL 128 cycles after *)
              { name = "Error_reset";
                body =
                  [ On []; Stamp t; set 0; Abort (`Port dout); Abort (`Port sout); Config (dout, line); Config (sout, line); seg ren `Low; Set (par, K 0); Set (tmr, K 0);
                    Set (t, Op (Add, R t, K us_6_4)); Wait ([], Some (At_t t, None)) ] };
              { name = "Error_wait";
                body = [ set 1; seg ren `High; Set (t, Op (Add, R t, K us_12_8)); Wait ([ (Level err_e, Some "Error_reset") ], Some (At_t t, Some "Ready")) ] };
              (* LinkEnabled: the param, or autostart on a NULL received *)
              { name = "Ready";
                body = [ set 2; If (R enabled, [ Goto "Started" ], []); Wait ([ (Level err_e, Some "Error_reset"); (Level null_e, None) ], None) ] };
              { name = "Ready_go"; body = [ Stamp t ] };
              { name = "Started";
                body = (set 3 :: Set (t, Op (Add, R t, K 128)) :: timer) @ null ~at:t () @ [ On [ (Level err_e, "Error_reset"); (Level null_e, "Connecting") ]; Goto "Nulls" ] };
              (* Started / Connecting: NULLs until the On, or the timer *)
              { name = "Nulls"; body = room ~timed:true () @ null () @ [ Goto "Nulls" ] };
              { name = "Connecting"; body = (set 4 :: timer) @ room ~timed:true () @ fct @ [ On [ (Level err_e, "Error_reset"); (Level fct_e, "Run") ]; Goto "Nulls" ] };
              { name = "Run"; body = [ set 5; Set (tmr, K 0); On [ (Level err_e, "Error_reset") ] ] };
              { name = "Run_loop"; body = room () @ [ If (Ev (Data tx), Pop (tx, tok) :: token, null ()) ] @ [ Goto "Run_loop" ] } ] } ])

let spw_rx () =
  let din = pin "din" and sin = pin "sin" and gnull = pin "got_null" and gfct = pin "got_fct" and err = pin "rx_err" and en = pin "enabled" in
  proc "spw_rx" [ (din, `In); (sin, `In); (gnull, `Out); (gfct, `Out); (err, `Out); (en, `In) ] (fun () ->
      let toks = chan ~to_host:true "rx_tokens" in
      let v = var "v" 1 and acc = var "acc" 1 and rpar = var "rpar" 1 and fl = var "flag" 1 and c0 = var "c0" 1 and c1 = var "c1" 1 in
      let esc = var "esc" 1 and sh = var "sh" 7 and byte = var "byte_" 8 and k = var "k" 4 in
      let edge = entry ~b:(Spin sin) (Spin din) (fun a a' b b' -> a <> a' || b <> b') in
      let d_hi = is_high din and en_hi = is_high en and en_lo = is_low en in
      (* one bit: the next edge of D or S, D's level then *)
      let get r = [ Wait ([ (Fired edge, None) ], Some (Within ns_850, Some "Fail")); Abort (`Cond edge); Set (r, Ev (Level d_hi)) ] in
      let status = Lib_clocked.seg_pin ~idle:Low () in
      [ { tr_name = "receive_link";
          blocks =
            [ { name = "init"; body = [ Config (gnull, status); Config (gfct, status); Config (err, status); Lib_misc.after_reset ] };
              { name = "Reset";
                body =
                  [ On []; seg gnull `Low; seg gfct `Low; seg err `Low; Set (esc, K 0); Set (sh, K 0);
                    Wait ([ (Level en_hi, None) ], None); On [ (Level en_lo, "Reset") ];
                    (* the first edge may take as long as the other side's start-up *)
                    Abort (`Cond edge); Wait ([ (Fired edge, None) ], None); Abort (`Cond edge) ] };
              (* the first NULL: ...1 1 1 | 0 1 0 0 (ESC's flag c0 c1, FCT's P flag c0 c1) *)
              { name = "Hunt";
                body =
                  get v
                  @ [ Set (sh, Op (And, Op (Or, Op (Shl, R sh, K 1), R v), K 0x7F));
                      If (Op (Eq, R sh, K 0b1110100), [ seg gnull `High; Set (rpar, K 0); Goto "Par" ], []); Goto "Hunt" ] };
              { name = "Par"; body = get v @ [ Set (acc, Op (Xor, R rpar, R v)) ] };
              { name = "Flag";
                body =
                  get fl
                  @ [ If (Op (Eq, R acc, R fl), [ Goto "Fail" (* parity *) ], []); If (R fl, [ Goto "Ctrl" ], []); Set (k, K 8); Set (byte, K 0) ] };
              { name = "Data";
                body =
                  get v
                  @ [ Set (byte, Op (Or, Op (Shr, R byte, K 1), Op (Shl, R v, K 7))); Set (k, Op (Sub, R k, K 1)); If (Op (Ne, R k, K 0), [ Goto "Data" ], []);
                      Set (rpar, Par (R byte));
                      If (R esc, [ Set (esc, K 0); Push (toks, Op (Or, K 0x300, R byte)) (* time-code *); Goto "Par" ], []);
                      Push (toks, R byte); Goto "Par" ] };
              { name = "Ctrl";
                body =
                  get c0 @ get c1
                  @ [ Set (rpar, Op (Xor, R c0, R c1));
                      If (Op (And, R c0, R c1), [ If (R esc, [ Goto "Fail" (* ESC ESC *) ], []); Set (esc, K 1); Goto "Par" ], []);
                      If (Op (Eq, Op (Or, R c0, R c1), K 0),
                        [ If (R esc, [ Set (esc, K 0); Goto "Par" (* NULL *) ], []); seg gfct `High; Push (toks, K 0x200); Goto "Par" ], []);
                      If (R esc, [ Goto "Fail" (* ESC EOP / ESC EEP *) ], []);
                      Push (toks, Op (Or, K 0x200, Op (Or, Op (Shl, R c1, K 1), R c0))); Goto "Par" ] };
              { name = "Fail"; body = [ seg err `High; Wait ([ (Level en_lo, Some "Reset") ], None) ] } ] } ])

let all = [ ("spw_tx", spw_tx, []); ("spw_rx", spw_rx, []) ]
