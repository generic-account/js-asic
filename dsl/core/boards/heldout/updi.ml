(* Held-out set 1: AVR UPDI programmer and its model target
   (docs/studies/heldout-1-src/updi_prog.ml, updi_tgt.ml, their notes;
   updi_core.ml: each on its own pin, uio 0 / uio 1, tied on the board: a
   chip pin has one driver, Core.Wiring) in the core. Host names:
   programmer params divisor timeout (24 bits: timeout, timeout#1)
   reset_link cs value address count key (64 bits: key .. key#3), result
   got, FIFO rx_bytes, pin updi, transactions enable load_cs store_cs
   load_byte store_byte read_block read_sib send_key; fail codes as the
   old enum (No_enable 0, No_response 1, Framing 2, Parity 3, Nack 4) and
   Bad_param 5 (divisor outside 64..8190: Lib.require, the Rate's bounds
   for the schedule check). Target params divisor_t guard, FIFO writes
   (24 bits: 2 words, low first), pin updi_t, transaction serve; Bad_param
   0 (divisor_t outside 128..8180, guard outside 64..30000).

   How the old behaviour maps (no new statement or field):
   - the programmer: one open-drain port, NRZ at the divisor's bit (read
     at its middle: Lib_async.half_rate), start_on Fall; a character 8E2 is one
     12-bit word (Lib_async.char_word); sent ones are [last] (a gap after
     any of them is no underrun);
   - an answer is one repeating read word (each repeat re-armed by the
     next start bit's fall, from its last read: back-to-back characters
     and gaps alike), a Get a character, the port aborted after the last;
     the stop bits checked (Framing), the even parity (Parity: at once,
     the old one at the stream's end);
   - the answer timeout (24 bits: past the core's 16-bit times) is a
     deadline on each Get's result, stepped by at most 2^14 + 256 cycles
     from a stamp (the last step at least 256: a timeout under 256 waits
     256). It is a character's: from the answer's read word queued, then
     from each result (the old one: the whole answer's, from the
     instruction's end; a deadline kept across Gets is one the schedule
     check sees as possibly past, "met late");
   - a transaction that only sends ends at its last character's end
     (an idle segment queued behind it, taken) plus half a bit (the
     listener's read of the second stop bit; the old send's end);
   - BREAK: a low segment held by a 24.6 ms delay (core_lower chunks it);
     the enable pulse 48 cycles low, the waits on the pin's level;
   - one copy of the start (require, the port's Config) and of the
     answer code: each transaction's entry sets [tr_id] and goes to
     "init", which goes to its body; the continuations after an answer
     by [ret]. Each transaction holds every block (a label is its
     transaction's); the compiler merges them but leaves each
     transaction a jump stub per block (JMP 298 of 619 words). Repeated
     per transaction, the start became a CALLed subroutine, out of which
     the schedule check does not carry the require's bounds ("run-time
     phase has no bound"): hence the one copy.
   Target (the bench partner): the same port, plain Rate (no start_on):
   each character from its start bit's fall (a condition entry), checked
   for a false start (the line high again before the bit's middle: the
   programmer's enable pulse, 800 ns; the old interpreter re-found the
   SYNC's fall in the past, the core cannot), then its 11 other bits a
   read word At the next bit's start (stamp + bit; one source for the
   edge: a start_on port with the entry beside it overran in the
   schedule check, which cannot tie the two to one fall); replies after
   [guard] cycles from the last character's result, the reply's last
   character 11 bits (its second stop bit is the idle line: the
   listener is back before the programmer's next start, which comes from
   the middle of that bit). Operands: n characters into a shift
   register, then the instruction's action. *)
open Jscore
open Core
open Lib
open Lib_async

let no_enable = 0 and no_response = 1 and framing = 2 and parity = 3 and nack = 4 and bad_param = 5

(* a constant 8E2 character's word *)
let const_char c = let p = ref 0 in for i = 0 to 7 do p := !p lxor ((c lsr i) land 1) done; K ((c lsl 1) lor (!p lsl 9) lor 0xC00)
let echar v = match v with K c -> const_char (c land 0xFF) | v -> fst (char_word ~parity:`Even ~stop:2 v)
let put_char ?(n = 12) p v = Put (p, tx_word ~last:true (echar v) n, None)

(* the received word w: framing (a stop bit 0), parity *)
let bad_stop w = Op (Ne, Ext (R w, 10, 2), K 3)
let bad_par w = char_parity_bad ~parity:`Even w

let updi_programmer () =
  let updi = pin "updi" in
  proc "updi_programmer" [ (updi, `Od) ] (fun () ->
      let divisor = param "divisor" 16 and tmo = { lo = param "timeout" 16; hi = param (Host.name "timeout" 1) 8 } in
      let reset_link = param "reset_link" 1 and cs = param "cs" 4 and value = param "value" 8 and address = param "address" 16 and count = param "count" 9 in
      let key = Array.init 4 (fun k -> param (Host.name "key" k) 16) in
      let got = result "got" 8 in
      let rx_bytes = chan ~depth:256 ~to_host:true "rx_bytes" in
      let bt = var "bt" 16 and half = var "half" 16 and w = var "w" 12 and r = var "r" 8 and n = var "n" 9 and ret = var "ret" 3 and tr_id = var "tr_id" 3 in
      let t = var "t" 16 and rl = var "rl" 16 and rh = var "rh" 8 and x = var "x" 16 in
      let lo = is_low updi and hi = is_high updi in
      let line = coder ~od:true ~idle:Released ~start_on:Fall (half_rate bt half) in
      let sync = put_char updi (K 0x55) in
      let instr bytes = sync :: List.map (put_char updi) bytes in
      let lo8 x = Ext (R x, 0, 8) and hi8 x = Ext (R x, 8, 8) in
      let init = require divisor ~lo:64 ~hi:8190 bad_param @ [ Set (bt, R divisor); Set (half, Op (Shr, R divisor, K 1)); Config (updi, line) ] in
      (* the answer: n characters, each to r; then by ret: 0 got := r;
         1, 2, 3 r an ACK, then STS's data, the burst, the end; 4 each to
         rx_bytes, the end *)
      let answer ~cnt rt = [ Set (n, cnt); Set (ret, K rt); Goto "a:go" ] in
      let a = code "a:go" in
      (* the timeout (rh:rl cycles left) in steps of at most 2^14 from a
         stamp: each deadline t a stamp plus constants and one bounded
         register (the schedule check follows it), at most 2^14 ahead *)
      emit a [ Put (updi, rx_word ~rep:true 12, None) ];
      label a "a:arm";
      emit a [ Stamp t; Set (rl, R tmo.lo); Set (rh, R tmo.hi) ];
      label a "a:next";
      emit a
        [ If (Op (Or, R rh, Op (Ltu, K 0x4100, R rl)), [ Set (t, Op (Add, R t, K 0x4000)); Set (rh, Op (Sub, R rh, Op (Ltu, R rl, K 0x4000))); Set (rl, Op (Sub, R rl, K 0x4000)) ],
            [ If (Op (Eq, R rl, K 0), [ Goto "a:silent" ], []);
              (* the last step at least 256 cycles (a deadline the thread
                 meets; only a timeout under 256 is longer) *)
              Set (x, Op (And, R rl, K 0x7FFF)); If (Op (Ltu, R x, K 256), [ Set (x, K 256) ], []); Set (t, Op (Add, R t, R x)); Set (rl, K 0) ]) ];
      label a "a:byte";
      emit a [ Wait ([ (Result updi, Some "a:got") ], Some (At_t t, Some "a:next")) ];
      label a "a:got";
      emit a
        [ Get (updi, w, 12);
          If (bad_stop w, [ Abort (`Port updi); End (Some framing) ], []);
          If (bad_par w, [ Abort (`Port updi); End (Some parity) ], []);
          Set (r, char_data w);
          If (Op (Eq, R ret, K 4), [ Push (rx_bytes, R r) ], []);
          Set (n, Op (Sub, R n, K 1));
          If (Op (Ne, R n, K 0), [ Goto "a:arm" ], []);
          Abort (`Port updi);
          If (Op (And, Op (Ltu, Op (Sub, R ret, K 1), K 3), Op (Ne, R r, K 0x40)), [ End (Some nack) ], []);
          If (Op (Eq, R ret, K 1), [ Goto "k:sts_data" ], []);
          If (Op (Eq, R ret, K 2), [ Goto "k:block" ], []);
          If (Op (Ne, R ret, K 0), [ End None ], []);
          Set (got, R r);
          End None ];
      label a "a:silent";
      emit a [ Abort (`Port updi); End (Some no_response) ];
      (* the continuations *)
      label a "k:sts_data";
      emit a ([ put_char updi (R value) ] @ answer ~cnt:(K 1) 3);
      label a "k:block";
      emit a (instr [ K 0xA0; Ext (Op (Sub, R count, K 1), 0, 8) ] @ instr [ K 0x24 ] @ answer ~cnt:(R count) 4);
      label a "k:sent";
      (* the last character's end (an idle segment queued behind it,
         taken there) and half a bit more (the listener's read of the
         second stop bit) *)
      emit a [ Put (updi, Seg { level = `Released; len = K 0 }, None); Wait ([ (Taken updi, None) ], None); Stamp t; Set (t, Op (Add, R t, R half)); Wait ([], Some (At_t t, None)); Abort (`Port updi); End None ];
      let shared = blocks a in
      let break = [ Put (updi, Seg { level = `Low; len = K 0 }, None); delay 1_476_000; Put (updi, Seg { level = `Released; len = K 0 }, None); delay 3000 ] in
      let bodies =
        [ ( "enable",
            [ If (R reset_link, break @ break @ [ delay 6000 ], []);
              Put (updi, Seg { level = `Low; len = K 48 }, None); Put (updi, Seg { level = `Released; len = K 0 }, None);
              Wait ([ (Taken updi, None) ], None); delay 6;
              (* the UPDI holds the pin low until it is ready *)
              Wait ([ (Level lo, None) ], Some (Within 3000, None));
              Wait ([ (Level hi, None) ], within 60_000 "enable:no");
              delay 600 ]
            @ instr [ K 0xC3; K 0x08 ] (* STCS CTRLB: CCDETDIS *)
            @ instr [ K 0xC2; K 0x80 ] (* STCS CTRLA: IBDLY *)
            @ instr [ K 0x80 ] (* LDCS STATUSA *)
            @ answer ~cnt:(K 1) 0 );
          ("load_cs", instr [ Op (Or, K 0x80, R cs) ] @ answer ~cnt:(K 1) 0);
          ("store_cs", instr [ Op (Or, K 0xC0, R cs); R value ] @ [ Goto "k:sent" ]);
          ("load_byte", instr [ K 0x04; lo8 address; hi8 address ] @ answer ~cnt:(K 1) 0);
          ("store_byte", instr [ K 0x44; lo8 address; hi8 address ] @ answer ~cnt:(K 1) 1);
          ("read_block", instr [ K 0x69; lo8 address; hi8 address ] @ answer ~cnt:(K 1) 2);
          ("read_sib", instr [ K 0xE5 ] @ answer ~cnt:(K 16) 4);
          ("send_key", instr (K 0xE0 :: List.concat_map (fun x -> [ lo8 x; hi8 x ]) (Array.to_list key)) @ [ Goto "k:sent" ]) ]
      in
      (* one copy of the start (the param's range, the port), each
         transaction's entry naming its body: repeated, the compiler made
         it a subroutine, and the schedule check does not carry the
         require's bounds out of one (the Rate's "no bound") *)
      let start = { name = "init"; body = init @ List.mapi (fun i (nm, _) -> If (Op (Eq, R tr_id, K i), [ Goto (nm ^ ":body") ], [])) bodies @ [ End (Some bad_param) ] } in
      let rest = start :: List.map (fun (nm, b) -> { name = nm ^ ":body"; body = b }) bodies @ [ { name = "enable:no"; body = [ End (Some no_enable) ] } ] @ shared in
      List.mapi (fun i (nm, _) -> { tr_name = nm; blocks = { name = nm ^ ":go"; body = [ Set (tr_id, K i); Goto "init" ] } :: rest }) bodies)

let updi_target () =
  let updi = pin "updi_t" in
  proc "updi_target" [ (updi, `Od) ] (fun () ->
      let divisor = param "divisor_t" 16 and guard = param "guard" 16 in
      let writes = chan ~to_host:true "writes" in
      let bt = var "bt" 16 and half = var "half" 16 and half2 = var "half2" 16 and w = var "w" 11 and t = var "t" 16 in
      let op = var "op" 8 and a = var "a" 16 and d = var "d" 8 and cs_last = var "cs_last" 8 and ptr = var "ptr" 16 and rep = var "rep" 8 and i = var "i" 5 and n = var "n" 4 and ph = var "ph" 1 and sa = var "sa" 16 in
      let fall = falls updi and hi = is_high updi in
      let sib = table "sib" (Array.init 16 (fun j -> Char.code "megaAVR P:0D:1-3".[j])) in
      let line = coder ~od:true ~idle:Released (half_rate bt half) in
      (* a character into x: its start bit's fall (the entry), the line
         still low at the bit's middle (else a false start: Drop), the
         rest (8 data, parity, 2 stop: 11 bits) a word At the next bit's
         start; a framing error: Lost. The entry is cleared after the
         result, in the stop bits *)
      let get8 x =
        [ Wait ([ (Fired fall, None) ], None); Stamp t; Set (t, Op (Add, R t, R half)); Wait ([ (Level hi, Some "Drop") ], Some (At_t t, None));
          Set (t, Op (Add, R t, R half2)); Put (updi, rx_word 11, Some t); Get (updi, w, 11); Abort (`Cond fall);
          If (Op (Ne, Ext (R w, 9, 2), K 3), [ Goto "Lost" ], []); Set (x, Ext (R w, 0, 8)) ]
      in
      (* [guard] after the last character's result *)
      let turn = [ Abort (`Port updi); Stamp t; Set (t, Op (Add, R t, R guard)); Wait ([], Some (At_t t, None)) ] in
      (* a reply's last character 11 bits: its second stop bit is the
         line's idle, and the reader after it is ready from there (the
         programmer sends from the middle of that bit: its read word's
         last read) *)
      let reply v = turn @ [ put_char ~n:11 updi v ] in
      let sent = [ Config (updi, line); Abort (`Cond fall) ] in
      let last_or c ~last v = If (c, [ put_char ~n:11 updi v ] @ last, [ put_char updi v ]) in
      let top v = Op (Eq, Op (Shr, R op, K 5), K v) in
      let rx k = [ Set (n, K k); Goto "Rx" ] in
      let b name body = { name; body } in
      [ { tr_name = "serve";
          blocks =
            [ b "init"
                (require divisor ~lo:128 ~hi:8180 0 @ require guard ~lo:64 ~hi:30000 0
                @ [ Set (bt, R divisor); Set (half, Op (Shr, R divisor, K 1)); Set (half2, Op (Add, R half, Op (And, R bt, K 1))); Config (updi, line); Goto "Lost" ]);
              (* after a reply: its characters sent first *)
              b "Sent" (sent @ [ Goto "Listen" ]);
              b "Lost" [ Set (rep, K 0) ];
              b "Drop" [ Abort (`Port updi); Abort (`Cond fall) ];
              (* SYNC, the instruction, then its operand characters (Rx) *)
              b "Listen"
                (get8 d @ [ If (Op (Ne, R d, K 0x55), [ Goto "Lost" ], []) ] @ get8 op
                @ [ If (Op (Ne, Par (Ext (R w, 0, 9)), K 0), [ Goto "Lost" ], []);
                    Set (ph, K 0);
                    If (top 4, [ If (Op (Eq, Op (And, R op, K 15), K 0), [ Set (d, K 0x30) ], [ Set (d, R cs_last) ]) ] @ reply (R d) @ [ Goto "Sent" ], []);
                    If (Op (Or, top 6, top 5), rx 1, []);
                    If (top 1, turn @ [ Goto "Ld_ptr" ], []);
                    If (Op (And, top 7, Ext (R op, 2, 1)), turn @ [ Set (i, K 0); Goto "Sib" ], []);
                    If (top 7, rx 8, rx 2) ]);
              (* n characters, the last two in a (the first low) *)
              b "Rx" (get8 d @ [ Set (a, Op (Or, Op (Shr, R a, K 8), Op (Shl, R d, K 8))); Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 0), [ Goto "Rx" ], []) ]);
              b "Do"
                ([ If (top 6, [ Set (cs_last, R d); Goto "Listen" ], []);
                  If (top 5, [ Set (rep, R d); Goto "Listen" ], []);
                  If (top 0, reply (Op (Xor, Ext (R a, 0, 8), Ext (R a, 8, 8))) @ [ Goto "Sent" ], []);
                  If (top 3, [ Set (ptr, R a) ] @ reply (K 0x40) @ [ Goto "Sent" ], []);
                  If (top 7, [ Push (writes, Op (Or, K 0xFF00, R d)); Push (writes, K 0xFF); Goto "Listen" ], []);
                  (* STS: the address, ACK, the data, ACK *)
                  If (Op (Eq, R ph, K 0), [ Set (sa, R a); Set (ph, K 1) ] @ reply (K 0x40) @ sent @ rx 1, []) ]
                @ reply (K 0x40) @ [ Push (writes, Op (Or, Op (Shl, R sa, K 8), R d)); Push (writes, Ext (R sa, 8, 8)); Goto "Sent" ]);
              b "Ld_ptr" [ Set (d, Ext (R ptr, 0, 8)); Set (ptr, Op (Add, R ptr, K 1)); last_or (Op (Eq, R rep, K 0)) ~last:[ Goto "Sent" ] (R d); Set (rep, Op (Sub, R rep, K 1)); Goto "Ld_ptr" ];
              b "Sib" [ Set (d, Idx (sib, R i)); last_or (Op (Eq, R i, K 15)) ~last:[ Goto "Sent" ] (R d); Set (i, Op (Add, R i, K 1)); Goto "Sib" ] ] } ])

let all = [ ("updi_programmer", updi_programmer, []); ("updi_target", updi_target, []) ]
