(* dsl/fanout/sd.ml (SD host, native SD mode, 1-bit bus; SD Physical
   Layer Simplified Specification v9.10) in the core. Host names: params
   clk_half nac_limit block cmd_index cmd_arg resp_kind resp_busy,
   results status ocr cid rca (32-, 120-bit values as Core.Host words),
   FIFO block_data, pins clk cmd dat0, transactions init / read_block /
   any_command; fail codes as the old sd_error (No_response 0 ..
   Data_end_bit 9), and Bad_clk_half 10 (W5g: clk_half below 8).

   CLK is ours: a clock out of half = clk_half cycles a phase (at least
   8: Lib.require, so the schedule check and cc know the phase's range;
   the old program took max 8 clk_half), read
   at the rise, changed at the fall (6.6). Two data ports clock it in turn
   (bchip's shared clock): CMD's (tx and rx, hunting a response's start
   bit), and CLK's own port reading DAT0 (a ui pin: no clock out of its
   own), hunting R1b's busy end and a block's start bit. The card is
   static between clocks (CLK may stop, 4.4): stretch None.

   A hunt's limit (N_CR 64 clocks, N_AC nac_limit clocks, 4.12.4) is a
   deadline in the low phase after the limit's last clock, then an Abort:
   so the clock gives exactly that many clocks. Every frame is MSB first;
   a response after its start bit is the header (transmission bit and 6
   bits), its content in 16-bit words, then CRC7 and the end bit (8). *)
open Jscore
open Core
open Lib

let no_response = 0 and bad_response = 1 and response_crc = 2 and card_error = 3 and unusable_card = 4
let not_ready = 5 and busy_timeout = 6 and read_timeout = 7 and data_crc = 8 and data_end_bit = 9 and bad_clk_half = 10

let crc7 = { width = 7; poly = 0x09; lsb = false }
let crc16 = { width = 16; poly = 0x1021; lsb = false }

(* a piece of code: straight-line statements and labelled blocks; [emit]
   appends to the current block, [label l] starts block l (the current
   falls through to it), [side] adds a block placed after the code *)
type code = { mutable blocks : block list; mutable cur : stmt list; mutable name : label; mutable side : block list; mutable n : int; pre : string }

let code pre first = { blocks = []; cur = []; name = pre ^ first; side = []; n = 0; pre }
let emit c l = c.cur <- c.cur @ l
let label c l = c.blocks <- c.blocks @ [ { name = c.name; body = c.cur } ]; c.cur <- []; c.name <- l
let fresh c s = c.n <- c.n + 1; Printf.sprintf "%s%s%d" c.pre s c.n
let side c b = c.side <- c.side @ [ b ]
let finish c = label c ""; List.filter (fun (b : block) -> b.name <> "") c.blocks @ c.side

let sd_host () =
  let clk = pin "clk" and cmd = pin "cmd" and dat0 = pin "dat0" in
  proc "sd_host" [ (clk, `Out); (cmd, `Io); (dat0, `In) ] (fun () ->
      let clk_half = param "clk_half" 9 in
      let nac_limit = param "nac_limit" 16 and nac_limit_hi = param "nac_limit#1" 8 in
      let block = param "block" 16 and block_hi = param "block#1" 16 in
      let cmd_index = param "cmd_index" 6 and cmd_arg = param "cmd_arg" 16 and cmd_arg_hi = param "cmd_arg#1" 16 in
      let resp_kind = param "resp_kind" 2 and resp_busy = param "resp_busy" 1 in
      let status = result "status" 16 and status_hi = result "status#1" 16 in
      let ocr = result "ocr" 16 and ocr_hi = result "ocr#1" 16 and rca = result "rca" 16 in
      let cid = Array.init 8 (fun k -> result (Host.name "cid" k) (if k = 7 then 8 else 16)) in
      let block_data = chan ~depth:512 ~to_host:true "block_data" in
      let half = var "half" 16 and t = var "t" 16 and w = var "w" 16 and crc = var "crc" 16 and resp_ok = var "resp_ok" 1 in
      let a1 = var "a1" 16 and a0 = var "a0" 16 and lo = var "lo" 16 and hi = var "hi" 16 and m = var "m" 16 in
      let hcs = var "hcs" 1 and ccs = var "ccs" 1 and tries = var "tries" 7 and data_ok = var "data_ok" 1 and rca_status = var "rca_status" 16 in
      let resp_index = var "resp_index" 6 and n = var "n" 16 in
      let clock = Lib_clocked.clock_out ~stretch:None ~sample:Rise ~t_low:(R half) ~t_high:(R half) clk in
      let cmd_c = coder ~idle:Released ~msb:true ~hunt:true clock in
      let dat_c = coder ~idle:Released ~msb:true ~hunt:true ~read_from:dat0 clock in
      let dat_plain = { dat_c with hunt = false } in
      let word ?(last = false) ~drive ~read v k = Word { v; n = K k; drive; read; check = `No; rep = false; last; raw = false; alt = false } in
      let tx ?last v k = Put (cmd, word ?last ~drive:true ~read:false v k, None) in
      let rx ?last p k = Put (p, word ?last ~drive:false ~read:true (K 0) k, None) in
      let fail e = [ End (Some e) ] in
      let ne a b = Op (Ne, a, b) in
      (* the half phase, at least 8 cycles (required); the ports' timing from it *)
      let setup = require ~lo:8 clk_half bad_clk_half @ [ Set (half, R clk_half); Config (cmd, cmd_c); Config (clk, dat_c) ] in
      (* ---- a command (4.7.2): 8 clocks CMD released (N_CC / N_RC), then
         0 1 index(6) argument(32) CRC7 1; the argument in a1 (31..16),
         a0 (15..0) *)
      let crc_byte e = Crc (crc, None, crc7, e, 8) in
      let issue c idx =
        emit c
          [ Put (cmd, word ~drive:false ~read:false (K 0) 8, None);
            Set (crc, K 0); crc_byte idx; crc_byte (Op (Shr, R a1, K 8)); crc_byte (R a1); crc_byte (Op (Shr, R a0, K 8)); crc_byte (R a0);
            tx (Op (Or, Op (Shl, idx, K 8), Op (Shr, R a1, K 8))) 16;
            tx (Op (Or, Op (Shl, R a1, K 8), Op (Shr, R a0, K 8))) 16;
            (* the CRC7 in the register's top 7 bits *)
            tx ~last:true (Op (Or, Op (Shl, R a0, K 8), Op (Or, Op (And, Op (Shr, R crc, K 8), K 0xFE), K 1))) 16 ]
      in
      let arg c x1 x0 = emit c [ Set (a1, x1); Set (a0, x0) ] in
      let cmd_n k = K (0x40 lor k) in
      (* ---- a hunt for a start bit ([pattern]) on port p within a limit
         of clocks: from idle (Config waits for the port's last item), the
         hunting word (tport hs: the matching read, then its 1 bit: into
         w), then [first] queued behind it. The deadline (to
         label [late]) is in the low phase after the limit's last clock:
         rise k at s + (2k - 1) half, s = now + 3 (the start's window) *)
      let hunt c p ~pattern ~limit ~late ~first =
        emit c ([ Config (p, if p = cmd then cmd_c else dat_c); Put (p, word ~drive:false ~read:true (K pattern) 1, None) ] @ first);
        emit c [ Stamp t; Set (t, Op (Add, R t, Op (Add, K 3, Op (Shr, R half, K 1)))) ];
        (match limit with
        | `N_cr -> (* 64 clocks: 128 half *) emit c [ Set (t, Op (Add, R t, Op (Shl, R half, K 7))); Wait ([ (Result p, None) ], Some (At_t t, Some late)) ]
        | `Nac ->
            (* nac_limit clocks (24 bits: lo, hi): chunks of 64, then the rest *)
            let loop = fresh c "nac" and found = fresh c "found" in
            emit c [ Set (lo, R nac_limit); Set (hi, R nac_limit_hi) ];
            label c loop;
            emit c
              ([ If
                   ( Op (Or, ne (R hi) (K 0), Op (Geu, R lo, K 64)),
                     [ Set (t, Op (Add, R t, Op (Shl, R half, K 7))); Wait ([ (Result p, Some found) ], Some (At_t t, None));
                       If (Op (Ltu, R lo, K 64), [ Set (hi, Op (Sub, R hi, K 1)) ], []); Set (lo, Op (Sub, R lo, K 64)); Goto loop ],
                     [] );
                 Set (m, K 0) ]
              (* m := lo x 2 half (lo < 64) *)
              @ List.init 6 (fun k -> If (bit (R lo) k, [ Set (m, Op (Add, R m, Op (Shl, R half, K (k + 1)))) ], []))
              @ [ Set (t, Op (Add, R t, R m)); Wait ([ (Result p, None) ], Some (At_t t, Some late)) ]);
            label c found);
        emit c [ Get (p, w, 1) ]
      in
      (* ---- responses (4.9), after the start bit and the transmission
         bit (the hunting word's): the header (6 bits), the content words,
         CRC7 and the end bit (8); resp_ok := the CRC7 (a leading 0 keeps
         a 0 register 0: from the header).
         [frame ws]: the statements reading words [(bits, reg, steps after
         its Get)], each queued one ahead of its Get (the first, returned
         apart, goes behind the hunting word) *)
      let frame p ws =
        let ws = Array.of_list ws in
        let k = Array.length ws in
        let put i = let b, _, _ = ws.(i) in rx ~last:(i = k - 1) p b in
        (put 0, List.concat (List.init k (fun i -> let b, r, after = ws.(i) in (if i + 1 < k then [ put (i + 1) ] else []) @ (Get (p, r, b) :: after))))
      in
      let crc_word x = [ Crc (crc, None, crc7, Op (Shr, x, K 8), 8); Crc (crc, None, crc7, x, 8) ] in
      let tail = (8, w, [ Set (resp_ok, Op (Eq, Op (Shr, R w, K 1), Op (Shr, R crc, K 9))); If (Op (Eq, bit (R w) 0, K 0), fail bad_response, []) ]) in
      let hdr_crc = [ Set (crc, K 0); Crc (crc, None, crc7, Op (Shl, R w, K 2), 6) ] in
      let hdr_is v = (6, w, If (ne (R w) (K v), fail bad_response, []) :: hdr_crc) in
      let r1_ws idx = [ hdr_is idx; (16, status_hi, crc_word (R status_hi)); (16, status, crc_word (R status)); tail ] in
      (* R2: 0 111111, CID[127:8] (cid#7 .. cid), CRC7 over those, 1 *)
      let r2_ws =
        [ (6, w, [ If (ne (R w) (K 0x3F), fail bad_response, []); Set (crc, K 0) ]); (8, cid.(7), [ Crc (crc, None, crc7, R cid.(7), 8) ]) ]
        @ List.init 7 (fun j -> let r = cid.(6 - j) in (16, r, crc_word (R r)))
        @ [ tail ]
      in
      (* R3: 0 111111, OCR, 1111111 1 (no CRC) *)
      let r3_ws = [ (6, w, [ If (ne (R w) (K 0x3F), fail bad_response, []) ]); (16, ocr_hi, []); (16, ocr, []); (8, w, [ If (ne (R w) (K 0xFF), fail bad_response, []) ]) ] in
      (* a response on CMD within N_CR; [timeout]: its statements (they end
         the transaction, or [`Continue] past the response) *)
      let read_response c ?(timeout = `Fail no_response) ws =
        let late = fresh c "late" in
        let first, rest = frame cmd ws in
        hunt c cmd ~pattern:0 ~limit:`N_cr ~late ~first:[ first ];
        emit c (If (ne (R w) (K 0), fail bad_response, []) :: rest);
        match timeout with
        | `Fail e -> side c { name = late; body = [ Abort (`Port cmd); End (Some e) ] }
        | `Continue l ->
            let after = fresh c "after" in
            side c { name = late; body = (Abort (`Port cmd) :: l) @ [ Goto after ] };
            label c after
      in
      (* 4.10.1: type E bits 31..26, 24..19, 16, 3 *)
      let check_r1 c =
        emit c
          [ If (Op (Eq, R resp_ok, K 0), fail response_crc, []);
            If (Op (Or, ne (Op (And, R status_hi, K 0xFDF9)) (K 0), ne (Op (And, R status, K 0x0008)) (K 0)), fail card_error, []) ]
      in
      let exchange c idx x1 x0 = arg c x1 x0; issue c (cmd_n idx); read_response c (r1_ws idx); check_r1 c in
      let crc_bad c = emit c [ If (Op (Eq, R resp_ok, K 0), fail response_crc, []) ] in
      (* R1b busy (4.9.2): DAT0 low from up to 2 clocks after the end bit;
         past those, clock until it reads high, at most nac_limit clocks:
         1-bit reads, each queued as the one before is read (no hunting
         word: its bit after the match would add a clock) *)
      let busy c =
        let loop = fresh c "busy" in
        emit c [ Config (clk, dat_plain); Put (clk, word ~drive:false ~read:false (K 0) 2, None); Set (lo, R nac_limit); Set (hi, R nac_limit_hi) ];
        label c loop;
        emit c
          [ rx clk 1; Get (clk, w, 1);
            If (Op (Eq, R w, K 0),
                [ If (Op (And, Op (Eq, R hi, K 0), Op (Eq, R lo, K 0)), fail busy_timeout, []);
                  If (Op (Eq, R lo, K 0), [ Set (hi, Op (Sub, R hi, K 1)) ], []); Set (lo, Op (Sub, R lo, K 1)); Goto loop ], []) ]
      in
      let get_status c = exchange c 13 (R rca) (K 0) in
      (* ---- init (4.2.3, figure 4-2) ---- *)
      let init =
        let c = code "i:" "start" in
        emit c setup;
        (* 6.4.1: 80 clocks, CMD high *)
        emit c (List.init 5 (fun _ -> tx (K 0xFFFF) 16));
        arg c (K 0) (K 0);
        issue c (cmd_n 0);
        (* CMD8: a version 1.x card does not answer *)
        arg c (K 0) (K 0x1AA);
        issue c (cmd_n 8);
        emit c [ Set (hcs, K 1); Set (resp_ok, K 1) ];
        read_response c ~timeout:(`Continue [ Set (hcs, K 0); Set (resp_ok, K 1) ])
          [ hdr_is 8; (16, w, crc_word (R w)); (16, w, crc_word (R w) @ [ If (ne (Op (And, R w, K 0xFFF)) (K 0x1AA), fail unusable_card, []) ]); tail ];
        crc_bad c;
        emit c [ Set (tries, K 0) ];
        label c "i:Ask";
        emit c [ Set (tries, Op (Add, R tries, K 1)); If (Op (Eq, R tries, K 100), fail not_ready, []) ];
        exchange c 55 (K 0) (K 0);
        arg c (Op (Or, K 0x00FF, Op (Shl, R hcs, K 14))) (K 0x8000);
        issue c (cmd_n 41);
        read_response c r3_ws;
        emit c [ If (bit (R ocr_hi) 15, [ Goto "i:Ready" ], []); delay 600_000 (* 10 ms *); Goto "i:Ask" ];
        label c "i:Ready";
        emit c [ Set (ccs, bit (R ocr_hi) 14) ];
        arg c (K 0) (K 0);
        issue c (cmd_n 2);
        read_response c r2_ws;
        crc_bad c;
        issue c (cmd_n 3);
        read_response c [ hdr_is 3; (16, rca, crc_word (R rca)); (16, rca_status, crc_word (R rca_status)); tail ];
        crc_bad c;
        exchange c 7 (R rca) (K 0);
        busy c;
        emit c [ If (R ccs, [ End None ], []) ];
        exchange c 16 (K 0) (K 512);
        emit c [ End None ];
        { tr_name = "init"; blocks = finish c }
      in
      (* ---- one block (4.3.3): 0, 512 bytes, CRC16, 1 on DAT0 ---- *)
      let read_block =
        let c = code "r:" "start" in
        emit c setup;
        (* SDSC: a byte address (block x 512) *)
        emit c
          [ If (R ccs, [ Set (a1, R block_hi); Set (a0, R block) ], [ Set (a1, Op (Or, Op (Shl, R block_hi, K 9), Op (Shr, R block, K 7))); Set (a0, Op (Shl, R block, K 9)) ]) ];
        issue c (cmd_n 17);
        (* the hunting word's bit is the data's first: the rest of word 0
           queued behind it; each word w processed while the next shifts *)
        side c { name = "r:late"; body = [ Abort (`Port clk); Goto "r:Timeout" ] };
        hunt c clk ~pattern:0 ~limit:`Nac ~late:"r:late" ~first:[ rx clk 15 ];
        emit c [ Set (m, Op (Shl, R w, K 15)); rx clk 16; Get (clk, w, 15); Set (w, Op (Or, R w, R m)); Set (crc, K 0); Set (n, K 256) ];
        label c "r:Word";
        emit c
          [ Crc (crc, None, crc16, Op (Shr, R w, K 8), 8); Crc (crc, None, crc16, R w, 8);
            Push (block_data, Op (Shr, R w, K 8)); Push (block_data, Op (And, R w, K 0xFF));
            If (ne (R n) (K 1), [ rx clk 16; Get (clk, w, 16); Set (n, Op (Sub, R n, K 1)); Goto "r:Word" ], []);
            (* the CRC16 (queued), then the end bit *)
            rx ~last:true clk 1; Get (clk, w, 16); Set (data_ok, Op (Eq, R w, R crc)); Get (clk, w, 1);
            If (Op (Eq, R w, K 0), fail data_end_bit, []);
            Set (n, Op (Eq, R data_ok, K 0)); Goto "r:Status" ];
        (* one CMD13 for the three ends (W5e: the word budget): n the
           outcome, 0 done, 1 Data_crc, 2 Read_timeout *)
        label c "r:Timeout";
        emit c [ Set (n, K 2) ];
        label c "r:Status";
        get_status c;
        emit c [ If (Op (Eq, R n, K 0), [ End None ], []); If (Op (Eq, R n, K 1), fail data_crc, []) ];
        emit c (fail read_timeout);
        { tr_name = "read_block"; blocks = finish c }
      in
      (* ---- any command: R1 (status), R2 (cid), R3 (ocr) by resp_kind ---- *)
      let any_command =
        let c = code "a:" "start" in
        emit c setup;
        arg c (R cmd_arg_hi) (R cmd_arg);
        issue c (Op (Or, R cmd_index, K 0x40));
        emit c [ If (Op (Eq, R resp_kind, K 0), [ End None ], []) ];
        let late = fresh c "late" in
        side c { name = late; body = [ Abort (`Port cmd); End (Some no_response) ] };
        let r1 = [ (6, w, Set (resp_index, R w) :: hdr_crc); (16, status_hi, crc_word (R status_hi)); (16, status, crc_word (R status)); tail ] in
        let first, r1s = frame cmd r1 in
        let rest ws = snd (frame cmd ws) in
        hunt c cmd ~pattern:0 ~limit:`N_cr ~late ~first:[ first ];
        emit c [ If (ne (R w) (K 0), fail bad_response, []); If (Op (Eq, R resp_kind, K 1), r1s, [ If (Op (Eq, R resp_kind, K 2), rest r2_ws, rest r3_ws) ]) ];
        emit c
          [ If (Op (And, ne (R resp_kind) (K 3), Op (Eq, R resp_ok, K 0)), fail response_crc, []);
            If (Op (And, Op (Eq, R resp_kind, K 1), ne (R resp_index) (R cmd_index)), fail bad_response, []);
            If (Op (Eq, R resp_busy, K 0), [ End None ], []) ];
        busy c;
        emit c [ End None ];
        { tr_name = "any_command"; blocks = finish c }
      in
      [ init; read_block; any_command ])
