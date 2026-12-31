(* Held-out set 2: SDI-12 (dsl/heldout/sdi12.ml, its spec notes; v1
   docs/studies/heldout-2-src/sdi12.ml) in the core. Host names: recorder
   FIFOs command (84 bits: 6 words) / answer, params tries_max listen_ms
   (26 bits: 2 words), result chars_in, pin rec_sdi, transactions transact
   / listen (fails No_response 0, Bad_command 1); sensor param address,
   FIFOs response / srq / commands, var awake (a soft flag), pin sen_sdi,
   transaction serve.

   The line: 1200 baud (50000 cycles a bit: Rate 24000 + 26000, the
   tick's multiples of 16; read 48% into a bit: a host waiting on the
   v1 machine's end, which reads earlier than mid-bit, finds us done), 7E1 words of 10 bits in the coder's inverted
   NRZ (marking low), tri-state at rest (released; the sensor's pull-down
   marks it); a receive re-arms at each start bit's rise (start_on). Break
   and marking are segments. The windows are deadlines on the next start
   rise (a Within) from the last character's stop read; the sensor's
   answer starts at an exact time (At, a 32-bit clock: Lib_async.at32)
   8.4 ms after the command's stop. The sensor's CRC-16/ARC is the barrel
   CRC op. Its three preemptions (the old machine's ~on): break and
   doze are Ons (two a thread: the package's on entries), the service
   request an event of the command wait. *)
open Jscore
open Core
open Lib

let bit = 50_000
let char_len = 10 * bit
let stop_read = (9 * bit) + 24_000 (* a word's last read, from its start *)
let bang = 0x21 and cr = 0x0D and lf = 0x0A
let line ?start_on () = coder ~idle:Released ?start_on ~code:(Linecoder.inverted Linecoder.nrz) (rate (K 24_000) (K 26_000))
let ch7 v = fst (Lib_async.char_word ~parity:`Even ~bits:7 v)
let lvl p l = Put (p, Seg { level = l; len = K 0 }, None)
let rx_char ~p = [ Put (p, rx_word ~rep:true 10, None) ]

(* a received word: its data, a framing error (stop 0), a parity error *)
let rdata w = Ext (R w, 1, 7)
let framing w = Op (Eq, Ext (R w, 9, 1), K 0)
let parity_bad w = Par (Ext (R w, 1, 8))

(* the last character queued sent (its start, then its 10 bits) *)
let sent p = [ Wait ([ (Taken p, None) ], None); delay char_len ]

let recorder () =
  let rec_sdi = pin "rec_sdi" in
  proc "recorder" [ (rec_sdi, `Io) ] (fun () ->
      let command = chan ~to_host:false "command" and answer = chan ~to_host:true "answer" in
      let tries_max = param "tries_max" 3 and listen_ms = Lib_async.param32 "listen_ms" and chars_in = result "chars_in" 8 in
      let cmd = Array.init 6 (fun i -> var (Printf.sprintf "cmd%d" i) 16) and out = Array.init 6 (fun i -> var (Printf.sprintf "out%d" i) 16) in
      let c = var "c" 7 and rc = var "rc" 7 and w = var "w" 10 and tries = var "tries" 3 and nin = var "nin" 8 and bad = var "bad" 1 in
      let start = rises rec_sdi in
      (* The old rule "a new break once 87 ms of marking have passed" (the
         old machine's stable condition) is not an entry here: every way
         into Retry is within 16.67 ms (+ a character) of the line's last
         activity (our command's stop, or a received character), so 87 ms
         of marking cannot have passed there; the entry (a cascade pair)
         would only cost the chip two of its four counter entries. *)
      let end_attempt bad = Push (answer, K (0x100 lor (bad lsl 7))) in
      let next ~d ~late = [ Abort (`Cond start); Wait ([ (Fired start, None) ], Some (Within d, Some late)); Get (rec_sdi, w, 10) ] in
      (* the reply's states (prefix p), the first character's wait [first] before them *)
      let reply p first =
        [ { name = p ^ "Reply"; body = [ Set (nin, K 0); Set (bad, K 0) ] @ first };
          { name = p ^ "Got";
            body =
              [ If (framing w, [ Goto (p ^ "Garbled") ], []); Set (rc, rdata w); If (parity_bad w, [ Set (bad, K 1) ], []);
                Push (answer, Op (Or, Op (Shl, parity_bad w, K 7), R rc)); Set (nin, Op (Add, R nin, K 1));
                If (Op (Eq, R rc, K lf), [ If (R bad, [ Goto (p ^ "Garbled") ], []); end_attempt 0; Set (chars_in, R nin); Abort (`Port rec_sdi); End None ], []) ] };
          { name = p ^ "Next"; body = next ~d:(char_len + 99_600 - stop_read) ~late:(p ^ "Garbled") @ [ Goto (p ^ "Got") ] };
          { name = p ^ "Garbled"; body = [ end_attempt 1; Goto (p ^ "Retry") ] } ]
      in
      let shift7 = List.init 6 (fun i -> Set (out.(i), if i = 5 then Op (Shr, R out.(i), K 7) else Op (Or, Op (Shr, R out.(i), K 7), Op (Shl, Ext (R out.(i + 1), 0, 7), K 9)))) in
      let k = Lib_async.clock () and dl = Lib_async.var32 "dl" in
      let listen_wait =
        let cc = Lib_async.code "l:go" in
        Lib_async.emit cc ([ Config (rec_sdi, line ~start_on:Rise ()); Abort (`Port rec_sdi) ] @ rx_char ~p:rec_sdi @ [ Abort (`Cond start) ] @ Lib_async.clock_start k @ Lib_async.add32 k dl k.c listen_ms);
        Lib_async.wait_until cc k [ (Fired start, Some "l:first") ] dl ~expired:"l:Retry";
        Lib_async.blocks cc
      in
      [ { tr_name = "transact";
          blocks =
            [ { name = "go"; body = [ Config (rec_sdi, line ~start_on:Rise ()) ] @ List.map (fun r -> Pop (command, r)) (Array.to_list cmd) @ [ Set (tries, K 0) ] };
              { name = "Break"; body = [ Abort (`Port rec_sdi); lvl rec_sdi `High; delay 750_000; lvl rec_sdi `Low; delay 504_000 ] };
              { name = "Send"; body = Array.to_list (Array.mapi (fun i r -> Set (out.(i), R r)) cmd) };
              { name = "Char";
                body =
                  [ Set (c, Ext (R out.(0), 0, 7)) ] @ shift7
                  @ [ Put (rec_sdi, tx_word (ch7 (R c)) 10, None); If (Op (Eq, R c, K bang), [ Goto "Sent" ], []);
                      If (Op (Eq, Op (Or, Op (Or, R out.(0), R out.(1)), Op (Or, Op (Or, R out.(2), R out.(3)), Op (Or, R out.(4), R out.(5)))), K 0), [ End (Some 1) ], []); Goto "Char" ] };
              (* the response's start within 16.67 ms of the command's end *)
              { name = "Sent"; body = sent rec_sdi @ rx_char ~p:rec_sdi @ [ Goto "Reply" ] };
              { name = "Retry";
                body =
                  [ Abort (`Port rec_sdi); Set (tries, Op (Add, R tries, K 1)); If (Op (Eq, R tries, R tries_max), [ End (Some 0) ], []);
                    lvl rec_sdi `Low; delay 504_000; Goto "Send" ] } ]
            @ reply "" (next ~d:1_000_200 ~late:"Retry" @ [ Goto "Got" ]) };
        { tr_name = "listen";
          blocks =
            listen_wait @ [ { name = "l:Retry"; body = [ Abort (`Port rec_sdi); End (Some 0) ] }; { name = "l:first"; body = [ Set (nin, K 0); Set (bad, K 0); Get (rec_sdi, w, 10) ] } ]
            @ List.filter (fun (b : block) -> b.name <> "l:Reply") (reply "l:" []) } ])

let sensor () =
  let sen_sdi = pin "sen_sdi" in
  proc "sensor" [ (sen_sdi, `Io) ] (fun () ->
      let address = param "address" 7 in
      let response = chan ~to_host:false ~depth:80 "response" and srq = chan ~to_host:false ~depth:4 "srq" and commands = chan ~to_host:true "commands" in
      let sc = var "sc" 7 and s7 = var "s7" 7 and so = var "so" 8 and n = var "n" 4 and ours = var "ours" 1 and awake = flag "awake" and w = var "w" 10 and crc = var "crc" 16 in
      let start = rises sen_sdi in
      (* spacing for 9 ms: a break *)
      let break_seen = entry (Spin sen_sdi) ~mode:(Held (540_000 - 1)) (fun a _ _ _ -> a) in
      (* 100 ms of marking while awake: back to sleep *)
      let dozed = entry ~b:(Sflag awake) (Spin sen_sdi) ~mode:(Held (6_000_000 - 1)) (fun a _ b _ -> (not a) && b) in
      let crc_spec = { width = 16; poly = 0x8005; lsb = true } in
      let tx v = Put (sen_sdi, tx_word (ch7 v) 10, None) in
      let rearm = Lib_misc.restart awake in
      let k = Lib_async.clock () and d = Lib_async.var32 "at" in
      let at_blocks pre after =
        let c = Lib_async.code pre in
        Lib_async.at32 c k d;
        Lib_async.emit c after;
        Lib_async.blocks c
      in
      [ { tr_name = "serve";
          blocks =
            [ { name = "go"; body = [ Config (sen_sdi, line ~start_on:Rise ()) ] };
              { name = "Sleep"; body = [ Set (awake, K 0); On [ (Level break_seen, "Woke") ]; Wait ([ (Level break_seen, Some "Woke") ], None) ] };
              { name = "Woke"; body = [ On []; Abort (`Port sen_sdi); Set (awake, K 0); Wait ([ (Level (is_low sen_sdi), None) ], None); delay 1; Set (awake, K 1) ] };
              { name = "Cmd"; body = [ Set (n, K 0); Set (ours, K 0); Abort (`Port sen_sdi); On [ (Level break_seen, "Woke"); (Level dozed, "Sleep") ] ] @ rx_char ~p:sen_sdi };
              { name = "First"; body = [ Wait ([ (Result sen_sdi, None); (Data srq, Some "Srq_mark") ], None); Get (sen_sdi, w, 10); Goto "Rx" ] };
              { name = "More"; body = [ Abort (`Cond start); Wait ([ (Fired start, None) ], Some (Within (char_len + 99_600 - stop_read), Some "Cmd")); Get (sen_sdi, w, 10) ] };
              { name = "Rx";
                body =
                  [ If (Op (Or, framing w, parity_bad w), [ Goto "Cmd" ], []); Set (sc, rdata w);
                    If (Op (Eq, R n, K 0), [ Set (ours, Op (Or, Op (Eq, R sc, R address), Op (Eq, R sc, K 0x3F))) ], []);
                    If (R ours, [ Push (commands, Op (Or, Op (Shl, Op (Eq, R sc, K bang), K 7), R sc)) ], []);
                    Set (n, Op (Add, R n, K 1)); If (Op (Eq, R sc, K bang), [ Goto "Check" ], []); If (Op (Eq, R n, K 15), [ Goto "Cmd" ], []); Goto "More" ] };
              (* k from the '!' stop read; d: the answer's start, 8.4 ms after its stop bit *)
              { name = "Check"; body = Lib_async.clock_start k @ rearm @ [ Abort (`Port sen_sdi); If (R ours, [], [ Goto "Cmd" ]) ]
                @ Lib_async.set32 d (char_len + 504_000 - stop_read) @ Lib_async.add32 k d k.c d @ [ If (Op (Eq, R n, K 2), [ Goto "Ack" ], []) ] };
              (* the host answers within 5.5 ms of the '!' character's stop bit *)
              { name = "Host"; body = [ Wait ([ (Data response, None) ], Some (Within (char_len + 330_000 - stop_read), Some "Cmd")); On [ (Level break_seen, "Woke") ]; Set (crc, K 0); lvl sen_sdi `Low; Pop (response, so) ] } ]
            @ at_blocks "h:at" [ Put (sen_sdi, tx_word (ch7 (Ext (R so, 0, 7))) 10, Some k.t); Crc (crc, None, crc_spec, Ext (R so, 0, 7), 8) ]
            @ [ { name = "Talk";
                  body =
                    [ Pop (response, so);
                      If (Ext (R so, 7, 1), [ tx (Op (Or, K 0x40, Ext (R crc, 12, 4))); tx (Op (Or, K 0x40, Ext (R crc, 6, 6))); tx (Op (Or, K 0x40, Ext (R crc, 0, 6))) ], []);
                      tx (Ext (R so, 0, 7)); Crc (crc, None, crc_spec, Ext (R so, 0, 7), 8);
                      If (Op (Eq, Ext (R so, 0, 7), K lf), sent sen_sdi @ rearm @ [ Goto "Cmd" ], []); Goto "Talk" ] };
                { name = "Ack"; body = [ On [ (Level break_seen, "Woke") ]; lvl sen_sdi `Low ] } ]
            @ at_blocks "a:at" ([ Put (sen_sdi, tx_word (ch7 (R address)) 10, Some k.t); tx (K cr); tx (K lf) ] @ sent sen_sdi @ rearm @ [ Goto "Cmd" ])
            @ [ { name = "Srq_mark"; body = [ On [ (Level break_seen, "Woke") ]; Abort (`Port sen_sdi); lvl sen_sdi `Low; delay 504_000; Pop (srq, s7); tx (R s7) ] };
                { name = "Srq_talk"; body = [ If (Op (Eq, R s7, K lf), sent sen_sdi @ rearm @ [ Goto "Cmd" ], []); Pop (srq, s7); tx (R s7); Goto "Srq_talk" ] } ] } ])

let all = [ ("recorder", recorder, []); ("sensor", sensor, []) ]
