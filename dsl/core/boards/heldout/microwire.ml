(* Held-out set 2: the Microwire 93C46 controller (x16; docs/studies/
   heldout-2-src/microwire.ml, its spec notes) in the core. Host names:
   params addr count op data with_data poll timeout (20 bits: 2 words),
   var dummy, FIFO words, pins cs sk di do_, transactions read / instr;
   fails 0 No_dummy_zero, 1 Busy_timeout.

   One port: DI under SK (Clock_out, idle low, DI sampled by the EEPROM
   at the rise, DO read at the rise too: read_from do_), 15 + 15 cycles
   (2 MHz). Microwire is static: SK may pause (stretch None). A read queues
   the next 16-bit word one ahead of its Get (the port holds 2 items): no
   pause between words. CS a segment pin. *)
open Jscore
open Core
open Lib

let half = 15

let controller () =
  let cs = pin "cs" and sk = pin "sk" and di = pin "di" and do_ = pin "do_" in
  proc "microwire_controller" [ (cs, `Out); (sk, `Out); (di, `Out); (do_, `In) ] (fun () ->
      let addr = param "addr" 6 and count = param "count" 7 and op = param "op" 8 and data = param "data" 16 in
      let with_data = param "with_data" 1 and poll = param "poll" 1 and timeout = Lib_async.param32 "timeout" in
      let dummy = var "dummy" 1 and w = var "w" 16 and n = var "n" 7 in
      let words = chan ~to_host:true ~depth:64 "words" in
      let mw = Lib_clocked.line ~data_idle:Low ~rx:do_ ~stretch:None ~sample:Rise ~t_low:(K half) ~t_high:(K half) sk in
      let ready = is_high do_ in
      let k = Lib_async.clock () and d = Lib_async.var32 "dl" in
      let init = [ Config (cs, Lib_clocked.seg_pin ~idle:Low ()); Config (di, mw) ] in
      let select = [ Lib_clocked.set_level cs `High; delay 3 (* tCSS 50 ns *) ] in
      (* after the last word's last read (its Get): its high phase, CS low, tCS *)
      let deselect = [ delay half; Lib_clocked.set_level cs `Low; delay half ] in
      let rx ~last = Put (di, rx_word ~last 16, None) in
      let poll_ =
        let c = Lib_async.code "i:poll" in
        Lib_async.emit c (select @ [ delay half (* tSV *) ] @ Lib_async.clock_start k @ Lib_async.add32 k d k.c timeout);
        Lib_async.wait_until c k [ (Level ready, Some "i:ready") ] d ~expired:"i:timeout";
        Lib_async.blocks c
      in
      [ { tr_name = "read";
          blocks =
            [ { name = "r:go";
                body =
                  init @ select
                  @ [ (* 1, 10, A5..A0 *) Put (di, tx_word (Op (Or, K 0x180, R addr)) 9, None); Put (di, rx_word 1, None);
                      If (Op (Eq, R count, K 1), [ rx ~last:true ], [ rx ~last:false ]); Get (di, dummy, 1); Set (n, R count);
                      If (Op (Eq, R n, K 1), [ Goto "r:last" ], []) ] };
              (* n >= 2 words left, one queued: the next queued before its Get *)
              { name = "r:word";
                body =
                  [ If (Op (Eq, R n, K 2), [ rx ~last:true ], [ rx ~last:false ]); Get (di, w, 16); Push (words, R w);
                    Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 1), [ Goto "r:word" ], []) ] };
              { name = "r:last"; body = [ Get (di, w, 16); Push (words, R w) ] @ deselect @ [ If (R dummy, [ End (Some 0) ], []); End None ] } ] };
        { tr_name = "instr";
          blocks =
            [ { name = "i:go";
                body =
                  init @ select
                  @ [ If (R with_data,
                          [ Put (di, tx_word (Op (Or, K 0x100, R op)) 9, None); Put (di, Lib_clocked.xfer_word ~last:true (R data) 16, None); Get (di, w, 16) ],
                          [ Put (di, Lib_clocked.xfer_word ~last:true (Op (Or, K 0x100, R op)) 9, None); Get (di, w, 9) ]) ]
                  @ deselect @ [ If (R poll, [], [ End None ]) ] } ]
            @ poll_
            @ [ { name = "i:ready"; body = [ Lib_clocked.set_level cs `Low; delay half; End None ] };
                { name = "i:timeout"; body = [ Lib_clocked.set_level cs `Low; End (Some 1) ] } ] } ])

let all = [ ("microwire_controller", controller, []) ]
