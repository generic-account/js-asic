(* Held-out set 2: HD44780U LCD controller, 4-bit interface
   (docs/studies/heldout-2-src/hd44780.ml, its spec notes) in the core.
   Host names: params power_wait (24 bits: 2 words) max_polls count,
   result status, FIFOs tokens / data_out, vars bf polls tok rd left, pins
   rs rw e d4..d7, transactions init / write / read_data / read_status;
   fail Busy_timeout 0.

   The bus: DB4's port clocks E (Clock_out, idle low, latched at the
   fall: a cell is E high 15 cycles, then low 17). A read is a lanes word
   (DB5..DB7 its lanes: a cell a nibble, high nibble first). A write
   nibble is DB5..DB7 set by segments (each its own port then, as qspi's
   io2 / io3) and a 1-bit word on DB4 (its own bit), read back so the
   thread knows E's fall is past. GAP (ISA): a lanes port reads but
   cannot send: OUT puts a register's low n bits, the lanes take the
   word's top nibbles (core_lower: "TX lanes words have no ISA form"). *)
open Jscore
open Core
open Lib

let ns n = ((n * 60) + 999) / 1000
let t_gap = ns 270
let t_high = ns 240 and t_low = ns 270

let lcd_controller () =
  let rs = pin "rs" and rw = pin "rw" and e = pin "e" and d4 = pin "d4" and d5 = pin "d5" and d6 = pin "d6" and d7 = pin "d7" in
  proc "lcd_controller" [ (rs, `Out); (rw, `Out); (e, `Out); (d4, `Io); (d5, `Io); (d6, `Io); (d7, `Io) ] (fun () ->
      let power_wait = Lib_async.param32 "power_wait" and max_polls = param "max_polls" 16 and count = param "count" 8 in
      let status = result "status" 8 in
      let tokens = chan ~to_host:false "tokens" and data_out = chan ~to_host:true "data_out" in
      let bf = var "bf" 8 and polls = var "polls" 16 and tok = var "tok" 9 and rd = var "rd" 8 and left = var "left" 8 and t = var "t" 1 and byte = var "byte" 8 and two = var "two" 1 and i = var "i" 3 in
      let clock = Lib_clocked.clock_out ~stretch:None ~sample:Fall ~idle:false ~t_low:(K t_low) ~t_high:(K t_high) e in
      let plain = coder ~idle:Released ~msb:true clock and quad = { (coder ~idle:Released ~msb:true clock) with lanes = [ d5; d6; d7 ] } in
      let seg = Lib_clocked.seg_pin ~idle:Low () and lv = Lib_clocked.set_level and dseg = Lib_clocked.seg_pin ~idle:Released () in
      let configs = [ Config (rs, seg); Config (rw, seg); Config (d5, dseg); Config (d6, dseg); Config (d7, dseg); Config (d4, plain) ] in
      (* a nibble out: bits 3..1 of v on DB7..DB5 (segments), bit 0 the word on DB4 *)
      let nibble_out v = [ Config (d4, plain) ] @ List.map (fun (d, i) -> If (Ext (v, i, 1), [ lv d `High ], [ lv d `Low ])) [ (d7, 3); (d6, 2); (d5, 1) ] @ [ Put (d4, Lib_clocked.xfer_word ~last:true (Ext (v, 0, 1)) 1, None); Get (d4, t, 1) ] in
      (* a byte: its two nibbles, a loop (the high one first) *)
      let send_byte pre v after =
        [ { name = pre; body = [ Set (byte, v); Set (two, K 1) ] };
          { name = pre ^ "_n"; body = nibble_out (Ext (R byte, 4, 4)) @ [ Set (byte, Op (Shl, R byte, K 4)); If (R two, [ Set (two, K 0); Goto (pre ^ "_n") ], []) ] @ after } ]
      in
      let receive r = List.map (fun d -> lv d `Released) [ d7; d6; d5 ] @ [ Config (d4, quad); Put (d4, rx_word ~last:true 8, None); Get (d4, r, 8) ] in
      (* BF / AC until BF = 0; ends with R/W low *)
      let busy_wait pre after =
        [ { name = pre; body = [ Set (polls, R max_polls) ] };
          { name = pre ^ "_poll";
            body =
              [ lv rs `Low; lv rw `High; delay t_gap ] @ receive bf
              @ [ If (Op (Eq, Ext (R bf, 7, 1), K 0), [ Goto (pre ^ "_free") ], []); If (Op (Eq, R polls, K 0), [ End (Some 0) ], []); Set (polls, Op (Sub, R polls, K 1)); Goto (pre ^ "_poll") ] };
          { name = pre ^ "_free"; body = [ lv rw `Low; delay t_gap ] @ after } ]
      in
      let k = Lib_async.clock () and d = Lib_async.var32 "pw" and m = Lib_async.var32 "pw_min" in
      let init =
        let c = Lib_async.code "i:go" in
        (* at least 15 ms *)
        Lib_async.emit c
          (configs @ [ lv rs `Low; lv rw `Low ] @ Lib_async.copy32 d power_wait
          @ Lib_async.set32 m 900_000 @ [ Lib_async.if_lt32 d m (Lib_async.copy32 d m) [] ]
          @ Lib_async.clock_start k @ Lib_async.add32 k d k.c d);
        Lib_async.wait_until c k [] d ~expired:"i:on";
        Lib_async.blocks c
      in
      let instrs = table "instrs" [| 0x28; 0x08; 0x01; 0x06; 0x0C |] in
      [ { tr_name = "init";
          blocks =
            init
            @ [ { name = "i:on"; body = nibble_out (K 0x3) @ [ delay 252_000 ] @ nibble_out (K 0x3) @ [ delay 6600 ] @ nibble_out (K 0x3) @ [ delay 2400 ] @ nibble_out (K 0x2) @ [ Set (i, K 0) ] } ]
            @ busy_wait "i:bw" []
            @ send_byte "i:tx" (Idx (instrs, R i)) [ Set (i, Op (Add, R i, K 1)); If (Op (Ne, R i, K 5), [ Goto "i:bw" ], []); End None ] };
        { tr_name = "write";
          blocks =
            [ { name = "w:go"; body = configs };
              { name = "w:next"; body = [ If (Ev (Data tokens), [], [ End None ]); Pop (tokens, tok) ] } ]
            @ busy_wait "w:bw" ([ If (Ext (R tok, 8, 1), [ lv rs `High ], [ lv rs `Low ]); delay t_gap ] @ [ Goto "w:tx" ]) @ send_byte "w:tx" (Ext (R tok, 0, 8)) [ Goto "w:next" ] };
        { tr_name = "read_data";
          blocks =
            [ { name = "d:go"; body = configs @ [ Set (left, R count) ] }; { name = "d:next"; body = [ If (Op (Eq, R left, K 0), [ End None ], []) ] } ]
            @ busy_wait "d:bw" ([ lv rs `High; lv rw `High; delay t_gap ] @ receive rd @ [ Push (data_out, R rd); Set (left, Op (Sub, R left, K 1)); Goto "d:next" ]) };
        { tr_name = "read_status"; blocks = [ { name = "s:go"; body = configs @ [ lv rs `Low; lv rw `High; delay t_gap ] @ receive status } ] } ])

let all = [ ("lcd_controller", lcd_controller, []) ]
