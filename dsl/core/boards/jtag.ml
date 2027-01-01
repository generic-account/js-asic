(* dsl/fanout/jtag.ml (JTAG TAP host, IEEE 1149.1-2013) in the core.
   Host names: params half_period length run_clocks, FIFOs tdi_bytes /
   tdo_bytes, pins tck tms tdi tdo trst_n, transactions reset scan_ir
   scan_dr run_test; fail codes Bad_length 0, Bad_ir_capture 1, Bad_param 2
   (W5d: half_period past 255, its 8 bits: the bound the schedule check
   is given for TCK's phases and the deadlines from them, Lib.require).

   TMS and TDI are two data ports clocking TCK in turn (Clock_out on both:
   bchip's shared clock; their words never overlap). TCK low max(half, 4),
   high max(half, 5) cycles, sampled at the rise (low 4, not 3: a TAP
   whose TDO follows the fall a cycle later is read a bit late at 3, the
   input path's latency; W10c, the sigrok oracle's gen jtag at half
   periods 0..3); TMS / TDI change at the
   fall (the old t_hold is not kept). A hand-off from one port to the
   other continues the grid: the last word's result is taken at its last
   rise (Lib_clocked.handoff) and the other port's word is put At the next
   fall. Our pauses are in TCK's low phase (the clock rests low), where
   the test logic keeps its state indefinitely (1149.1 4.1.1: TCK may be
   stopped at 0): stretch None. *)
open Jscore
open Core
open Lib
open Lib_clocked

let bad_length = 0 and bad_ir_capture = 1 and bad_param = 2

let host () =
  let tck = pin "tck" and tms = pin "tms" and tdi = pin "tdi" and tdo = pin "tdo" and trst_n = pin "trst_n" in
  proc "jtag_host" [ (tck, `Out); (tms, `Out); (tdi, `Out); (tdo, `In); (trst_n, `Od) ] (fun () ->
      let half_period = param "half_period" 8 and length = param "length" 16 and run_clocks = param "run_clocks" 16 in
      let tdi_bytes = chan ~depth:64 ~to_host:false "tdi_bytes" and tdo_bytes = chan ~depth:64 ~to_host:true "tdo_bytes" in
      let left = result "left" 16 and out_byte = result "out_byte" 8 and in_byte = result "in_byte" 8 in
      let last = result "last" 3 and last_bit = result "last_bit" 1 and last_out = result "last_out" 1 and capture_ok = result "capture_ok" 1 in
      let tl = var "tl" 8 and th = var "th" 8 and hl = var "hl" 8 and t = var "t" 16 and w = var "w" 16 and gap = var "gap" 5 and first = var "first" 1 in
      let clock = clock_out ~stretch:None ~sample:Rise ~t_low:(R tl) ~t_high:(R th) tck in
      let tap = Lib.coder ~idle:Low ~msb:true clock and scan = Lib.coder ~idle:High ~read_from:tdo clock in
      (* every transaction: the clock's phases from half_period, the ports *)
      let setup =
        require half_period ~hi:255 bad_param
        @ [ Set (tl, R half_period); If (R half_period <: K 4, [ Set (tl, K 4) ], []);
          Set (th, R half_period); If (R half_period <: K 5, [ Set (th, K 5) ], []);
          (* a hand-off's high phase as the At's lead: at least 28 cycles
             (the code from the last rise's stamp to the other port's AT
             is 19 ops: at th 5 the AT was 14 cycles late, W5e); TCK
             pauses low that much longer at a fast TCK (stretch None) *)
          Set (hl, R th); If (R th <: K 28, [ Set (hl, K 28) ], []);
          Config (tms, tap); Config (tdi, scan); Config (trst_n, seg_pin ()) ]
      in
      (* a word sent and read back (TDI's reads TDO): its last rise is a hand-off *)
      let xw v n = Word { v; n; drive = true; read = true; check = `No; rep = false; last = true; raw = false; alt = false } in
      let walk ?at v n = Put (tms, xw (K v) (K n), at) in
      (* the transaction's end: the last word's high phase (and 2 cycles:
         the old interpreter's end) *)
      let finish p n = Get (p, w, n) :: wait_change ~t ~b:(R th +: K 2) in
      (* The old interpreter's op time (Proto.Cost) pauses TCK before each
         scan word that follows a read: more low-phase cycles, by path (5
         after a walk, 10 after a byte, 3 more after the capture test, 8
         more into the last bits, 7 after the last bit). Kept so the traces
         compare; TCK may pause any time. The first scan word after the walk
         is put At the fall plus that (the TDI port is idle); a byte puts
         the pause behind itself at once, a TDI segment at the idle level
         (as the old line rests between words), so the next word has the
         pause and the byte's high phase to be put. *)
      let scan_put v n = If (R first, [ Put (tdi, xw v n, Some t); Set (first, K 0) ], [ Put (tdi, xw v n, None) ]) in
      (* the last 1..8 bits, the last bit queued behind them: TMS rises with
         it (in TCK's high phase before it, from idle after the read before;
         or behind the walk); Exit1 -> Update -> Run-Test/Idle put At the
         fall after it *)
      let final_byte =
        [ Set (last, Op (And, Op (Sub, Ext (R left, 0, 3), K 1), K 7));
          Set (last_out, Ext (Op (Shr, R out_byte, R last), 0, 1));
          If
            (R last ==: K 0,
             [ Set (in_byte, K 0); set_level tms `High; scan_put (R last_out) (K 1) ],
             [ scan_put (R out_byte) (R last); Put (tdi, xw (R last_out) (K 1), None); Get (tdi, in_byte, 8);
               Set (in_byte, Op (Shr, R in_byte, Op (Sub, K 8, R last))); set_level tms `High ]);
          Get (tdi, last_bit, 1) ]
        @ handoff ~t ~b:(R hl +: K 7)
        @ [ If (R left ==: R length, [ Set (t, R t +: K 3) ], []); walk ~at:t 0b10 2; Set (in_byte, Op (Or, R in_byte, Op (Shl, R last_bit, R last))) ]
      in
      (* Shift-IR / Shift-DR: bytes LSB first, TDO back; the first byte's
         two bits nearest TDO are the IR capture (7.1.1) *)
      let shift ~pre v n =
        [ Set (left, R length); Pop (tdi_bytes, out_byte); Wait ([ (Room tdo_bytes, None) ], None); walk v n; Get (tms, w, n) ]
        @ handoff ~t ~b:(R hl +: K 5)
        (* the last bits' code before their first word's AT: 30 more (was
           8, the old op time: 19 cycles short at 8 slots, W5e) *)
        @ [ If (Op (Geu, K 8, R left), [ Set (t, R t +: K 30) ], []); Set (first, K 1); Goto (pre ^ "byte") ]
      in
      let byte_loop pre =
        [ { name = pre ^ "byte";
            body =
              [ If
                  ( Op (Ltu, K 8, R left),
                    [ scan_put (R out_byte) (K 8);
                      Set (gap, K 10);
                      If (R left ==: R length, [ Set (gap, K 13) ], []);
                      If (Op (Geu, K 16, R left), [ Set (gap, R gap +: K 8) ], []);
                      Put (tdi, Seg { level = `High; len = R gap }, None);
                      Get (tdi, in_byte, 8) ],
                    final_byte );
                Push (tdo_bytes, R in_byte);
                If (R left ==: R length, [ Set (capture_ok, Ext (R in_byte, 0, 2) ==: K 0b01) ], []);
                If (Op (Ltu, K 8, R left), [ Set (left, R left -: K 8); Pop (tdi_bytes, out_byte); Wait ([ (Room tdo_bytes, None) ], None); Goto (pre ^ "byte") ], []) ] } ]
      in
      [ (* TRST* low 1 us (+ the old drive step), released 1 us, then five
           TMS 1s (Test-Logic-Reset from anywhere, 6.1.1.1) and a 0 *)
        { tr_name = "reset";
          blocks =
            [ { name = "r:go";
                body =
                  setup
                  @ [ Stamp t; Put (trst_n, Seg { level = `Low; len = K 61 }, None); set_level trst_n `Released;
                      Set (t, R t +: K (3 + 61 + 60)); walk ~at:t 0b111110 6 ]
                  @ finish tms 6
                  @ [ End None ] } ] };
        { tr_name = "scan_ir";
          blocks =
            [ { name = "i:go"; body = setup @ [ If (R length <: K 2, [ End (Some bad_length) ], []) ] @ shift ~pre:"i:" 0b1100 4 } ]
            @ byte_loop "i:"
            @ [ { name = "i:end"; body = finish tms 2 @ [ If (R capture_ok ==: K 0, [ End (Some bad_ir_capture) ], []); End None ] } ] };
        { tr_name = "scan_dr";
          blocks =
            [ { name = "d:go"; body = setup @ [ If (R length ==: K 0, [ End (Some bad_length) ], []) ] @ shift ~pre:"d:" 0b100 3 } ]
            @ byte_loop "d:"
            @ [ { name = "d:end"; body = finish tms 2 @ [ End None ] } ] };
        (* Run-Test/Idle: TMS low for run_clocks TCK cycles, in words of
           16 read back, each taken as the next is queued (one result out) *)
        { tr_name = "run_test";
          blocks =
            [ { name = "t:go";
                body =
                  setup
                  @ [ If (R run_clocks ==: K 0, [ End None ], []); Set (left, R run_clocks);
                      If (Op (Ltu, K 16, R left), [ Put (tms, xw (K 0) (K 16), None); Set (left, R left -: K 16) ], [ Put (tms, xw (K 0) (R left), None); Goto "t:last" ]) ] };
              { name = "t:loop";
                body =
                  [ If (Op (Ltu, K 16, R left), [ Put (tms, xw (K 0) (K 16), None); Set (left, R left -: K 16); Get (tms, w, 16); Goto "t:loop" ], []);
                    Put (tms, xw (K 0) (R left), None); Get (tms, w, 16) ] };
              { name = "t:last"; body = finish tms 16 @ [ End None ] } ] } ])
