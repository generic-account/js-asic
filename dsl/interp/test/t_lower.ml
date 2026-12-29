(* r4-lowerfix: the lowering's (compile/barrel_lower.ml, barrel_image.ml)
   defects of docs/reviews/rev-lower.md and rev-arch.md D3, each as a
   small program whose RTL run (e2e) differed from the interpreter's, and
   targeted tests of the round-4 timing switches (once JS_BARREL_*, all
   on and deleted in r4-noflags; their pin timing is outside translation
   validation). In the interpreter these
   check hand-worked values; in the e2e (e2e/interp.ml) the RTL's pins
   and host values are compared with them, a few tests strictly (every
   interval, e2e/interp.ml strict_tests). As in t_paths.ml: what an
   engine issues in cycle n is on the wire in n + 1; it sees the wire of
   n - 2 in n. *)
open Protodsl
open Dut
open Harness
module I = Interp

let ( => ) = Proto.( => )
let place = Proto.place
let ui = Proto.ui and uo = Proto.uo and uio = Proto.uio
let low_ = Some { I.value = false; enable = true }
let high_ = Some { I.value = true; enable = true }

(* an input driven low, high from [r], low from [f] *)
let msb_bits n v = List.init n (fun i -> (v lsr (n - 1 - i)) land 1 = 1)
let pulse_at r f c = if c >= r && c < f then high_ else low_

module P = struct
  open Protodsl.Proto

  let%pin a = input
  let%var e = bits 16 and w = bits 20 and copy = bits 16 and wcopy = bits 20 and e17 = bits 17
  let%to_host log = bits 16
  let%to_host wlog = bits 20
  let%to_host slog = bits 17

  (* elapsed values to the host in 64-cycle units: the RTL's are the
     interpreter's to within its op issue (a few cycles at 1 slot, the
     WAIT's exit and TIME: docs/flow.md section 4, timers); the tests
     place them mid-unit, the defects are off by far more *)
  let q16 x = zero 6 @: x.:[15, 6]
  let q20 x = zero 6 @: x.:[19, 6]

  (* ---- rev-lower 1: ELAPSED_ANCHOR with one var for both waits ---- *)
  let%transaction alias =
    [ hold (cycles 1000); wait (rises a) ~elapsed:e; wait (falls a) ~elapsed:e; push log (q16 e) ]

  let%transaction walias =
    [ hold (cycles 1000); wait (rises a) ~elapsed:w; wait (falls a) ~elapsed:w; push wlog (q20 w) ]

  let%process aliaser = [ alias; walias ]

  (* ---- rev-lower 2: a timeout's elapsed, written before its handler ---- *)
  type tstate = Watch | Late

  let%transaction tmo = [ wait (rises a) ~timeout:(cycles 990) ~elapsed:e ~else_:[ copy := e ]; push log (q16 copy); push log (q16 e) ]

  let%transaction wtmo =
    [ wait (rises a) ~timeout:(cycles 990) ~elapsed:w ~else_:[ wcopy := w ]; push wlog (q20 wcopy); push wlog (q20 w) ]

  (* a handler that jumps: the write before it *)
  let%transaction tmo_jump =
    [ machine Watch (function
        | Watch -> [ wait (rises a) ~timeout:(cycles 660) ~elapsed:e ~else_:[ goto Late ]; push log (of_int ~width:16 1) ]
        | Late -> [ push log (q16 e) ]) ]

  let%transaction wtmo_jump =
    [ machine Watch (function
        | Watch -> [ wait (rises a) ~timeout:(cycles 660) ~elapsed:w ~else_:[ goto Late ]; push wlog (of_int ~width:20 1) ]
        | Late -> [ push wlog (q20 w) ]) ]

  let%process timer = [ tmo; wtmo; tmo_jump; wtmo_jump ]

  (* ---- rev-lower 4: a wide elapsed saturates ---- *)
  let%transaction sat = [ wait (rises a) ~elapsed:e17; push slog e17 ]
  let%process saturator = [ sat ]

  (* ---- rev-lower 3: SELF_ARM on a line we clock ---- *)
  let%pin sck = output and miso = input
  let ctl = line ~rx:miso (Timing.clocked ~sample:Rise sck ~t_low:(cycles 20) ~t_high:(cycles 20))
  let%from_host requests = bits 8 ~depth:4
  let%to_host got = bits 8
  let%var cmd = bits 8 and byte = bits 8

  type rstate = Start | Read

  let%transaction reader =
    [ machine Start (function
        | Start -> [ hold (cycles 10); goto Read ]
        | Read -> [ pop requests ~into:cmd; receive ctl [ field byte ]; push got byte; goto Read ]) ]

  let%process clocked_reader = [ reader ]

  (* ---- rev-lower 5: a pulse line through the line-code table ---- *)
  let%pin t = output and t3 = output
  let%param b1 = bits 1 and b2 = bits 2

  let nrzi_pulses =
    line ~tx:t ~idle:low ~coding:Nrzi (Timing.pulses ~zero:[ (high, cycles 100); (low, cycles 200) ] ~one:[ (high, cycles 200); (low, cycles 100) ] ())

  let three =
    line ~tx:t3 ~idle:low (Timing.pulses ~zero:[ (high, cycles 5000); (low, cycles 10000) ] ~one:[ (high, cycles 10000); (low, cycles 5000) ] ())

  let%transaction nrzi_send = [ send nrzi_pulses [ field b1 ] ]
  let%transaction three_send = [ send three [ field b2 ] ]
  let%process table_sender = [ nrzi_send ]

  (* its own pin: a pin's e2e tolerances come from its slowest line *)
  let%process three_sender = [ three_send ]

  (* ---- rev-arch D3: one process, no channel, no condition entry, two pins ---- *)
  let%pin o = output
  let%param hi_len = bits 16

  let%transaction blink = [ drive o high; hold (cycles_of hi_len); drive o low; hold (cycles 10) ]
  let%process blinker = [ blink ]

  (* ---- round-4 timing switches (strict in the e2e) ---- *)
  let%pin q = output and de = output and tx = output
  let%param n1 = bits 16 and x1 = bits 8 and x2 = bits 8 and x3 = bits 8 and x4 = bits 8
  let%var v1 = bits 16 and v2 = bits 16 and v3 = bits 16 and v4 = bits 16
  let ser = line ~tx ~bit_order:Lsb_first (Timing.period (cycles 20))

  (* HOLD_CHAIN, HOLD_TRIM: holds through drives *)
  let%transaction chain =
    [ drive q high; hold (cycles 300); drive q low; hold (cycles 200); drive q high; hold (cycles 100); drive q low; hold (cycles 400);
      drive q high; hold (cycles 50_000) ]

  (* (the long last holds: no rest in the run, whose DONE's DRVs are late
     by their ops at 1 slot) *)
  let%transaction trim = [ drive q low; hold (cycles 2000); drive q high; hold (cycles 50_000) ]
  let%process holder = [ chain; trim ]

  (* DRIVE_RELEASE: a drive after a send waits for the send's end *)
  let%transaction frame_de = [ drive de high; send ser [ reserved gnd; field x1; reserved vdd ]; drive de low; hold (cycles 10) ]
  let%process de_sender = [ frame_de ]

  (* ELAPSED_ANCHOR: the elapsed from the hold's end, assignments between *)
  let%transaction anchored =
    [ hold (cycles 1000) ]
    @ List.concat (List.init 12 (fun k -> [ v1 := v1 +: of_int ~width:16 (k + 1); v2 := v2 ^: v1; v3 := v3 +: v2; v4 := v4 ^: v3 ]))
    @ [ wait (rises a) ~elapsed:e; push log (zero 4 @: e.:[15, 4]); push log v4 ]

  let%process anchorer = [ anchored ]

  (* WIDE_ELAPSED: a 20-bit elapsed past 2^16 cycles *)
  let%transaction wide = [ wait (rises a) ~elapsed:w; push wlog (q20 w) ]
  let%process wider = [ wide ]

  (* HOIST_ALU, LEAD_FREE: the send's word worked out before its wait *)
  let%transaction hoisted = [ wait (rises a); send ser [ reserved gnd; field ((x1 +: x2) ^: (x3 +: x4) ^: (x1 -: x4)); reserved vdd ] ]
  let%process hoister = [ hoisted ]

  (* a hold after a frame: timed from the frame's end *)
  let%transaction gaps = [ send ser [ reserved gnd; field x1; reserved vdd ]; hold (cycles 150); send ser [ reserved gnd; field x2; reserved vdd ] ]
  let%process gapper = [ gaps ]

  (* NOW_AFTER_FRAME: holds after drives, then a frame: spare slots *)
  let%transaction drive_holds =
    [ drive q high; hold (cycles 300); drive q low; hold (cycles 200); drive q high; hold (cycles 100); send ser [ reserved gnd; field x1; reserved vdd ];
      wait (is a high) (* past the run: no rest, no ADDT behind the frame *) ]

  let%process drive_holder = [ drive_holds ]

  (* the end right after a send: the rest at the send's release *)
  let%transaction rest_end = [ drive q high; send ser [ reserved gnd; field x1; reserved vdd ] ]
  let%process rester = [ rest_end ]

  (* LEAD_READY: a thread's first item a send's start delay (NRZI) *)
  let nser = line ~tx ~coding:Nrzi ~bit_order:Lsb_first (Timing.period (cycles 20))
  let%transaction first = [ send nser [ field x1 ] ]
  let%process leader = [ first ]

  (* SELF_ARM: a target's receive loop, back-to-back bytes *)
  let%pin tsck = input and tmosi = input
  let tline = line ~rx:tmosi (Timing.clocked_by ~min_period:(cycles 80) ~sample:Rise tsck)

  let%transaction target =
    [ machine Start (function
        | Start -> [ hold (cycles 10); goto Read ]
        | Read -> [ receive tline [ field byte ]; push got byte; goto Read ]) ]

  let%process target_reader = [ target ]

  (* a held condition from the transaction's start, work before it (CLR_INLINE's case) *)
  let%transaction steady =
    [ v1 := n1 +: of_int ~width:16 3; v2 := v1 ^: n1; v3 := v2 +: v1; wait (stable (is a high) ~for_:(cycles 600)); drive q high; hold (cycles 10); push log v3 ]

  let%process steadier = [ steady ]

  (* ---- TV F: eth_rx's ~until stream, an odd byte count ---- *)
  let%pin erd = input
  let eml = line ~rx:erd ~coding:Manchester ~bit_order:Lsb_first (Timing.period (cycles 20))
  let elost = stable (is erd high) ~for_:(cycles 40) |: stable (is erd low) ~for_:(cycles 40)
  let%var elen = bits 16 and eok = bits 1
  let%to_host ebytes = bits 8
  let%to_host elog = bits 16

  let%transaction eth_like =
    [ wait elost; wait (~:elost);
      receive eml ~hunt:(of_int ~width:16 0xD555)
        [ crc ~width:32 ~poly:0x04C11DB7 ~init:0xFFFFFFFF ~xor_out:0xFFFFFFFF ~ok:eok [ stream ebytes ~until:elost ~count:elen ] ];
      push elog elen ]

  let%process eth_reader = [ eth_like ]
end

(* ---------------- rev-lower 1: ELAPSED_ANCHOR alias ---------------- *)

(* hold 1000 (S = 0, E = 999); a rises at wire 1300 (seen 1302), falls at
   1840 (seen 1842). The first wait (S = 1000) ends where it sees the rise
   (1302): e = 1302 - 999 = 303; the second (S = 1303) at 1842: 1842 -
   1302 = 540, unit 8 (512..575). The anchored lowering stored the first
   wait's exit TIME in e, then e's own value over it, and the second wait
   took 303 as its start time (RTL: 0x34dc, unit 211; fixed: 499, 502 at
   1800). *)
let el_alias () =
  print_endline "elapsed anchor: two waits, one ~elapsed var (16 and 20 bits)";
  let one tr ch =
    let pa = program "alias" [ place P.aliaser P.[ a => ui 0 ] ] in
    let bn = bench [ pa ] [ ("a", [ (0, ui 0) ]) ] in
    drive bn "a" (pulse_at 1300 1840);
    let c = chip bn 0 in
    I.start c "aliaser" tr;
    run bn 2000;
    check_eq (tr ^ ": done") show_status I.Done (I.status c "aliaser");
    check_eq (tr ^ ": the second wait's elapsed") show_ints [ 540 / 64 ] (drain c "aliaser" ch)
  in
  one "alias" "log";
  one "walias" "wlog"

(* ---------------- rev-lower 2: elapsed on a timeout ---------------- *)

(* a stays low. wait ~timeout:990 (S = 0) times out at 989: elapsed =
   989 - (-1) = 990 (the transaction's start is its base; unit 15,
   960..1023), written before the handler, which copies it. The lowering
   wrote it after the handler (copy 0), or (a handler that jumps) never:
   660 there (unit 10, 640..703). Fixed, the RTL's are about 12 later (its
   TIME after the timeout's exit). *)
let el_timeout () =
  print_endline "elapsed on a timeout: written before the handler (16 and 20 bits, falling through and jumping)";
  let one tr ch want =
    let pa = program "tmo" [ place P.timer P.[ a => ui 0 ] ] in
    let bn = bench [ pa ] [ ("a", [ (0, ui 0) ]) ] in
    drive bn "a" (fun _ -> low_);
    let c = chip bn 0 in
    I.start c "timer" tr;
    run bn 1500;
    check_eq (tr ^ ": done") show_status I.Done (I.status c "timer");
    check_eq (tr ^ ": pushed") show_ints want (drain c "timer" ch)
  in
  one "tmo" "log" [ 990 / 64; 990 / 64 ];
  one "wtmo" "wlog" [ 990 / 64; 990 / 64 ];
  one "tmo_jump" "log" [ 660 / 64 ];
  one "wtmo_jump" "wlog" [ 660 / 64 ]

(* ---------------- rev-lower 4: a wide elapsed saturates ---------------- *)

(* a rises at wire 2^17 + 1000: e17 saturates at 2^17 - 1. (The review's
   case is 24 bits, 2^24 cycles: compile/test checks its clamp code.) *)
let el_saturate () =
  print_endline "elapsed: a 17-bit var saturates";
  let pa = program "sat" [ place P.saturator P.[ a => ui 0 ] ] in
  let bn = bench [ pa ] [ ("a", [ (0, ui 0) ]) ] in
  drive bn "a" (pulse_at ((1 lsl 17) + 1000) max_int);
  let c = chip bn 0 in
  I.start c "saturator" "sat";
  run bn ((1 lsl 17) + 1100);
  check_eq "done" show_status I.Done (I.status c "saturator");
  check_eq "saturated" show_ints [ (1 lsl 17) - 1 ] (drain c "saturator" "slog")

(* ---------------- rev-lower 3: SELF_ARM with our clock ---------------- *)

(* Read pops a request before its receive: with no request the
   interpreter clocks nothing. With clock-out (the data port, on a uio
   pin, drives sck) the self-armed RX item (armed at Read's entry, before
   the POP) clocked bytes on sck while the POP waited. Then a request
   pushed before the start: one byte (8 rises), read as 0xFF. *)
let self_arm_co () =
  print_endline "self-armed receive on a line we clock: no clock while the pop waits";
  let one ~req =
    let pa = program "sarm" [ place P.clocked_reader P.[ sck => uo 0; miso => uio 3 ] ] in
    let bn = bench [ pa ] [ ("sck", [ (0, uo 0) ]); ("miso", [ (0, uio 3) ]) ] in
    drive bn "miso" (fun _ -> high_);
    let c = chip bn 0 in
    if req then ignore (I.push c "clocked_reader" "requests" (bits 8 1));
    I.start c "clocked_reader" "reader";
    run bn 3000;
    (c, bn)
  in
  let _, bn = one ~req:false in
  check_eq "no request: no clock" show_edges [] (edges bn "sck");
  let c, bn = one ~req:true in
  check_eq "a request: one byte's rises" show_int 8 (List.length (List.filter snd (edges bn "sck")));
  check_eq "the byte" show_hexes [ 0xFF ] (drain c "clocked_reader" "got")

(* ---------------- rev-lower 5: the line-code table ---------------- *)

(* NRZI on a pulse line: a 0 changes the level (from idle low: a 1), and
   the symbol is the level's: high 200, low 100. The send's S = 0: the
   rise on the wire at 1, the fall at 201, the release (idle low) after.
   The table's lowering sent it as NRZ: high 100. *)
let table_nrzi () =
  print_endline "line-code table: NRZI on a pulse line";
  let pa = program "tnrzi" [ place P.table_sender P.[ t => uio 1 ] ] in
  let bn = bench [ pa ] [ ("t", [ (0, uio 1) ]) ] in
  let c = chip bn 0 in
  I.write c "table_sender" "b1" (bits 1 0);
  I.start c "table_sender" "nrzi_send";
  run bn 600;
  check_eq "done" show_status I.Done (I.status c "table_sender");
  check_eq "t edges" show_edges [ (1, true); (201, false) ] (edges bn "t")

(* 3 phases of 5000 (one period of 15000, the symbols part in the
   middle). b2 = 0b01 MSB first: 0 (high 5000, low 10000), 1 (high
   10000, low 5000): rises at 1 and 15001, falls at 5001 and 25001. The
   table's lowering kept the period's x16 tick with the raw 5000 in 12
   bits (904): 14464-cycle phases. *)
let table_three () =
  print_endline "line-code table: 3 phases of 5000 cycles";
  let pa = program "tthree" [ place P.three_sender P.[ t3 => uio 2 ] ] in
  let bn = bench [ pa ] [ ("t", [ (0, uio 2) ]) ] in
  let c = chip bn 0 in
  I.write c "three_sender" "b2" (bits 2 0b01);
  I.start c "three_sender" "three_send";
  run bn 31000;
  check_eq "done" show_status I.Done (I.status c "three_sender");
  check_eq "t edges" show_edges [ (1, true); (5001, false); (15001, true); (25001, false) ] (edges bn "t")

(* ---------------- rev-arch D3: shared code, two pins ---------------- *)

(* blinker on uo 0 and on uo 1: each drives its own pin high for hi_len
   (the drive in cycle 1, on the wire at 2; the hold from 2, the low
   drive after it, on the wire hi_len + 1 later); both started at 0 (a
   later host start is late on the RTL by its SPI frames).
   The image shared the code by process name, and the second instance
   drove the first one's pin. *)
let two_placements () =
  print_endline "one process placed on two pins (no channel, no condition entry)";
  let pa = program "twice" [ place P.blinker P.[ o => uo 0 ]; place P.blinker P.[ o => uo 1 ] ] in
  let bn = bench [ pa ] [ ("o0", [ (0, uo 0) ]); ("o1", [ (0, uo 1) ]) ] in
  let c = chip bn 0 in
  let names = List.map (fun (i : Ir.instance) -> i.i_name) pa.instances in
  let i0 = List.nth names 0 and i1 = List.nth names 1 in
  I.write c i0 "hi_len" (bits 16 100);
  I.write c i1 "hi_len" (bits 16 300);
  I.start c i0 "blink";
  I.start c i1 "blink";
  run bn 500;
  check_eq "first done" show_status I.Done (I.status c i0);
  check_eq "second done" show_status I.Done (I.status c i1);
  check_eq "uo 0" show_edges [ (2, true); (103, false) ] (edges bn "o0");
  check_eq "uo 1" show_edges [ (2, true); (303, false) ] (edges bn "o1")

(* ---------------- round-4 timing switches ----------------

   Each is in the e2e's strict set (e2e/interp.ml strict_ks): every pin
   change within k cycles of the interpreter's, absolute (from cycle 0,
   the board's ready cycle) and each interval, not only inside frames.
   Measured on the RTL (variant C), each switch on and off (before
   r4-noflags deleted the switches: JS_BARREL_<name>=0,
   JS_IMAGE_CLR_INLINE=0):
   | switch          | test                 | on        | off                    |
   | HOLD_CHAIN      | flag_holds           | pass (10) | fail: +19..22 a step   |
   | HOLD_TRIM       | flag_holds           | pass      | fail: +18 a step, +14  |
   | DRIVE_RELEASE   | flag_drive_release,  | pass (20) | fail: de, rest -184    |
   |                 | flag_rest_after_send |           |                        |
   | ELAPSED_ANCHOR  | flag_anchor          | pass      | fail: unit 30 for 37   |
   | WIDE_ELAPSED    | flag_wide            | pass      | fail: wrapped at 2^16  |
   | HOIST_ALU       | flag_hoist           | pass (10) | fail: frame +19        |
   | NOW_AFTER_FRAME | flag_now_after_frame | pass (4)  | fail: 1 slot, +7 hold  |
   | LEAD_READY      | flag_lead            | pass      | pass: no AT reached    |
   | SELF_ARM        | flag_self_arm        | pass      | pass: not told apart   |
   | CLR_INLINE      | flag_stable_start    | fail -13  | fail -13: no CALL here |
   Defects with no switch: flag_hold_after_frame (a hold after a send
   counted from its ADDT, issued as the frame's last item is queued: 150
   cycles early after a 200-cycle frame) passes since r4-h3e1 (the hold
   waits for the send's port); flag_stable_start (a stable from a
   transaction's start: its end 13 cycles early in the RTL; after the
   dsl-v4 959c875 merge 11 late) still fails and stays as the defect's test. *)

(* Seven copies on the seven uo pins: the image's 8 slots are one each
   (one spare: the first gets 2), where a hold's ops cost the most (8
   cycles an op). chain: the
   first drive on the wire at 2; each next one its hold's n + 1 after the
   one before (the drive's own cycle): 303v 504^ 605v 1006^. trim: low
   (from rest low: no change), high at 2003. Both then hold past the
   run. *)
let eight = [ uo 0; uo 1; uo 2; uo 3; uo 4; uo 5; uo 6 ]

(* r4-fit: a test of N threads is defined on the chip it runs on: as many
   as the package has (Proto.Barrel.threads, and each thread's pins within
   Proto.Barrel.ports), at most N. On the default chip it is the test as
   written; on package C (4 threads, 6 ports) it is the same test on
   fewer copies, which this says, not a silent shrink: the copies are
   independent, so what each checks is the same, only fewer slots are
   taken by the others *)
let on_chip ~pins_each l =
  let n = min Proto.Barrel.threads (Proto.Barrel.ports / pins_each) in
  if List.length l > n then
    Printf.printf "  (on this chip: %d of the test's %d copies: %d threads, %d ports)\n" n (List.length l) Proto.Barrel.threads Proto.Barrel.ports;
  List.filteri (fun i _ -> i < n) l

(* a program of more instances than the engine chip's 2: checked for the
   barrel target (8 threads) *)
let barrel_program name insts =
  let t = !Proto.target in
  Proto.target := Proto.Barrel { sram_words = Proto.default_sram_words };
  Fun.protect ~finally:(fun () -> Proto.target := t) (fun () -> program name insts)

let flag_holds () =
  print_endline "hold chain and trim: holds through drives, 7 threads of 1 slot";
  let eight = on_chip ~pins_each:1 eight in
  let one tr want =
    let pa = barrel_program ("holds_" ^ tr) (List.map (fun x -> place P.holder P.[ q => x ]) eight) in
    let bn = bench [ pa ] (List.mapi (fun k x -> (Printf.sprintf "q%d" k, [ (0, x) ])) eight) in
    let c = chip bn 0 in
    let names = List.map (fun (i : Ir.instance) -> i.i_name) pa.instances in
    List.iter (fun n -> I.start c n tr) names;
    run bn 2100;
    List.iteri
      (fun k n ->
        check_eq (Printf.sprintf "%s %d: in its last hold" tr k) show_status I.Busy (I.status c n);
        check_eq (Printf.sprintf "%s %d: q" tr k) show_edges want (edges bn (Printf.sprintf "q%d" k)))
      names
  in
  one "chain" [ (2, true); (303, false); (504, true); (605, false); (1006, true) ];
  one "trim" [ (2003, true) ]

(* de high at 2; the frame from S = 1: start bit low at wire 2, x1 = 0x55
   LSB first, a stop bit, 20 cycles each, released (idle high) after; de
   low where the send ends (its release), the interpreter's drive *)
let flag_drive_release () =
  print_endline "drive release: a drive after a send waits for its end";
  let pa = program "de" [ place P.de_sender P.[ de => uo 3; tx => uo 4 ] ] in
  let bn = bench [ pa ] [ ("de", [ (0, uo 3) ]); ("tx", [ (0, uo 4) ]) ] in
  let c = chip bn 0 in
  I.write c "de_sender" "x1" (bits 8 0x55);
  I.start c "de_sender" "frame_de";
  run bn 400;
  check_eq "done" show_status I.Done (I.status c "de_sender");
  let de = edges bn "de" and tx = edges bn "tx" in
  check_eq "de up, then down after the frame's last change" show_int 2 (List.length de);
  check "de down after the frame" (match (List.rev de, List.rev tx) with (dd, _) :: _, (tl, _) :: _ -> dd > tl | _ -> false)

(* hold 1000, then 48 assignments (they cost the interpreter nothing),
   the wait from the hold's end: a rises at wire 1600, seen 1602: 603,
   unit 37 (592..607) *)
let flag_anchor () =
  print_endline "elapsed anchor: from the hold's end, assignments between";
  let pa = program "anchor" [ place P.anchorer P.[ a => ui 0 ] ] in
  let bn = bench [ pa ] [ ("a", [ (0, ui 0) ]) ] in
  drive bn "a" (pulse_at 1600 max_int);
  let c = chip bn 0 in
  I.start c "anchorer" "anchored";
  run bn 2000;
  check_eq "done" show_status I.Done (I.status c "anchorer");
  match drain c "anchorer" "log" with
  | [ e; _ ] -> check_eq "elapsed, 16-cycle units" show_int (603 / 16) e
  | l -> check_eq "two words" show_ints [ 0; 0 ] l

(* a rises at wire 100000 (seen 100002): w = 100003, unit 1562 *)
let flag_wide () =
  print_endline "wide elapsed: 20 bits past 2^16 cycles";
  let pa = program "wide" [ place P.wider P.[ a => ui 0 ] ] in
  let bn = bench [ pa ] [ ("a", [ (0, ui 0) ]) ] in
  drive bn "a" (pulse_at 100_000 max_int);
  let c = chip bn 0 in
  I.start c "wider" "wide";
  run bn 100_100;
  check_eq "done" show_status I.Done (I.status c "wider");
  check_eq "elapsed, 64-cycle units" show_ints [ 100_003 / 64 ] (drain c "wider" "wlog")

(* a rises at wire 300 (seen 302); the frame's start bit low on the wire
   from 305 *)
let flag_hoist () =
  print_endline "setup hoist: a send's word worked out before its wait";
  let pa = program "hoist" [ place P.hoister P.[ a => ui 0; tx => uo 4 ] ] in
  let bn = bench [ pa ] [ ("a", [ (0, ui 0) ]); ("tx", [ (0, uo 4) ]) ] in
  drive bn "a" (pulse_at 300 max_int);
  let c = chip bn 0 in
  List.iteri (fun i v -> I.write c "hoister" (Printf.sprintf "x%d" (i + 1)) (bits 8 v)) [ 0x12; 0x34; 0x56; 0x78 ];
  I.start c "hoister" "hoisted";
  run bn 600;
  check_eq "done" show_status I.Done (I.status c "hoister");
  (* (0x12 + 0x34) ^ (0x56 + 0x78) ^ (0x12 - 0x78) = 0x46 ^ 0xce ^ 0x9a = 0x12 *)
  let v = 0x12 in
  let bitsl = false :: List.init 8 (fun i -> (v lsr i) land 1 = 1) @ [ true ] in
  let _, want = List.fold_left (fun (lv, acc) (k, b) -> if b <> lv then (b, (305 + (20 * k), b) :: acc) else (lv, acc)) (true, []) (List.mapi (fun k b -> (k, b)) bitsl) in
  check_eq "tx" show_edges (List.rev want) (edges bn "tx")

(* two frames, 150 cycles between the first's end and the second's start:
   x1 = 0x0F LSB first from 1 (start 1v, ones 21^, zeros 101v, stop 181^,
   its end at 201), the second from 351 (x2 = 0xF0: 351v, ones 451^) *)
let flag_hold_after_frame () =
  print_endline "a hold after a frame";
  let pa = program "gaps" [ place P.gapper P.[ tx => uo 4 ] ] in
  let bn = bench [ pa ] [ ("tx", [ (0, uo 4) ]) ] in
  let c = chip bn 0 in
  I.write c "gapper" "x1" (bits 8 0x0F);
  I.write c "gapper" "x2" (bits 8 0xF0);
  I.start c "gapper" "gaps";
  run bn 700;
  check_eq "done" show_status I.Done (I.status c "gapper");
  check_eq "tx" show_edges [ (1, false); (21, true); (101, false); (181, true); (351, false); (451, true) ] (edges bn "tx")

(* q: 2^ 303v 504^ (each hold n + 1 after the drive before it); the
   frame's start bit on tx at 604 (x1 = 0x0F: ones at 624, zeros 704,
   stop 784); then a wait past the run (a stays low). With the switch
   the thread gets the spare slots (no ADDT behind a frame); without it
   1 slot. *)
let flag_now_after_frame () =
  print_endline "holds after drives, then a frame: spare slots";
  let pa = program "nowaf" [ place P.drive_holder P.[ q => uo 2; tx => uo 4; a => ui 0 ] ] in
  let bn = bench [ pa ] [ ("q", [ (0, uo 2) ]); ("tx", [ (0, uo 4) ]); ("a", [ (0, ui 0) ]) ] in
  drive bn "a" (fun _ -> low_);
  let c = chip bn 0 in
  I.write c "drive_holder" "x1" (bits 8 0x0F);
  I.start c "drive_holder" "drive_holds";
  run bn 1000;
  check_eq "in its last wait" show_status I.Busy (I.status c "drive_holder");
  check_eq "q" show_edges [ (2, true); (303, false); (504, true) ] (edges bn "q");
  check_eq "tx" show_edges [ (604, false); (624, true); (704, false); (784, true) ] (edges bn "tx")

(* q high at 2, the frame from 2 (x1 = 0x0F: start 2v, ones 22^, zeros
   102v, stop 182^), its release at 202: the end rests q there *)
let flag_rest_after_send () =
  print_endline "the transaction's end right after a send: the rest at its release";
  let pa = program "rest" [ place P.rester P.[ q => uo 2; tx => uo 4 ] ] in
  let bn = bench [ pa ] [ ("q", [ (0, uo 2) ]); ("tx", [ (0, uo 4) ]) ] in
  let c = chip bn 0 in
  I.write c "rester" "x1" (bits 8 0x0F);
  I.start c "rester" "rest_end";
  run bn 400;
  check_eq "done" show_status I.Done (I.status c "rester");
  check_eq "q" show_edges [ (2, true); (202, false) ] (edges bn "q");
  check_eq "tx" show_edges [ (2, false); (22, true); (102, false); (182, true) ] (edges bn "tx")

(* the first item an NRZI send: x1 = 0x00 LSB first, each 0 a change:
   from idle (high) the wire changes every 20 cycles from 1 (the RTL's
   send starts on a delay, ADDT now+d, AT: the image declares the thread
   ready at T) *)
let flag_lead () =
  print_endline "a thread's first item at its ready cycle";
  let pa = program "lead" [ place P.leader P.[ tx => uo 4 ] ] in
  let bn = bench [ pa ] [ ("tx", [ (0, uo 4) ]) ] in
  let c = chip bn 0 in
  I.write c "leader" "x1" (bits 8 0x00);
  I.start c "leader" "first";
  run bn 400;
  check_eq "done" show_status I.Done (I.status c "leader");
  check_eq "tx" show_edges (List.init 8 (fun k -> (1 + (20 * k), k mod 2 = 1))) (edges bn "tx")

(* a peer clocks three bytes back to back (sck period 80: falls at 40 +
   80k, rises 80k + 80, data changed on the falls): 0xA5 0x3C 0xF0 MSB
   first from cycle 200; four copies (sck on ui k, mosi on uio k: each
   its own ports), 2 slots each (the slot table's 8, no spares) *)
let flag_self_arm () =
  print_endline "self-armed target receive: back-to-back bytes, 4 threads of 2 slots";
  let ks = on_chip ~pins_each:2 (List.init 4 Fun.id) in
  let pa = barrel_program "tgt" (List.map (fun k -> place P.target_reader P.[ tsck => ui k; tmosi => uio k ]) ks) in
  let bn = bench [ pa ] [ ("sck", List.map (fun k -> (0, ui k)) ks); ("mosi", List.map (fun k -> (0, uio k)) ks) ] in
  let bytes = [ 0xA5; 0x3C; 0xF0 ] in
  let bitv = List.concat_map (msb_bits 8) bytes in
  let n = List.length bitv in
  let t0 = 200 in
  drive bn "sck" (fun c -> if c < t0 || c >= t0 + (80 * n) then high_ else if (c - t0) mod 80 < 40 then low_ else high_);
  drive bn "mosi" (fun c -> let k = (c - t0) / 80 in if c < t0 || k >= n then high_ else if List.nth bitv k then high_ else low_);
  let c = chip bn 0 in
  let names = List.map (fun (i : Ir.instance) -> i.i_name) pa.instances in
  List.iter (fun nm -> I.start c nm "target") names;
  run bn (t0 + (80 * n) + 200);
  List.iteri (fun k nm -> check_eq (Printf.sprintf "%d: bytes" k) show_hexes bytes (drain c nm "got")) names

(* a high from 0: the stable from the transaction's start (the
   assignments cost it 3), 600 cycles; q high at 603, rest at 614 *)
let flag_stable_start () =
  print_endline "a held condition from the start, work before it";
  let pa = program "clr" [ place P.steadier P.[ a => ui 0; q => uo 2 ] ] in
  let bn = bench [ pa ] [ ("a", [ (0, ui 0) ]); ("q", [ (0, uo 2) ]) ] in
  drive bn "a" (fun _ -> high_);
  let c = chip bn 0 in
  I.write c "steadier" "n1" (bits 16 5);
  I.start c "steadier" "steady";
  run bn 900;
  check_eq "done" show_status I.Done (I.status c "steadier");
  check_eq "q" show_edges [ (603, true); (614, false) ] (edges bn "q")

(* ---------------- TV F: an ~until stream of an odd byte count ---------------- *)

(* eth10's receive, small: a Manchester line of 20 cycles a bit (1 = low
   then high), a preamble of 7 x 0x55 and the SFD 0xD5 (hunted), then 5
   bytes LSB first and the line left at its level: carrier lost 40 cycles
   on. The DSL tests ~until after every byte: 5 bytes, count 5. TV
   (r4-tv, F) found the stream lowered 2 bytes a pass (IN 16, PUSH2).
   The e2e confirms it: the RTL pushes 4 bytes and count 4 (the odd last
   byte is in the 16-bit word STOP drops). Open: the port has no read of
   a partial word, and after a 16-bit hunt the port's word is 16 bits
   (Barrel_model.unpaired_channels, the hunt exemption); the transaction
   starts on a line already quiet (wait elost first: a stable counts from
   the transaction's start). *)
let until_odd () =
  print_endline "an ~until stream on a Manchester line: 5 bytes (odd)";
  let pa = program "until_odd" [ place P.eth_reader P.[ erd => ui 0 ] ] in
  let bn = bench [ pa ] [ ("rd", [ (0, ui 0) ]) ] in
  let data = [ 0x11; 0x22; 0x33; 0x44; 0x55 ] in
  let bitl = List.concat_map (fun v -> List.init 8 (fun i -> (v lsr i) land 1 = 1)) (List.init 7 (fun _ -> 0x55) @ [ 0xD5 ] @ data) in
  let n = List.length bitl and t0 = 200 in
  let last = List.nth bitl (n - 1) in
  drive bn "rd" (fun c ->
      if c < t0 then high_
      else
        let k = (c - t0) / 20 in
        if k >= n then (if last then high_ else low_)
        else
          let b = List.nth bitl k in
          if (c - t0) mod 20 >= 10 = b then high_ else low_);
  let c = chip bn 0 in
  I.start c "eth_reader" "eth_like";
  run bn (t0 + (20 * n) + 300);
  check_eq "done" show_status I.Done (I.status c "eth_reader");
  check_eq "bytes" show_hexes data (drain c "eth_reader" "ebytes");
  check_eq "count" show_ints [ 5 ] (drain c "eth_reader" "elog")

(* TV bug B2 (r4-tv docs/verification.md): i2c_node's read_register loses
   arbitration on the R/W bit of the repeated-start address (it sends 1,
   another controller 0: that one writes). The bench is the winner and the
   target: it pulls SDA low in the ACK slots of the first address and the
   register byte and in the 8th bit after Sr, then (once SCL is released)
   clocks the ACK slot and sends STOP. The DSL: the loser releases SCL
   after the byte, serves the winner from Address_ack with the 7 bits read
   (0x18, not ours: no ACK, Idle), and at the STOP fails with
   Arbitration_lost (2). The lowering has a second handler for a loss in
   the region's second word (r4-B, a63921a: arb_split), which r4-tv's
   lowering lacked; the e2e of this (and of every i2c test, already in
   the dsl-v4 baseline) departs earlier, at the Sr (SCL), so it does not
   reach the loss. *)
let arb_rw () =
  print_endline "i2c: arbitration lost on the R/W bit of the repeated-start address";
  let pa = program "arb_rw" [ place I2c.i2c_node I2c.[ sda => uio 0; scl => uio 1 ] ] in
  let bn = bench [ pa ] [ ("sda", [ (0, uio 0) ]); ("scl", [ (0, uio 1) ]) ] in
  let c = chip bn 0 in
  I.write c "i2c_node" "device" (bits 7 0x18);
  I.write c "i2c_node" "register" (bits 8 0x02);
  I.write c "i2c_node" "my_addr" (bits 7 0x50);
  let falls () = List.filter (fun (_, v) -> not v) (edges bn "scl") in
  let nth_fall k = match List.nth_opt (falls ()) (k - 1) with Some (t, _) -> Some t | None -> None in
  (* low from 5 cycles after fall k to 5 after fall k + 1 *)
  let low_after k cy = match (nth_fall k, nth_fall (k + 1)) with Some a, b -> cy >= a + 5 && (match b with Some b -> cy < b + 5 | None -> true) | _ -> false in
  (* from F, the 28th fall (the R/W bit's end): the winner holds SCL low
     200 cycles, clocks the ACK slot (high 100), holds it low 100 and lets
     it go; its target ACKs (SDA low from F + 50) and SDA rises at F + 500
     with SCL high: STOP *)
  let fixed = ref None in
  let f28 () = match !fixed with Some f -> Some f | None -> (fixed := nth_fall 28; !fixed) in
  let in_ a b cy = match f28 () with Some f -> cy >= f + a && cy < f + b | None -> false in
  drive bn "scl" (fun cy -> if in_ 0 200 cy || in_ 300 400 cy then low_ else None);
  drive bn "sda" (fun cy -> if low_after 9 cy || low_after 18 cy || low_after 27 cy || in_ 50 500 cy then low_ else None);
  I.start c "i2c_node" "read_register";
  run_until ~limit:20_000 bn (fun () -> I.status c "i2c_node" <> I.Busy);
  run bn 500;
  let f = Option.get (f28 ()) in
  check_eq "F" show_int 4277 f;
  check_eq "status: Arbitration_lost" show_status (I.Failed 2) (I.status c "i2c_node");
  check_eq "after F: the winner's SCL" show_edges [ (f + 200, true); (f + 300, false); (f + 400, true) ] (List.filter (fun (t, _) -> t > f) (edges bn "scl"));
  check_eq "after F: SDA" show_edges [ (f + 5, true); (f + 50, false); (f + 500, true) ] (List.filter (fun (t, _) -> t > f) (edges bn "sda"))

let tests =
  [ ("el_alias", el_alias); ("el_timeout", el_timeout); ("el_saturate", el_saturate); ("self_arm_co", self_arm_co);
    ("table_nrzi", table_nrzi); ("table_three", table_three); ("two_placements", two_placements); ("until_odd", until_odd); ("arb_rw", arb_rw);
    ("flag_holds", flag_holds); ("flag_drive_release", flag_drive_release); ("flag_anchor", flag_anchor); ("flag_wide", flag_wide);
    ("flag_hoist", flag_hoist); ("flag_hold_after_frame", flag_hold_after_frame); ("flag_now_after_frame", flag_now_after_frame);
    ("flag_rest_after_send", flag_rest_after_send); ("flag_lead", flag_lead);
    ("flag_self_arm", flag_self_arm); ("flag_stable_start", flag_stable_start) ]
