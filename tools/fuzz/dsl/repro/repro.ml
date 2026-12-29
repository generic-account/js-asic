(* The DSL fuzzer's findings (tools/fuzz/dsl), each as the smallest
   program that shows it, run as the fuzzer runs a program (Runner: the
   checker, the compiler and image, the interpreter against the barrel
   chip's RTL on the loopback bench). With a case name: that case only;
   DRY=1: the checker and compiler only; LIST=1: the compiler's listing
   of each first (as jsc -words). REPRO_OUT=dir: both traces of
   each (default _build/fuzz-repro). Prints each case's outcome and what
   the interpreter (the reference) expects. *)
open Fuzz_dsl_lib
open Ast

let () = Protodsl.Proto.target := Protodsl.Proto.Barrel { sram_words = Protodsl.Proto.default_sram_words }
let host = { writes = [ ("p", 0xa5); ("q", 0x1234) ]; pushes = [] }
let l0 ?(lsb = false) ?(period = 100) () = { lname = "l0"; tx = Some "o0"; rx = None; period; lsb; coding = `Nrz; clk = None }
let single ?lsb ?period body = { procs = [ { pname = "pa"; body } ]; lines = [ l0 ?lsb ?period () ]; host }

(* pa sends [sframe] after a hold of 50; pb runs [rbody] (l1: the loopback ui0) *)
let pair ?(lsb = false) ?(period = 40) sframe rbody =
  let l0 = l0 ~lsb ~period () in
  let l1 = { l0 with lname = "l1"; tx = None; rx = Some "i0" } in
  { procs = [ { pname = "pa"; body = [ Hold 50; Send ("l0", sframe); Hold 200 ] }; { pname = "pb"; body = rbody } ]; lines = [ l0; l1 ]; host }

let crc ?(init = 0) ?(cw = 8) ?(poly = 7) ?ok over = Crc { cw; poly; init; ok; over }
let wait_fall = Wait (Falls "i0", Some (5000, [ Fail 2 ]))
let push x = Push ("rout", Ures (R x, 16))

(* name, what the reference does, the program *)
let cases =
  [ ( "hold_after_send",
      "o1 rises at 1902 (the 16-bit frame ends at 1601, then the hold of 300); the RTL raises it at 321",
      single [ Send ("l0", [ Field ("r", None) ]); Hold 300; Drive ("o1", Hi); Hold 100 ] );
    ( "hold_between_sends",
      "uo0 released (high) at 1601, the second frame from 1631; the RTL keeps it low and sends the second frame at 1601",
      single [ Send ("l0", [ Field ("r", None) ]); Hold 30; Send ("l0", [ Reserved (K (7, 0)) ]) ] );
    ( "rx_first_bit_alone",
      "pb pushes 0xa5 and ends; on the RTL ui0's port overruns (cycle 129) and pb never ends",
      pair [ Reserved (K (1, 0)); Field ("p", None) ] [ wait_fall; Receive ("l1", [ Reserved (K (1, 0)); Field ("ra", None) ]); push "ra" ] );
    ( "crc_lsb_send",
      "the CRC-8 of 0xa5 (0x72) x^7 first: 0,1,1,1,0,0,1,0; the RTL sends 0,1,0,0,1,1,1,0 (x^0 first)",
      single ~lsb:true ~period:20 [ Send ("l0", [ crc [ Field ("p", None) ] ]) ] );
    ( "crc_lsb_init",
      "a non-palindromic init on an Lsb_first line (init 1): the RTL's CRC differs again",
      single ~lsb:true ~period:20 [ Send ("l0", [ crc ~init:1 [ Field ("p", None) ] ]) ] );
    ( "crc_lsb_receive",
      "pb pushes 0xa5 then ok = 1; the RTL's receiver pushes ok = 0 (a correct CRC refused)",
      pair ~lsb:true
        [ Reserved (K (2, 2)); crc [ Field ("p", None) ] ]
        [ wait_fall; Receive ("l1", [ Reserved (K (2, 2)); crc ~ok:"rk" [ Field ("ra", None) ] ]); push "ra"; push "rk" ] );
    ( "crc_over_constant",
      "the CRC-8 of 7 bits 0000101: the RTL sends the CRC of no bits (init 0: 0x00)",
      single ~period:20 [ Send ("l0", [ crc [ Reserved (K (7, 5)) ] ]) ] );
    ( "parity_over_constant",
      "even parity of 001 is 1, sent after the 3 bits; the RTL sends 0 (parity of nothing)",
      single ~period:20 [ Send ("l0", [ crc ~cw:1 ~poly:1 [ Reserved (K (3, 1)) ] ]) ] );
    ( "wait_channel_or_pin",
      "checker accepts; the compiler refuses (a WAIT has 2 sources)",
      single [ Wait (Op2 ("|:", Has_data "inq", Is ("i1", true)), Some (100, [])); Push ("out", K (16, 1)) ] );
    ( "negated_has_data", "checker refuses (a channel term under ~:)", single [ Wait (Not (Has_data "inq"), Some (100, [])); Push ("out", K (16, 1)) ] );
    ( "stuffed_after_parity",
      "checker accepts (P = 64); the image refuses: slots > 8",
      { (single ~period:64 [ Send ("l0", [ Reserved (K (3, 0)); crc ~cw:1 ~poly:1 [ Field ("g", None) ]; Stuffed { after = 3; selse = None; sover = [ Field ("b", None) ] } ]) ])
        with host } );
    ( "negated_edge",
      "~: rises i1 is true at once (i1 is still): pa pushes 1; the RTL waits on the rise's sticky flag and never ends",
      single [ Wait (Not (Rises "i1"), None); Push ("out", K (16, 1)) ] );
    ( "negated_edge_timeout",
      "pushes 1 at once; the RTL times out and pushes 2",
      single [ Wait (Not (Falls "i1"), Some (50, [ Push ("out", K (16, 2)) ])); Push ("out", K (16, 1)) ] );
    ( "chars_msb_order",
      "on an Msb_first line each character goes bit 7 first (0x12 0x34); the RTL sends each LSB first (0x48 0x2c on the wire)",
      single ~period:20 [ Send ("l0", [ Chars { parity = None; stop = 2; cok = None; celse = None; cover = [ Field ("q", None) ] } ]) ] );
    ( "chars_nrzi",
      "Nrzi line: start, data and stop bits NRZI-coded; the RTL sends plain NRZ characters",
      { (single ~lsb:true ~period:20 [ Send ("l0", [ Chars { parity = None; stop = 2; cok = None; celse = None; cover = [ Field ("p", None) ] } ]) ]) with
        lines = [ { (l0 ~lsb:true ~period:20 ()) with coding = `Nrzi } ] } );
    ( "nrzi_after_1bit",
      "Nrzi, d = 0: 5 zeros, 5 toggles; the RTL's second word starts from a stale level (first bit 40 long, 4 toggles)",
      { (single ~lsb:true ~period:20 [ Send ("l0", [ Field ("d", Some 1); Field ("d", None) ]) ]) with
        lines = [ { (l0 ~lsb:true ~period:20 ()) with coding = `Nrzi } ] } );
    ( "s99_nrzi_1bit_send",
      "Nrzi, g = d = 0: two sends (1 bit, 4 bits), 5 toggles 20 apart; the RTL's second send starts from a stale level (4 toggles)",
      { (single ~period:20 [ Send ("l0", [ Field ("g", None) ]); Send ("l0", [ Field ("d", None) ]) ]) with
        lines = [ { (l0 ~period:20 ()) with coding = `Nrzi } ] } );
    ( "s64_nrzi_stuffed",
      "Lsb, Nrzi, b = 0, stuffed after 4: toggles at 1, 21, 41, 61, the stuffed bit, then 101 .. 161; the RTL sends during the pre-run",
      { (single ~lsb:true ~period:20 [ Send ("l0", [ Stuffed { after = 4; selse = None; sover = [ Field ("b", None) ] } ]) ]) with
        lines = [ { (l0 ~lsb:true ~period:20 ()) with coding = `Nrzi } ] } );
    ( "s64_stuffed_after_hold",
      "Lsb, Nrzi, period 240: hold 20, then s1_64's second send (stuffed ~after:5 [g], stuffed ~after:4 [b], reserved 6'h16): its first change at 21; the RTL's at 1237 (the stuffed words' lead after a hold, as s147; without the hold it passes)",
      { (single ~lsb:true ~period:240
           [ Hold 20; Send ("l0", [ Stuffed { after = 5; selse = None; sover = [ Field ("g", None) ] }; Stuffed { after = 4; selse = None; sover = [ Field ("b", None) ] }; Reserved (K (6, 0x16)) ]) ]) with
        lines = [ { (l0 ~lsb:true ~period:240 ()) with coding = `Nrzi } ] } );
    ( "s108_rx_then_slow_send",
      "receive 8 bits on ui1 (period 20, idle line), then send 8 zero bits at period 240: no fault; the RTL's ui1 port overruns",
      { (single [ Receive ("l2", [ Field ("b", None) ]); Send ("l0", [ Reserved (K (8, 0)) ]) ]) with
        lines = [ { (l0 ~lsb:true ~period:240 ()) with lname = "l0" }; { (l0 ~period:20 ()) with lname = "l2"; tx = None; rx = Some "i1" } ] } );
    ( "s147_stuffed_after_wait",
      "a wait (timeout 1), then a stuffed send of b = 0 (after 4): its first bit at 2; the RTL's at 403 (the first word's 8 bits through the subroutine first)",
      { (single ~period:20 [ Wait (Falls "i1", Some (1, [])); Send ("l0", [ Stuffed { after = 4; selse = None; sover = [ Field ("b", None) ] } ]) ]) with
        procs = [ { pname = "pa"; body = [ Wait (Falls "i1", Some (1, [])); Send ("l0", [ Stuffed { after = 4; selse = None; sover = [ Field ("b", None) ] } ]) ] }; { pname = "pb"; body = [] } ] } );
    ( "s173_hold_after_clocked_send",
      "our clock (10/10): send b, hold 154, again: the second frame from 316 (the release at 161, then 154); the RTL's from 193 (the hold from the send's OUT)",
      { (single [ Send ("l0", [ Field ("b", None) ]); Hold 154; Send ("l0", [ Field ("b", None) ]) ]) with
        lines = [ { (l0 ~lsb:true ~period:20 ()) with clk = Some ("o2", false) } ] } );
    ( "has_data_only_push",
      "inq only tested (has_data), the host pushes 2 words: pa pushes 1 at once (the harness crashed: no FIFO inq in the interpreter)",
      { (single [ Wait (Has_data "inq", Some (20, [ Push ("out", K (16, 2)) ])); Push ("out", K (16, 1)) ]) with host = { host with pushes = [ ("inq", [ 1; 2 ]) ] } } );
    ( "s99_nrzi_after_timeout",
      "Nrzi: send a, a wait that times out at once (timeout 1), send d fresh: its first bit 1 after the release (interval 21); the RTL's 25 later (the first word coded after the wait)",
      { (single ~period:20 [ Send ("l0", [ Field ("a", None) ]); Wait (Is ("io", false), Some (1, [])); Send ("l0", [ Field ("d", None) ]) ]) with
        lines = [ { (l0 ~period:20 ()) with coding = `Nrzi } ] } );
    (* r4-fuzz3: seeds 11 and 12 (docs/reviews/fuzz.md F1-F7, F11) *)
    ( "f1_manchester_skip",
      "Manchester, a skip of 1 bit then d = 0: idle high to 21, then 4 zeros (high, low halves) from 21; the RTL sends 1 change and then nothing (s11_140, s12_74)",
      { (single ~period:20 [ Send ("l0", [ Skip 1; Field ("d", None) ]) ]) with lines = [ { (l0 ~period:20 ()) with coding = `Manchester } ] } );
    ( "f2_hunt_short_read",
      "period 24: pa sends d = 0 (4 bits); pb hunts 4'h1 then reads 3 bits (~bits:3 of 4): rd = 0xe (111 from the idle, the top 3); the RTL read the whole width, 0xf (s12_70)",
      { procs = [ { pname = "pa"; body = [ Send ("l0", [ Field ("d", None) ]) ] }; { pname = "pb"; body = [ Hunt ("l1", K (4, 1), [ Field ("rd", Some 3) ]); Push ("rout", Ures (R "rd", 16)) ] } ];
        lines = [ l0 ~period:24 (); { (l0 ~period:24 ()) with lname = "l1"; tx = None; rx = Some "i0" } ]; host = { writes = [ ("p", 0); ("q", 0) ]; pushes = [] } } );
    ( "f2_bits_msb_receive",
      "no hunt, Msb, period 40: after a 0 bit, field ~bits:3 ra of p = 0xa5: ra = 0xa0; the RTL read all 8 bits, 0xa5",
      pair [ Reserved (K (1, 0)); Field ("p", None) ] [ wait_fall; Receive ("l1", [ Reserved (K (1, 0)); Field ("ra", Some 3) ]); push "ra" ] );
    ( "f2_hunt_idle_overrun",
      "checker refuses: pb hunts 4'hb on an idle line at period 8 (a pass: IN, shift, compare, loop, 6 ops); the RTL's ui0 overran at 29, the pass timed as its IN alone (s12_47)",
      { procs = [ { pname = "pa"; body = [] }; { pname = "pb"; body = [ Hunt ("l1", K (4, 0xb), [ Field ("rf", None) ]) ] } ];
        lines = [ l0 ~period:8 (); { (l0 ~period:8 ()) with lname = "l1"; tx = None; rx = Some "i0" } ]; host = { writes = [ ("p", 0); ("q", 0) ]; pushes = [] } } );
    ( "f2_hunt_stuffed_bit",
      "checker refuses: hunt 4'h1, then stuffed ~after:5 [field rf], period 16 (as above); the RTL's ui0 overran at 105 (s11_213; at 24 it passes)",
      { procs = [ { pname = "pa"; body = [ Send ("l0", [ Reserved (K (3, 0)) ]) ] }; { pname = "pb"; body = [ Hunt ("l1", K (4, 1), [ Stuffed { after = 5; selse = Some [ Fail 1 ]; sover = [ Field ("rf", None) ] } ]) ] } ];
        lines = [ l0 ~period:16 (); { (l0 ~period:16 ()) with lname = "l1"; tx = None; rx = Some "i0" } ]; host = { writes = [ ("p", 0); ("q", 0) ]; pushes = [] } } );
    ( "f3_stream_then_bit",
      "Lsb, period 40: pa sends a word of inq (none: 0) then g = 0; pb reads a stream word into rin then rg: pushes rg = 0; the RTL 1 (s11_224: the 1-bit item queued after the INC, behind the 8-bit word's repeat)",
      { procs = [ { pname = "pa"; body = [ Send ("l0", [ Stream ("inq", 1); Field ("g", None) ]) ] }; { pname = "pb"; body = [ Receive ("l1", [ Stream ("rin", 1); Field ("rg", None) ]); Push ("rout", Ures (R "rg", 16)) ] } ];
        lines = [ l0 ~lsb:true ~period:40 (); { (l0 ~lsb:true ~period:40 ()) with lname = "l1"; tx = None; rx = Some "i0" } ]; host = { writes = [ ("p", 0); ("q", 0) ]; pushes = [] } } );
    ( "f3_stream3_then_bit",
      "as f3_stream_then_bit with 3 words (a loop): rg = 0; the RTL 1 (the item after the loop's last INC)",
      { procs = [ { pname = "pa"; body = [ Send ("l0", [ Stream ("inq", 3); Field ("g", None) ]) ] }; { pname = "pb"; body = [ Receive ("l1", [ Stream ("rin", 3); Field ("rg", None) ]); Push ("rout", Ures (R "rg", 16)) ] } ];
        lines = [ l0 ~lsb:true ~period:40 (); { (l0 ~lsb:true ~period:40 ()) with lname = "l1"; tx = None; rx = Some "i0" } ]; host = { writes = [ ("p", 0); ("q", 0) ]; pushes = [] } } );
    ( "f3_skip_stream_then_bit",
      "Lsb, period 40: a 0 bit, 3 stream words, g = 0; pb after the fall: reserved 1, the stream (its first word one item with the bit), rg: rg = 0; the RTL 1",
      pair ~lsb:true [ Reserved (K (1, 0)); Stream ("inq", 3); Field ("g", None) ] [ wait_fall; Receive ("l1", [ Reserved (K (1, 0)); Stream ("rin", 3); Field ("rg", None) ]); push "rg" ] );
    ( "f4_on_has_data",
      "machine ~on:[has_data inq, S0] S0 (S0 -> push out 0); the host pushes 8: pa pushes 0; the RTL pushes nothing (s11_270)",
      { (single [ Machine { start = 0; on = [ (Has_data "inq", 0) ]; states = [ (0, [ Push ("out", K (16, 0)) ]) ] } ]) with host = { writes = [ ("p", 0); ("q", 0) ]; pushes = [ ("inq", [ 8 ]) ] } } );
    ( "f5_monitored_parity",
      "open drain, Msb: hold 1, then monitored [parity of q = 0xe3f0; 2'b0; skip 3]: io low at 62 (q's bits from 2); the RTL drives nothing (s12_92)",
      { procs = [ { pname = "pa"; body = [ Hold 1; Send ("l3", [ Monitored ([ Crc { cw = 1; poly = 1; init = 0; ok = None; over = [ Field ("q", None) ] }; Reserved (K (2, 0)); Skip 3 ], [ Fail 1 ]) ]) ] } ];
        lines = [ { (l0 ~period:20 ()) with lname = "l3"; tx = Some "io"; rx = Some "io" } ]; host = { writes = [ ("p", 0); ("q", 0xe3f0) ]; pushes = [] } } );
    ( "f6_skip_after_drive",
      "open drain, Lsb: drive io low, then a send of skip 2: io released at 33 (the skip's 2 bits from the drive's end); the RTL at 12 (s12_223)",
      { (single [ Drive ("io", Lo); Send ("l3", [ Skip 2 ]) ]) with lines = [ { (l0 ~lsb:true ~period:20 ()) with lname = "l3"; tx = Some "io"; rx = Some "io" } ] } );
    ( "f7_drive_after_stuffed_bits",
      "Nrzi: stuffed ~after:3 [field ~bits:6 a], drive o1 high, hold 1: o1 rises at 161 (the frame's end); the RTL at -122 (s11_193)",
      { (single ~period:20 [ Send ("l0", [ Stuffed { after = 3; selse = None; sover = [ Field ("a", Some 6) ] } ]); Drive ("o1", Hi); Hold 1 ]) with
        lines = [ { (l0 ~period:20 ()) with coding = `Nrzi } ] } );
    (* r4-fuzz3-tx: F5 and F6 with one cause each (fuzz.md) *)
    ( "f5_readback_lag",
      "F5 with q = 0xffff: io low at 322 (the parity, after 16 released bits); the RTL lags 13 cycles after the hold, its readback of bit 15 sees the reference's low on the shared wire: mis, FAIL 1",
      { procs = [ { pname = "pa"; body = [ Hold 1; Send ("l3", [ Monitored ([ Crc { cw = 1; poly = 1; init = 0; ok = None; over = [ Field ("q", None) ] }; Reserved (K (2, 0)); Skip 3 ], [ Fail 1 ]) ]) ] } ];
        lines = [ { (l0 ~period:20 ()) with lname = "l3"; tx = Some "io"; rx = Some "io" } ]; host = { writes = [ ("p", 0); ("q", 0xffff) ]; pushes = [] } } );
    ( "f5_period40",
      "F5 at period 40 (control): the same 13-cycle lag, the reads 20 cycles before the reference's next change; PASS",
      { procs = [ { pname = "pa"; body = [ Hold 1; Send ("l3", [ Monitored ([ Crc { cw = 1; poly = 1; init = 0; ok = None; over = [ Field ("q", None) ] }; Reserved (K (2, 0)); Skip 3 ], [ Fail 1 ]) ]) ] } ];
        lines = [ { (l0 ~period:40 ()) with lname = "l3"; tx = Some "io"; rx = Some "io" } ]; host = { writes = [ ("p", 0); ("q", 0xe3f0) ]; pushes = [] } } );
    ( "f6_skip_keeps_drive",
      "open drain, Lsb: drive io low, send [skip 2; 2'b00]: io low from 2 to 82 (the skip leaves the drive's low); the RTL releases it for the skip (12 to 52)",
      { (single [ Drive ("io", Lo); Send ("l3", [ Skip 2; Reserved (K (2, 0)) ]) ]) with lines = [ { (l0 ~lsb:true ~period:20 ()) with lname = "l3"; tx = Some "io"; rx = Some "io" } ] } );
    ( "f6_rest_control",
      "F6 then a hold of 100 (control): io released at 133, the transaction's end (the interpreter's rest, F8); the RTL at 12, a gap the comparator does not time; PASS",
      { (single [ Drive ("io", Lo); Send ("l3", [ Skip 2 ]); Hold 100 ]) with lines = [ { (l0 ~lsb:true ~period:20 ()) with lname = "l3"; tx = Some "io"; rx = Some "io" } ] } );
    ( "f6_drive_then_send",
      "open drain, Lsb: drive io low, send [2'b00; skip 2; 2'b00]: low 2-42 and 82-122; the RTL's first bit 11 cycles after the DRV (3 PCFGs between), low 1-52",
      { (single [ Drive ("io", Lo); Send ("l3", [ Reserved (K (2, 0)); Skip 2; Reserved (K (2, 0)) ]) ]) with lines = [ { (l0 ~lsb:true ~period:20 ()) with lname = "l3"; tx = Some "io"; rx = Some "io" } ] } );
    ( "f11_drive_after_send_wait",
      "Lsb, Nrzi, period 64: wait ~timeout:1 (~: is io high), send r, skip 1, drive io low: io low at 1061; the RTL 65 later (s11_295)",
      { (single ~lsb:true ~period:64 [ Wait (Not (Is ("io", true)), Some (1, [])); Send ("l0", [ Field ("r", None); Skip 1 ]); Branch (K (1, 0), [ Hold 1 ], []); Drive ("io", Lo); Hold 1;
             Push ("out", Ures (Mux2 (K (1, 0), R "g", R "f"), 16)) ]) with
        host = { writes = [ ("p", 0xae); ("q", 0x644f) ]; pushes = [] };
        lines = [ { (l0 ~lsb:true ~period:64 ()) with coding = `Nrzi } ] } );
    ( "f11_machine_after_crc_send",
      "period 240: send [crc8 [f]], then machine ~on (~: falls i1) S0 (drive o1 high): o1 at 2043 (2161 - ...); the RTL 126 later (s12_190)",
      { procs = [ { pname = "pa"; body = [ Send ("l0", [ crc [ Field ("f", None) ] ]); Machine { start = 0; on = [ (Not (Falls "i1"), 0) ]; states = [ (0, [ Drive ("o1", Hi) ]) ] } ] } ];
        lines = [ l0 ~period:240 () ]; host } );
    (* r4-fuzz3-g1: seeds 13 and 14 (fuzz.md G1, G5-G7) *)
    ( "g1_parity_bits_lsb",
      "Lsb, period 20: parity [field ~bits:6 p], p = 0x71: 1,0,0,0,1,1 then the parity 1 (o0 high from 81 on); the RTL sends parity 0 (none fed) (s13_113)",
      { (single ~lsb:true ~period:20 [ Send ("l0", [ crc ~cw:1 ~poly:1 [ Field ("p", Some 6) ] ]) ]) with host = { writes = [ ("p", 0x71); ("q", 0) ]; pushes = [] } } );
    ( "g1_crc8_bits1_msb",
      "period 20: crc8 [field ~bits:1 p], p = 0x6d: bit 7 (0), then the CRC of one 0 bit (0x00): low from 1 to 181; the RTL's CRC of the whole byte's alignment, 0x04 (s13_291)",
      { (single ~period:20 [ Send ("l0", [ crc [ Field ("p", Some 1) ] ]) ]) with host = { writes = [ ("p", 0x6d); ("q", 0) ]; pushes = [] } } );
    ( "g1_crc8_init_bits4",
      "period 20: crc8 ~init:0xff [field ~bits:4 q], q = 0xff3f: 1111, then the CRC of 1111 from 0xff (0x0c... as the interpreter): o0 low 161-241; the RTL's differs (s14_272)",
      { (single ~period:20 [ Send ("l0", [ crc ~init:0xff [ Field ("q", Some 4) ] ]) ]) with host = { writes = [ ("p", 0); ("q", 0xff3f) ]; pushes = [] } } );
    ( "g1_crc8_bits4_lsb",
      "Lsb, period 32: b := 3, crc8 [field ~bits:4 b], hold 20: 1100, then the CRC of those 4 bits (s13_68)",
      { (single ~lsb:true ~period:32 [ Assign ([ "b" ], K (8, 3)); Send ("l0", [ crc [ Field ("b", Some 4) ] ]); Hold 20 ]) with host = { writes = [ ("p", 0); ("q", 0) ]; pushes = [] } } );
    ( "g1_crc8_init_bits7",
      "period 20: crc8 ~init:0xff [field ~bits:7 b], b = 0: 7 zeros, then the CRC of them from 0xff (s14_286)",
      { (single ~period:20 [ Send ("l0", [ crc ~init:0xff [ Field ("b", Some 7) ] ]) ]) with host = { writes = [ ("p", 0); ("q", 0) ]; pushes = [] } } );
    ( "g5_mux_past_list",
      "r := mux 2'3 [14'3fff; 14'2a70; 14'0] @: 2'0: the selector past the list reads the last case, r = 0; the RTL's table read the word after it, 4 (s13_55)",
      single [ Assign ([ "r" ], Cat [ Mux (K (2, 3), [ K (14, 0x3fff); K (14, 0x2a70); K (14, 0) ]); K (2, 0) ]) ] );
    ( "g5_mux_past_last",
      "r := mux 2'3 [16'1; 16'2; 16'5]: the last case, r = 5 (the table's next word otherwise)",
      single [ Assign ([ "r" ], Mux (K (2, 3), [ K (16, 1); K (16, 2); K (16, 5) ])) ] );
    ( "g6_stuffed_bit_then_word",
      "period 240, the line idle high: receive [stuffed ~after:3 [field rg]; field rc]: rg = 1, rc = 0xffff, no fault; the RTL's ui0 overruns at 601 (s14_116)",
      { procs = [ { pname = "pb"; body = [ Receive ("l1", [ Stuffed { after = 3; selse = Some [ Fail 1 ]; sover = [ Field ("rg", None) ] }; Field ("rc", None) ]) ] } ];
        lines = [ { (l0 ~period:240 ()) with lname = "l1"; tx = None; rx = Some "i0" } ]; host } );
    ( "g7_hunt_after_wait",
      "period 8: pa sends 4'h6; pb: wait ~timeout:1 (falls i0), receive ~hunt:4'hd [field rd], push rh: the hunt finds 1101 (the 6's 110 and the idle 1), pb pushes 0; the RTL's hunt starts late, finds none, pushes nothing (s14_285)",
      { procs = [ { pname = "pa"; body = [ Send ("l0", [ Reserved (K (4, 6)) ]) ] };
                  { pname = "pb"; body = [ Wait (Falls "i0", Some (1, [])); Hunt ("l1", K (4, 0xd), [ Field ("rd", None) ]); Push ("rout", Ures (R "rh", 16)) ] } ];
        lines = [ l0 ~period:8 (); { (l0 ~period:8 ()) with lname = "l1"; tx = None; rx = Some "i0" } ]; host } );
    ( "field_bits_msb",
      "field ~bits:5 q (q = 0x1234, Msb_first): the first 5 bits in wire order, 00010; the RTL sends the low 5 bits, 10100",
      single ~period:20 [ Send ("l0", [ Field ("q", Some 5) ]) ] ) ]

let () =
  let only = if Array.length Sys.argv > 1 then Some Sys.argv.(1) else None in
  let dir = Option.value (Sys.getenv_opt "REPRO_OUT") ~default:"_build/fuzz-repro" in
  ignore (Sys.command ("mkdir -p " ^ Filename.quote dir));
  List.iter
    (fun (n, want, p) ->
      if only = None || only = Some n then (
        (if Sys.getenv_opt "LIST" <> None then
           match Build.program ("re_" ^ n) p with
           | ir ->
               let insts = Jscompile.Barrel.compile_program ir.prog_name ir in
               Jscompile.Barrel.report ~words_of:(List.map (fun (i : Jscompile.Barrel.inst) -> i.name) insts) insts
           | exception e -> print_endline ("checker: " ^ Printexc.to_string e));
        let o = if Sys.getenv_opt "DRY" <> None then Runner.dry ("re_" ^ n) p else Runner.run ~trace_dir:dir ("re_" ^ n) p in
        let s =
          match o with
          | Runner.Pass -> "PASS"
          | Mismatch d -> "MISMATCH " ^ d
          | Refused_checker m -> "REFUSED-CHECKER " ^ m
          | Refused_compile m -> "REFUSED-COMPILE " ^ m
          | Unsupported m -> "UNSUPPORTED " ^ m
          | Crash m -> "CRASH " ^ m
        in
        Printf.printf "%-22s %s\n%-22s (reference: %s)\n%!" n (Runner.short s) "" want))
    cases;
  E2e.Interp.chips := []
