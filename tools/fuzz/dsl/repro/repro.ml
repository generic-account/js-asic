(* The DSL fuzzer's findings (tools/fuzz/dsl), each as the smallest
   program that shows it, run as the fuzzer runs a program (Runner: the
   checker, the compiler and image, the interpreter against the barrel
   chip's RTL on the loopback bench). With a case name: that case only;
   DRY=1: the checker and compiler only. REPRO_OUT=dir: both traces of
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
