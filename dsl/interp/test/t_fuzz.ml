(* r4-fuzzfix: the DSL fuzzer's compiler findings (docs/reviews/fuzz.md
   D1-D10; tools/fuzz/dsl/repro/repro.ml has the shrunk programs), each a
   small board whose RTL run (e2e) differed from the interpreter's; and
   the 3-thread SPI target of the TT demo board (r4-ttcontent). In the
   interpreter these check hand-worked values; in the e2e the RTL's pins
   and host values are compared with them (flag_: strictly, every
   interval). What an engine issues in cycle n is on the wire in n + 1. *)
open Protodsl
open Dut
open Harness
module I = Interp

let ( => ) = Proto.( => )
let place = Proto.place
let ui = Proto.ui and uo = Proto.uo and uio = Proto.uio
let low_ = Some { I.value = false; enable = true }

(* the edges of a frame of [bits] (wire order) on a pin idle high: bit k
   from [s + k p], the release (high) after the last *)
let wave s p bits =
  let rec go k lvl = function
    | [] -> if lvl then [] else [ (s + (k * p), true) ]
    | b :: r -> (if b <> lvl then [ (s + (k * p), b) ] else []) @ go (k + 1) b r
  in
  go 0 true bits

let msb n v = List.init n (fun i -> (v lsr (n - 1 - i)) land 1 = 1)

(* CRC over wire-order bits (proto.mli crc) *)
let crc_bits ~width ~poly bits =
  let m = (1 lsl width) - 1 in
  let r = List.fold_left (fun r b -> let f = b <> ((r lsr (width - 1)) land 1 = 1) in ((r lsl 1) land m) lxor if f then poly else 0) 0 bits in
  msb width r

module P = struct
  open Protodsl.Proto

  let%pin o = output and i = input and a = input
  let%param p8 = bits 8 and q16 = bits 16 and d4 = bits 4
  let%var r8 = bits 8 and w16 = bits 16
  let%to_host log = bits 16
  let%from_host inq = bits 16
  let l20 = line ~tx:o (Timing.period (cycles 20))
  let r20 = line ~rx:i (Timing.period (cycles 20))
  let l40 = line ~tx:o (Timing.period (cycles 40))
  let r40 = line ~rx:i (Timing.period (cycles 40))
  let n20 = line ~tx:o ~coding:Nrzi ~bit_order:Lsb_first (Timing.period (cycles 20))
  let nr20 = line ~rx:i ~coding:Nrzi ~bit_order:Lsb_first (Timing.period (cycles 20))

  (* D1: a hold under the bit's tail after a send *)
  let%transaction hold_between = [ send l20 [ field p8 ]; hold (cycles 30); send l20 [ reserved (zero 7) ] ]
  let%process holder = [ hold_between ]

  (* D2: a receive's first item 1 bit, then a byte *)
  let%transaction rx1_send = [ hold (cycles 50); send l40 [ reserved gnd; field p8 ]; hold (cycles 200) ]
  let%transaction rx1_recv = [ wait (falls i) ~timeout:(cycles 5000) ~else_:[ fail 2 ]; receive r40 [ reserved gnd; field r8 ]; push log (zero 8 @: r8) ]
  let%process rx1_sender = [ rx1_send ]
  let%process rx1_receiver = [ rx1_recv ]

  (* D4: chars on an Msb_first line; D7: on an Nrzi line *)
  let%transaction chars_send = [ hold (cycles 50); send l20 [ chars ~stop:2 [ field q16 ] ]; hold (cycles 100) ]
  let%transaction chars_recv = [ receive r20 [ chars ~stop:2 ~else_:[ fail 3 ] [ field w16 ] ]; push log w16 ]
  let%process chars_sender = [ chars_send ]
  let%process chars_receiver = [ chars_recv ]
  let%transaction nchars_send = [ hold (cycles 50); send n20 [ chars ~stop:2 [ field p8 ] ]; hold (cycles 100) ]
  let%transaction nchars_recv = [ receive nr20 [ chars ~stop:2 ~else_:[ fail 3 ] [ field r8 ] ]; push log (zero 8 @: r8) ]
  let%process nchars_sender = [ nchars_send ]
  let%process nchars_receiver = [ nchars_recv ]

  (* D5: field ~bits on an Msb_first line; D9: on an Nrzi line, then a word *)
  let%transaction bits_send = [ send l20 [ field ~bits:(of_int ~width:8 5) q16 ] ]
  let%process bits_sender = [ bits_send ]
  let%transaction nbits_send = [ send n20 [ field ~bits:(of_int ~width:8 1) d4; field d4 ] ]
  let%process nbits_sender = [ nbits_send ]

  (* D6: constants inside a crc and a parity *)
  let%transaction crc_const = [ send l20 [ crc ~width:8 ~poly:7 [ reserved (of_int ~width:7 5) ] ] ]
  let%transaction par_const = [ send l20 [ crc ~width:1 ~poly:1 [ reserved (of_int ~width:3 1) ] ] ]
  let%process crc_sender = [ crc_const ]
  let%process par_sender = [ par_const ]

  (* D8: a negated edge, true as the wait starts *)
  let%transaction neg_edge = [ wait (~:(rises a)); push log (of_int ~width:16 1) ]
  let%transaction neg_edge_tmo = [ wait (~:(falls a)) ~timeout:(cycles 50) ~else_:[ push log (of_int ~width:16 2) ]; push log (of_int ~width:16 1) ]
  let%process neg_edger = [ neg_edge; neg_edge_tmo ]

  (* D10: a timeout and two sources (refused by the checker) *)
  let%transaction chan_or_pin = [ wait (has_data inq |: is a high) ~timeout:(cycles 100); push log (of_int ~width:16 1) ]
  let%process chan_or_pinner = [ chan_or_pin ]

  (* r4-fuzz2 (s1_99): two sends on an Nrzi line, the second goes on with
     the grid (and its level) *)
  let%var g1 = bits 1
  let%transaction nrzi_grid = [ send n20 [ field g1 ]; send n20 [ field d4 ] ]
  let%process nrzi_gridder = [ nrzi_grid ]

  (* r4-fuzz2 (s1_64): a stuffed byte on an Nrzi line *)
  let%transaction nrzi_stuffed = [ send n20 [ stuffed ~after:4 [ field r8 ] ] ]
  let%process nrzi_stuffer = [ nrzi_stuffed ]

  (* r4-fuzz2 (s1_108): a receive, then a long send on another port *)
  let l240 = line ~tx:o ~bit_order:Lsb_first (Timing.period (cycles 240))
  let%transaction rx_then_send = [ receive r20 [ field r8 ]; push log (zero 8 @: r8); send l240 [ reserved (zero 8) ] ]
  let%process rx_sender = [ rx_then_send ]

  (* r4-fuzz2 (s1_173): a hold after a send on a line we clock *)
  let%pin k = output
  let c20 = line ~tx:o ~bit_order:Lsb_first (Timing.clocked ~sample:Rise k ~t_low:(cycles 10) ~t_high:(cycles 10))
  let%transaction clocked_hold = [ send c20 [ field r8 ]; hold (cycles 154); send c20 [ field r8 ] ]
  let%process clocked_holder = [ clocked_hold ]

  (* r4-fuzz3 (s1_99, s1_147, F11): a fresh send right after a wait *)
  let%transaction wait_lead = [ send l20 [ field p8 ]; wait (is a low) ~timeout:(cycles 30); send l20 [ reserved (zero 7) ] ]
  let%process wait_leader = [ wait_lead ]
  let%transaction stuffed_after_wait = [ wait (falls a) ~timeout:(cycles 1); send l20 [ stuffed ~after:4 [ field r8 ] ] ]
  let%process stuffed_waiter = [ stuffed_after_wait ]

  (* r4-fuzz2: a FIFO only tested (has_data), which the host fills *)
  let%transaction has_data_only = [ wait (has_data inq) ~timeout:(cycles 20) ~else_:[ push log (of_int ~width:16 2) ]; push log (of_int ~width:16 1) ]
  let%process has_dater = [ has_data_only ]

  (* r4-fuzz3 (F2): a receive's field with a constant ~bits under its
     width, on an Msb_first and an Lsb_first line; after a software hunt;
     a hunt too slow for its line (refused) *)
  let l40l = line ~tx:o ~bit_order:Lsb_first (Timing.period (cycles 40))
  let r40l = line ~rx:i ~bit_order:Lsb_first (Timing.period (cycles 40))
  let rp8 = line ~rx:i (Timing.period (cycles 8))
  let%transaction bits_recv = [ wait (falls i) ~timeout:(cycles 5000) ~else_:[ fail 2 ]; receive r40 [ reserved gnd; field ~bits:(of_int ~width:8 3) r8 ]; push log (zero 8 @: r8) ]
  let%process bits_receiver = [ bits_recv ]
  let%transaction lbits_send = [ hold (cycles 50); send l40l [ reserved gnd; field q16 ]; hold (cycles 200) ]
  let%transaction lbits_recv = [ wait (falls i) ~timeout:(cycles 5000) ~else_:[ fail 2 ]; receive r40l [ reserved gnd; field ~bits:(of_int ~width:8 5) w16 ]; push log w16 ]
  let%process lbits_sender = [ lbits_send ]
  let%process lbits_receiver = [ lbits_recv ]
  let%transaction hunt_send = [ hold (cycles 39); send l40 [ field p8 ]; hold (cycles 200) ]
  let%transaction hunt_recv = [ receive ~hunt:(of_int ~width:4 1) r40 [ field ~bits:(of_int ~width:8 3) r8 ]; push log (zero 8 @: r8) ]
  let%process hunt_sender = [ hunt_send ]
  let%process hunt_receiver = [ hunt_recv ]
  let%transaction hunt_fast = [ receive ~hunt:(of_int ~width:4 0xb) rp8 [ field g1 ] ]
  let%process hunt_faster = [ hunt_fast ]

  (* r4-fuzz3 (F3): a receive's stream, then a 1-bit field: one word, three
     words (a loop), three after a dropped start bit (one item with it) *)
  let%from_host inb = bits 8
  let%to_host outb = bits 8
  let%var h1 = bits 1
  let%transaction s1_send = [ hold (cycles 50); send l40l [ stream inb ~words:(of_int ~width:8 1); field g1 ]; hold (cycles 200) ]
  let%transaction s1_recv = [ wait (falls i) ~timeout:(cycles 5000) ~else_:[ fail 2 ]; receive r40l [ stream outb ~words:(of_int ~width:8 1); field h1 ]; push log (zero 15 @: h1) ]
  let%transaction s3_send = [ hold (cycles 50); send l40l [ stream inb ~words:(of_int ~width:8 3); field g1 ]; hold (cycles 200) ]
  let%transaction s3_recv = [ wait (falls i) ~timeout:(cycles 5000) ~else_:[ fail 2 ]; receive r40l [ stream outb ~words:(of_int ~width:8 3); field h1 ]; push log (zero 15 @: h1) ]
  let%transaction f3_send = [ hold (cycles 50); send l40l [ reserved gnd; stream inb ~words:(of_int ~width:8 3); field g1 ]; hold (cycles 200) ]
  let%transaction f3_recv = [ wait (falls i) ~timeout:(cycles 5000) ~else_:[ fail 2 ]; receive r40l [ reserved gnd; stream outb ~words:(of_int ~width:8 3); field h1 ]; push log (zero 15 @: h1) ]
  let%process s_sender = [ s1_send; s3_send; f3_send ]
  let%process s_receiver = [ s1_recv; s3_recv; f3_recv ]

  (* r4-fuzz3 F1 (s11_140, s12_74): a skip in a Manchester send *)
  let m20 = line ~tx:o ~coding:Manchester (Timing.period (cycles 20))
  let%transaction manch_skip = [ send m20 [ skip (of_int ~width:8 1); field d4 ] ]
  let%process manch_skipper = [ manch_skip ]

  (* r4-fuzz3 F4 (s11_270): an ~on that holds as its machine starts *)
  type st = S0
  let%transaction on_at_start = [ machine ~on:[ (has_data inq, S0) ] S0 (function S0 -> [ push log (of_int ~width:16 1) ]) ]
  let%process on_starter = [ on_at_start ]

  (* r4-fuzz3 G1 (s13_113, s13_291, s13_68, s14_272, s14_286): a crc or
     parity over a field ~bits under its width, a constant and a run-time
     count, sent on an Msb_first and an Lsb_first line; received *)
  let l20l = line ~tx:o ~bit_order:Lsb_first (Timing.period (cycles 20))
  let%transaction cb_msb = [ send l20 [ crc ~width:8 ~poly:7 [ field ~bits:(of_int ~width:8 5) q16 ] ] ]
  let%transaction cb_msb_rt = [ send l20 [ crc ~width:8 ~poly:7 [ field ~bits:d4 q16 ] ] ]
  let%transaction cb_lsb_rt = [ send l20l [ crc ~width:8 ~poly:7 [ field ~bits:d4 q16 ] ] ]
  let%transaction pb_lsb = [ send l20l [ crc ~width:1 ~poly:1 [ field ~bits:(of_int ~width:8 6) p8 ] ] ]
  let%transaction pb_lsb_rt = [ send l20l [ crc ~width:1 ~poly:1 [ field ~bits:d4 p8 ] ] ]
  let%transaction pb_msb_rt = [ send l20 [ crc ~width:1 ~poly:1 [ field ~bits:d4 p8 ] ] ]
  let%process cbits_sender = [ cb_msb; cb_msb_rt; cb_lsb_rt; pb_lsb; pb_lsb_rt; pb_msb_rt ]
  let%transaction cbr_send = [ hold (cycles 50); send l40 [ reserved gnd; crc ~width:8 ~poly:7 [ field ~bits:(of_int ~width:8 5) q16 ] ]; hold (cycles 200) ]
  let%transaction cbr_recv =
    [ wait (falls i) ~timeout:(cycles 5000) ~else_:[ fail 2 ]; receive r40 [ reserved gnd; crc ~width:8 ~poly:7 ~ok:h1 [ field ~bits:(of_int ~width:8 5) w16 ] ]; push log w16;
      push log (zero 15 @: h1) ]
  let%transaction cbr_recv_rt =
    [ r8 := of_int ~width:8 5; wait (falls i) ~timeout:(cycles 5000) ~else_:[ fail 2 ]; receive r40 [ reserved gnd; crc ~width:8 ~poly:7 ~ok:h1 [ field ~bits:r8 w16 ] ];
      push log w16; push log (zero 15 @: h1) ]
  let%process cbr_sender = [ cbr_send ]
  let%process cbr_receiver = [ cbr_recv; cbr_recv_rt ]

  (* r4-fuzz3 G5 (s13_55): a mux whose selector reaches past its list: a
     table of constants, a chain, two cases; a constant selector *)
  let k16 v = of_int ~width:16 v
  let%transaction mux_past =
    [ w16 := k16 0x1111; push log (mux d4 [ k16 0x10; k16 0x20; k16 0x30 ]); push log (mux d4 [ w16; q16; k16 0x30 ]); push log (mux d4 [ w16; q16 ]);
      push log (mux (of_int ~width:2 3) [ k16 0x10; k16 0x20; k16 0x30 ]) ]
  let%process mux_paster = [ mux_past ]

  (* r4-fuzz3 G6 (s14_116): a receive's stuffed 1-bit field, then a word (sent plain: a 0 has no stuffed bit) *)
  let%transaction sb_send = [ hold (cycles 50); send l40 [ reserved (zero 2); field q16 ]; hold (cycles 200) ]
  let%transaction sb_recv =
    [ wait (falls i) ~timeout:(cycles 5000) ~else_:[ fail 2 ]; receive r40 [ reserved gnd; stuffed ~after:3 ~else_:[ fail 4 ] [ field h1 ]; field w16 ]; push log (zero 15 @: h1);
      push log w16 ]
  let%process sb_sender = [ sb_send ]
  let%process sb_receiver = [ sb_recv ]
  let r240 = line ~rx:i (Timing.period (cycles 240))
  let%transaction sb_idle = [ receive r240 [ stuffed ~after:3 ~else_:[ fail 4 ] [ field h1 ]; field w16 ]; push log (zero 15 @: h1); push log w16 ]
  let%process sb_idler = [ sb_idle ]
end

(* an SPI controller, mode 0, SCK period 20: three bytes out *)
module Ctl20 = struct
  open Protodsl.Proto

  let%pin sck = output and mosi = output
  let%pin cs_n = inout
  let%param b0 = bits 8 and b1 = bits 8 and b2 = bits 8
  let spi = line ~tx:mosi (Timing.clocked ~sample:Rise sck ~t_low:(cycles 10) ~t_high:(cycles 10))
  let%transaction transfer = [ hold (cycles 200); drive cs_n low; hold (cycles 20); send spi [ field b0; field b1; field b2 ]; hold (cycles 20); drive cs_n high; hold (cycles 20) ]
  let%process ctl20 = [ transfer ]
end

let barrel_program name insts =
  let t = !Proto.target in
  Proto.target := Proto.Barrel { sram_words = Proto.default_sram_words };
  Fun.protect ~finally:(fun () -> Proto.target := t) (fun () -> program name insts)

let one_tx name proc tr ?(setup = fun _ -> ()) cycles want =
  let pa = barrel_program name [ place proc P.[ o => uo 0 ] ] in
  let bn = bench [ pa ] [ ("o", [ (0, uo 0) ]) ] in
  let c = chip bn 0 in
  let inst = (List.hd pa.instances).i_name in
  setup (fun n v -> I.write c inst n v);
  I.start c inst tr;
  run bn cycles;
  check_eq (name ^ ": done") show_status I.Done (I.status c inst);
  check_eq (name ^ ": o edges") show_edges want (edges bn "o")

(* D1: 8 zeros from 1, released at 161; the hold of 30 from the release
   (timed_begin's S2), the 7 zeros from 191 (the RTL sent them at 161) *)
let fz_hold () =
  print_endline "fuzz D1: a hold of 30 between two sends (bit 20)";
  one_tx "hold" P.holder "hold_between" ~setup:(fun w -> w "p8" (bits 8 0)) 500 [ (1, false); (161, true); (191, false); (331, true) ]

(* a sender on uo 0 and a receiver on ui 0, one wire *)
let pair name ps pr ~tx ~rx ?(setup = fun _ -> ()) cycles =
  let pa = barrel_program name [ place ps P.[ o => uo 0 ]; place pr P.[ i => ui 0 ] ] in
  let bn = bench [ pa ] [ ("w", [ (0, uo 0); (0, ui 0) ]) ] in
  let c = chip bn 0 in
  let si = (List.nth pa.instances 0).i_name and ri = (List.nth pa.instances 1).i_name in
  setup (fun n v -> I.write c si n v);
  I.start c ri rx;
  I.start c si tx;
  run bn cycles;
  check_eq (name ^ ": sender done") show_status I.Done (I.status c si);
  check_eq (name ^ ": receiver done") show_status I.Done (I.status c ri);
  (bn, drain c ri "log")

(* D2: the receiver's 1-bit RX word ahead of the byte's (the port took no
   item behind it: overrun, never done) *)
let fz_rx1 () =
  print_endline "fuzz D2: a receive's first item 1 bit, then a byte (bit 40)";
  let _, got = pair "rx1" P.rx1_sender P.rx1_receiver ~tx:"rx1_send" ~rx:"rx1_recv" ~setup:(fun w -> w "p8" (bits 8 0xa5)) 800 in
  check_eq "rx1: pushed" show_hexes [ 0xa5 ] got

(* D4: 0x12 then 0x34, each character start, bit 7 .. bit 0, 2 stops, from
   51 (the hold of 50) *)
let fz_chars_msb () =
  print_endline "fuzz D4: chars on an Msb_first line (bit 20)";
  let bn, got = pair "chars" P.chars_sender P.chars_receiver ~tx:"chars_send" ~rx:"chars_recv" ~setup:(fun w -> w "q16" (bits 16 0x1234)) 800 in
  check_eq "chars: pushed" show_hexes [ 0x1234 ] got;
  let ch v = (false :: msb 8 v) @ [ true; true ] in
  check_eq "chars: w edges" show_edges (wave 51 20 (ch 0x12 @ ch 0x34)) (edges bn "w")

(* D7: the character NRZI-coded (a 0 toggles), LSB first: 0xa5 *)
let fz_chars_nrzi () =
  print_endline "fuzz D7: chars on an Nrzi line (bit 20)";
  let bn, got = pair "nchars" P.nchars_sender P.nchars_receiver ~tx:"nchars_send" ~rx:"nchars_recv" ~setup:(fun w -> w "p8" (bits 8 0xa5)) 800 in
  check_eq "nchars: pushed" show_hexes [ 0xa5 ] got;
  let data = false :: List.init 8 (fun k -> (0xa5 lsr k) land 1 = 1) @ [ true; true ] in
  let lv = ref true in
  let coded = List.map (fun b -> if not b then lv := not !lv; !lv) data in
  check_eq "nchars: w edges" show_edges (wave 51 20 coded) (edges bn "w")

(* D5: the first 5 bits of 0x1234 in wire order (MSB first): 00010 *)
let fz_bits_msb () =
  print_endline "fuzz D5: field ~bits:5 on an Msb_first line";
  one_tx "bits" P.bits_sender "bits_send" ~setup:(fun w -> w "q16" (bits 16 0x1234)) 300 (wave 1 20 (List.filteri (fun k _ -> k < 5) (msb 16 0x1234)))

(* D9: d4 = 0: 1 + 4 zeros NRZI from idle high, a toggle each bit (the
   second word went on from a stale level) *)
let fz_nrzi_bits () =
  print_endline "fuzz D9: Nrzi, a 1-bit ~bits field then a word";
  one_tx "nbits" P.nbits_sender "nbits_send" ~setup:(fun w -> w "d4" (bits 4 0)) 300 [ (1, false); (21, true); (41, false); (61, true); (81, false); (101, true) ]

(* D6: the CRC-8 (poly 7) of 0000101, and the even parity of 001 *)
let fz_crc_const () =
  print_endline "fuzz D6: constants inside a crc and a parity";
  let b7 = msb 7 5 in
  one_tx "crc" P.crc_sender "crc_const" 600 (wave 1 20 (b7 @ crc_bits ~width:8 ~poly:7 b7));
  one_tx "parity" P.par_sender "par_const" 300 (wave 1 20 [ false; false; true; true ])

(* D8: a stays low: ~: rises a holds at once.  D10 (no chip, so here
   rather than its own e2e test): a wait with a timeout on a channel and
   a pin is refused by the checker, as by the compiler *)
let fz_neg_edge () =
  print_endline "fuzz D10: a wait with a timeout on a channel and a pin";
  check "refused" (match barrel_program "chanpin" [ place P.chan_or_pinner P.[ a => ui 1 ] ] with _ -> false | exception _ -> true);
  print_endline "fuzz D8: a negated edge in a wait";
  let pa = barrel_program "negedge" [ place P.neg_edger P.[ a => ui 1 ] ] in
  let bn = bench [ pa ] [ ("a", [ (0, ui 1) ]) ] in
  drive bn "a" (fun _ -> low_);
  let c = chip bn 0 in
  let inst = (List.hd pa.instances).i_name in
  I.start c inst "neg_edge";
  run bn 100;
  check_eq "no timeout: done" show_status I.Done (I.status c inst);
  I.start c inst "neg_edge_tmo";
  run bn 200;
  check_eq "timeout: done" show_status I.Done (I.status c inst);
  check_eq "pushed" show_ints [ 1; 1 ] (drain c inst "log")

(* The TT demo board (e2e/tt/tt_script.ml): UART transmitter and receiver
   and the SPI target, three threads; the controller writes register 5 <-
   0xab, 0xcd at an SCK period of 20 (the RTL lost the data byte's first
   bit at 22 or less: it pushed 0x0557) *)
let tt_spi () =
  print_endline "TT demo board: the SPI target beside the UART's threads, SCK period 20";
  let ctl = program "ctl20" [ place Ctl20.ctl20 Ctl20.[ sck => uo 0; mosi => uo 1; cs_n => uio 0 ] ] in
  let tt =
    program "tt_demo"
      [ Uart.(place transmitter [ tx => uo 0 ]); Uart.(place receiver [ rx => ui 0 ]);
        Spi.(place spi_target [ sck => ui 1; mosi => ui 2; cs_n => ui 3; miso => uio 0 ]) ]
  in
  let bn =
    bench [ ctl; tt ]
      [ ("sck", [ (0, uo 0); (1, ui 1) ]); ("mosi", [ (0, uo 1); (1, ui 2) ]); ("miso", [ (1, uio 0) ]); ("cs_n", [ (0, uio 0); (1, ui 3) ]);
        ("utx", [ (1, uo 0) ]); ("urx", [ (1, ui 0) ]) ]
  in
  drive bn "urx" (fun _ -> Some { I.value = true; enable = true });
  let ca = chip bn 0 and cb = chip bn 1 in
  let names = List.map (fun (i : Ir.instance) -> i.i_name) tt.instances in
  let tx = List.nth names 0 and rx = List.nth names 1 and spi = List.nth names 2 in
  List.iter2 (fun n v -> I.write ca "ctl20" n (bits 8 v)) [ "b0"; "b1"; "b2" ] [ 0x05; 0xab; 0xcd ];
  I.write cb tx "baud_divisor" (bits 16 32);
  I.write cb rx "baud_divisor" (bits 16 32);
  I.start cb tx "send_bytes";
  I.start cb rx "receive_bytes";
  I.start cb spi "serve";
  I.start ca "ctl20" "transfer";
  run bn 1000;
  check_eq "controller done" show_status I.Done (I.status ca "ctl20");
  check_eq "writes" show_hexes [ 0x05ab; 0x05cd ] (drain cb spi "writes")

(* r4-fuzz2 (s1_99): g1 = d4 = 0, 5 zeros: a toggle each bit from 1, the
   release (high) at 101. The second send went on from the idle level
   (each transfer's setup loaded it), its first bit without a toggle *)
let fz_nrzi_grid () =
  print_endline "fuzz s1_99: Nrzi, a 1-bit send then a 4-bit send (one grid)";
  one_tx "ngrid" P.nrzi_gridder "nrzi_grid" ~setup:(fun w -> w "d4" (bits 4 0)) 300 [ (1, false); (21, true); (41, false); (61, true); (81, false); (101, true) ]

(* r4-fuzz2 (s1_64): r8 = 0, stuffed after 4 equal bits (the complement):
   0000 1 0000 NRZI-coded from idle high, the stuffed 1 no toggle; it
   ends high, the idle. The RTL sent the last bits (the accumulator's
   partial word) uncoded, and the subroutine's temps took the level's,
   the data's and the run's registers *)
let fz_nrzi_stuffed () =
  print_endline "fuzz s1_64: a stuffed byte on an Nrzi line";
  one_tx "nstuff" P.nrzi_stuffer "nrzi_stuffed" 400 [ (1, false); (21, true); (41, false); (61, true); (101, false); (121, true); (141, false); (161, true) ]

(* r4-fuzz2 (s1_108): 8 bits read from the idle line (high), then 8 zeros
   at 240 from 154 (the last read at 150, the push a cycle), released at
   2074; no fault. The
   receive's repeating RX word went on during the send and overran *)
let fz_rx_stop () =
  print_endline "fuzz s1_108: a receive, then a long send on another port";
  let pa = barrel_program "rxstop" [ place P.rx_sender P.[ o => uo 0; i => ui 0 ] ] in
  let bn = bench [ pa ] [ ("o", [ (0, uo 0) ]); ("i", [ (0, ui 0) ]) ] in
  drive bn "i" (fun _ -> Some { I.value = true; enable = true });
  let c = chip bn 0 in
  let inst = (List.hd pa.instances).i_name in
  I.start c inst "rx_then_send";
  run bn 2400;
  check_eq "rxstop: done" show_status I.Done (I.status c inst);
  check_eq "rxstop: pushed" show_hexes [ 0xff ] (drain c inst "log");
  check_eq "rxstop: o edges" show_edges [ (154, false); (2074, true) ] (edges bn "o")

(* r4-fuzz2 (s1_173): our clock, 20 a bit: r8 = 0 from 1, released at 161;
   the hold of 154 from the release, the next frame from 315 (the RTL's
   hold ran from the send's OUT: 193) *)
let fz_clocked_hold () =
  print_endline "fuzz s1_173: a hold of 154 after a send on a line we clock";
  let pa = barrel_program "ckhold" [ place P.clocked_holder P.[ o => uo 0; k => uo 2 ] ] in
  let bn = bench [ pa ] [ ("o", [ (0, uo 0) ]); ("k", [ (0, uo 2) ]) ] in
  let c = chip bn 0 in
  let inst = (List.hd pa.instances).i_name in
  I.start c inst "clocked_hold";
  run bn 700;
  check_eq "ckhold: done" show_status I.Done (I.status c inst);
  check_eq "ckhold: o edges" show_edges [ (1, false); (161, true); (315, false); (475, true) ] (edges bn "o")

(* r4-fuzz3 (s1_99's shape, NRZ): p8 = 0, 8 zeros from 1, released at
   161; o stays high, so the wait times out 30 after the release (from
   the port's idle, its timer [hold_release_lag] short, as D1's hold; a
   held high),
   and the 7 zeros start at 191. The second send's field work ran after
   the wait (moved before it now: hoist_lead) *)
let fz_wait_lead () =
  print_endline "fuzz s1_99: a wait ~timeout:30 between two sends (bit 20)";
  let pa = barrel_program "waitlead" [ place P.wait_leader P.[ o => uo 0; a => ui 1 ] ] in
  let bn = bench [ pa ] [ ("o", [ (0, uo 0) ]); ("a", [ (0, ui 1) ]) ] in
  drive bn "a" (fun _ -> Some { I.value = true; enable = true });
  let c = chip bn 0 in
  let inst = (List.hd pa.instances).i_name in
  I.write c inst "p8" (bits 8 0);
  I.start c inst "wait_lead";
  run bn 500;
  check_eq "waitlead: done" show_status I.Done (I.status c inst);
  check_eq "waitlead: o edges" show_edges [ (1, false); (161, true); (191, false); (331, true) ] (edges bn "o")

(* r4-fuzz3 (s1_147): a stuffed byte right after a wait is refused by the
   checker: its first word's bits run through the stuffing subroutine
   before the first OUT, a lead over 3 bit times (64 cycles here). (A
   timeout under the engine's turnaround between two frames, s1_99, is
   refused by the compiled code's junction, Proto.Barrel.compiled_slots:
   not linked here) *)
let fz_lead_refused () =
  print_endline "fuzz s1_147: a stuffed send right after a wait: refused";
  let refused name f = check name (match f () with _ -> false | exception Invalid_argument m -> print_endline ("  " ^ m); true | exception _ -> true) in
  refused "stuffed after a wait" (fun () -> barrel_program "stuffwait" [ place P.stuffed_waiter P.[ o => uo 0; a => ui 1 ] ])

(* r4-fuzz2: the host pushes into a FIFO the code only tests (the
   interpreter made it at its first pop or push: none, so the host's push
   failed, "no FIFO") *)
let fz_has_data () =
  print_endline "fuzz: a FIFO only tested (has_data), filled by the host";
  let pa = barrel_program "hasdata" [ place P.has_dater [] ] in
  let bn = bench [ pa ] [] in
  let c = chip bn 0 in
  let inst = (List.hd pa.instances).i_name in
  check "pushed" (I.push c inst "inq" (bits 16 7));
  I.start c inst "has_data_only";
  run bn 100;
  check_eq "hasdata: done" show_status I.Done (I.status c inst);
  check_eq "hasdata: log" show_ints [ 1 ] (drain c inst "log")

(* r4-fuzz3 (F2): a constant ~bits under the width reads its first bits
   in wire order, the rest 0 (the RTL read the whole width): 0xa5 Msb
   first, 3 bits 101: r8 = 0xa0; 0x1234 Lsb first, 5 bits: w16 = 0x14.
   After a hunt for 0001 (idle high, then 0x15 = 0001 0101 from 40: the
   hunt has no edge, its grid from the receive's start, the bits from 40 mid-grid) the
   3 bits after the pattern, 010: r8 = 0x40 (the RTL: 0x5x, the whole
   byte). A hunt at 8 cycles a bit (a pass: IN, shift, compare, loop, 6
   ops) is refused (the RTL's pass was timed as its IN alone, at 2 slots,
   and overran) *)
let fz_rx_bits () =
  print_endline "fuzz F2: a receive's field ~bits (Msb, Lsb, after a hunt)";
  let _, got = pair "rxbits" P.rx1_sender P.bits_receiver ~tx:"rx1_send" ~rx:"bits_recv" ~setup:(fun w -> w "p8" (bits 8 0xa5)) 800 in
  check_eq "rxbits: pushed" show_hexes [ 0xa0 ] got;
  let _, got = pair "lbits" P.lbits_sender P.lbits_receiver ~tx:"lbits_send" ~rx:"lbits_recv" ~setup:(fun w -> w "q16" (bits 16 0x1234)) 1000 in
  check_eq "lbits: pushed" show_hexes [ 0x14 ] got;
  let _, got = pair "huntbits" P.hunt_sender P.hunt_receiver ~tx:"hunt_send" ~rx:"hunt_recv" ~setup:(fun w -> w "p8" (bits 8 0x15)) 800 in
  check_eq "huntbits: pushed" show_hexes [ 0x40 ] got;
  check "fast hunt refused" (match barrel_program "fasthunt" [ place P.hunt_faster P.[ i => ui 0 ] ] with _ -> false | exception _ -> true)

(* r4-fuzz3 (F3): the stream's words, then g1 = 0 (the bit after them):
   h1 = 0. The RTL queued the 1-bit item after the last word's read (an
   INC, or a loop's), behind the repeating 8-bit word's next repeat, and
   read the idle (1) *)
let fz_stream_bit () =
  print_endline "fuzz F3: a receive's stream, then a 1-bit field";
  let pa = barrel_program "streambit" [ place P.s_sender P.[ o => uo 0 ]; place P.s_receiver P.[ i => ui 0 ] ] in
  let bn = bench [ pa ] [ ("w", [ (0, uo 0); (0, ui 0) ]) ] in
  let c = chip bn 0 in
  let si = (List.nth pa.instances 0).i_name and ri = (List.nth pa.instances 1).i_name in
  List.iter
    (fun (tx, rx, bytes) ->
      List.iter (fun v -> check "pushed" (I.push c si "inb" (bits 8 v))) bytes;
      I.start c ri rx;
      I.start c si tx;
      run bn 2000;
      check_eq (tx ^ ": sender done") show_status I.Done (I.status c si);
      check_eq (rx ^ ": receiver done") show_status I.Done (I.status c ri);
      check_eq (rx ^ ": words") show_hexes bytes (drain c ri "outb");
      check_eq (rx ^ ": the bit after") show_ints [ 0 ] (drain c ri "log"))
    [ ("s1_send", "s1_recv", [ 0x10 ]); ("s3_send", "s3_recv", [ 0x10; 0x22; 0x33 ]); ("f3_send", "f3_recv", [ 0x10; 0x22; 0x33 ]) ]

(* r4-fuzz3 F1: the skip's bit at the idle level (high) from 1, then d4 =
   0 from 21, each 0 high then low (10 each): low at 31, 51, 71, 91, high
   between, the idle from 101. The RTL sent the released word as a
   Manchester RX word (tport waits for edges): one change, then nothing *)
let fz_manch_skip () =
  print_endline "fuzz F1: a skip in a Manchester send";
  one_tx "mskip" P.manch_skipper "manch_skip" ~setup:(fun w -> w "d4" (bits 4 0)) 300
    [ (31, false); (41, true); (51, false); (61, true); (71, false); (81, true); (91, false); (101, true) ]

(* r4-fuzz3 F4: inq holds a word as the machine starts: the ~on acts at
   once (before S0's push), S0 runs once: one push. The reference ran the
   push first (an untimed step ends before a cut), then the cut, then S0
   again: two; the RTL's ON jumps at the next fetch *)
let fz_on_start () =
  print_endline "fuzz F4: an ~on that holds as its machine starts";
  let pa = barrel_program "onstart" [ place P.on_starter [] ] in
  let bn = bench [ pa ] [] in
  let c = chip bn 0 in
  let inst = (List.hd pa.instances).i_name in
  check "pushed" (I.push c inst "inq" (bits 16 8));
  I.start c inst "on_at_start";
  run bn 200;
  check_eq "onstart: done" show_status I.Done (I.status c inst);
  check_eq "onstart: log" show_ints [ 1 ] (drain c inst "log")

(* r4-fuzz3 G1: the CRC-8 (poly 7) and the even parity of the bits a
   field ~bits sends, its first in wire order: 0x1234 Msb first, 5 bits
   00010 (constant), 11 bits 00010010001 (d4 = 11); Lsb first 11 bits
   00101100010; 0x71 Lsb first, 6 bits 100011, parity 1; Msb first 6 bits
   011100, parity 1 (a run-time count from 2: its work a cycle). The RTL fed a CRC the whole word (the run-time
   count's path, which the constant took too) and a parity nothing. The
   receiver reads 00010 into w16's top (0x1000), its CRC good (h1 = 1),
   with a constant count and a run-time one (r8 = 5) *)
let fz_crc_bits () =
  print_endline "fuzz G1: a crc or parity over a field ~bits";
  let first n l = List.filteri (fun k _ -> k < n) l in
  let lsb n v = List.init n (fun i -> (v lsr i) land 1 = 1) in
  let par l = [ List.fold_left (fun a b -> a <> b) false l ] in
  let w ?(d = 0) tr bs = one_tx tr P.cbits_sender tr ~setup:(fun w -> w "q16" (bits 16 0x1234); w "p8" (bits 8 0x71); w "d4" (bits 4 d)) 800 (wave (if d = 0 then 1 else 2) 20 bs) in
  let b5 = first 5 (msb 16 0x1234) and b11 = first 11 (msb 16 0x1234) and l11 = first 11 (lsb 16 0x1234) in
  w "cb_msb" (b5 @ crc_bits ~width:8 ~poly:7 b5);
  w ~d:11 "cb_msb_rt" (b11 @ crc_bits ~width:8 ~poly:7 b11);
  w ~d:11 "cb_lsb_rt" (l11 @ crc_bits ~width:8 ~poly:7 l11);
  let p6 = lsb 6 0x71 and m6 = first 6 (msb 8 0x71) in
  w "pb_lsb" (p6 @ par p6);
  w ~d:6 "pb_lsb_rt" (p6 @ par p6);
  w ~d:6 "pb_msb_rt" (m6 @ par m6);
  List.iter
    (fun rx ->
      let _, got = pair rx P.cbr_sender P.cbr_receiver ~tx:"cbr_send" ~rx ~setup:(fun w -> w "q16" (bits 16 0x1234)) 1000 in
      check_eq (rx ^ ": pushed") show_hexes [ 0x1000; 1 ] got)
    [ "cbr_recv"; "cbr_recv_rt" ]

(* r4-fuzz3 G5: past the list a mux reads its last case (Hardcaml's mux,
   Ir_eval's). d4 = 1: 0x20, q16, q16; d4 = 3 and 9: 0x30, 0x30, q16;
   the constant selector 3: 0x30. The RTL's table read the word after
   the table (s13_55: 4), its chain case 0 *)
let fz_mux_past () =
  print_endline "fuzz G5: a mux selector past the list";
  List.iter
    (fun (d, want) ->
      let pa = barrel_program "muxpast" [ place P.mux_paster [] ] in
      let bn = bench [ pa ] [] in
      let c = chip bn 0 in
      let inst = (List.hd pa.instances).i_name in
      I.write c inst "d4" (bits 4 d);
      I.write c inst "q16" (bits 16 0x1234);
      I.start c inst "mux_past";
      run bn 200;
      check_eq "muxpast: done" show_status I.Done (I.status c inst);
      check_eq (Printf.sprintf "muxpast d4 = %d: log" d) show_hexes want (drain c inst "log"))
    [ (1, [ 0x20; 0x1234; 0x1234; 0x30 ]); (3, [ 0x30; 0x30; 0x1234; 0x30 ]); (9, [ 0x30; 0x30; 0x1234; 0x30 ]) ]

(* r4-fuzz3 G6: after a stuffed 1-bit field the receive reads on with
   the stuffing subroutine's 1-bit item: a 0 (h1 = 0), then 0x1234 at
   period 40; on an idle (high) line at 240 (s14_116), h1 = 1 and 0xffff,
   no fault. The RTL queued the word's 16-bit item behind the 1-bit
   repeating one: never taken, the port overran *)
let fz_stuffed_bit () =
  print_endline "fuzz G6: a receive's stuffed 1-bit field, then a word";
  let _, got = pair "stuffbit" P.sb_sender P.sb_receiver ~tx:"sb_send" ~rx:"sb_recv" ~setup:(fun w -> w "q16" (bits 16 0x1234)) 1500 in
  check_eq "stuffbit: pushed" show_hexes [ 0; 0x1234 ] got;
  let pa = barrel_program "stuffidle" [ place P.sb_idler P.[ i => ui 0 ] ] in
  let bn = bench [ pa ] [ ("i", [ (0, ui 0) ]) ] in
  drive bn "i" (fun _ -> Some { I.value = true; enable = true });
  let c = chip bn 0 in
  let inst = (List.hd pa.instances).i_name in
  I.start c inst "sb_idle";
  run bn 4600;
  check_eq "stuffidle: done" show_status I.Done (I.status c inst);
  check_eq "stuffidle: pushed" show_hexes [ 1; 0xffff ] (drain c inst "log")

let tests =
  [ ("flag_fuzz_hold", fz_hold); ("fuzz_rx1", fz_rx1); ("fuzz_chars_msb", fz_chars_msb); ("fuzz_chars_nrzi", fz_chars_nrzi); ("fuzz_bits_msb", fz_bits_msb);
    ("fuzz_nrzi_bits", fz_nrzi_bits); ("fuzz_crc_const", fz_crc_const); ("fuzz_neg_edge", fz_neg_edge); ("tt_spi", tt_spi);
    ("fuzz_nrzi_grid", fz_nrzi_grid); ("fuzz_nrzi_stuffed", fz_nrzi_stuffed); ("fuzz_rx_stop", fz_rx_stop); ("flag_fuzz_clocked_hold", fz_clocked_hold);
    ("fuzz_has_data", fz_has_data); ("fuzz_rx_bits", fz_rx_bits); ("fuzz_stream_bit", fz_stream_bit); ("fuzz_manch_skip", fz_manch_skip); ("fuzz_on_start", fz_on_start);
    ("flag_fuzz_wait_lead", fz_wait_lead); ("fuzz_lead_refused", fz_lead_refused);
    ("fuzz_crc_bits", fz_crc_bits); ("fuzz_mux_past", fz_mux_past);
    ("fuzz_stuffed_bit", fz_stuffed_bit) ]
