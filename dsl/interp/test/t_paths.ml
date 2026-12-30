(* Paths the boards do not pin down, each on a small protocol, against
   cycles worked out by hand from proto.mli (in the comments). As in
   test_interp.ml: what an engine issues in cycle n is on the wire in
   n + 1; it sees the wire of n - 2 in n. [run bn n] steps cycles 0 .. n-1
   (from where it is). A period line of 20 cycles: a sender issues bit k's
   change at S + 20k (wire + 1); a reader that starts fresh at S reads bit k
   at S + 10 + 20k (seen), the wire of 2 cycles before. *)
open Protodsl
open Dut
open Harness
module I = Interp

let ( => ) = Proto.( => )
let place = Proto.place
let ui = Proto.ui and uo = Proto.uo and uio = Proto.uio
let low_ = Some { I.value = false; enable = true }
let high_ = Some { I.value = true; enable = true }

(* An outside driver sending [bits] (first first) on a 20-cycle grid from
   wire cycle [at]; idle (none) outside them. *)
let bit_source ?(period = 20) ~at bits c =
  let k = (c - at) / period in
  if c < at || k >= List.length bits then None else if List.nth bits k then high_ else low_

let lsb_bits n v = List.init n (fun i -> (v lsr i) land 1 = 1)
let msb_bits n v = List.init n (fun i -> (v lsr (n - 1 - i)) land 1 = 1)
let show_status_ = show_status

module P = struct
  open Protodsl.Proto

  (* ---- NRZI ---- *)
  let%pin tx = output and rx = input
  let nrzi_tx = line ~tx ~coding:Nrzi ~bit_order:Lsb_first (Timing.period (cycles 20))
  let nrzi_rx = line ~rx ~coding:Nrzi ~bit_order:Lsb_first (Timing.period (cycles 20))
  let%param b = bits 8
  let%var r = bits 8
  let%to_host got = bits 8

  let%transaction nrzi_send = [ send nrzi_tx [ reserved (of_int ~width:8 0x80) (* USB SYNC *); field b ] ]
  let%transaction nrzi_receive =
    [ wait (falls rx); receive nrzi_rx ~hunt:(of_int ~width:2 0b10) [ field r ]; push got r ]

  let%process nrzi_sender = [ nrzi_send ]
  let%process nrzi_receiver = [ nrzi_receive ]

  (* ---- ~hunt / ~within ---- *)
  let plain_rx = line ~rx ~bit_order:Msb_first (Timing.period (cycles 20))
  let%param within = bits 8

  let%transaction hunt =
    [ receive plain_rx ~hunt:(of_int ~width:8 0x7E) ~within ~else_:[ r := ones 8 ] [ field r ]; push got r ]

  let%process hunter = [ hunt ]

  (* ---- stream ~until ~count ---- *)
  let%pin stop = input
  let lsb_rx = line ~rx ~bit_order:Lsb_first (Timing.period (cycles 20))
  let%var n = bits 4
  let%transaction until_read = [ receive lsb_rx [ stream got ~until:(is stop high) ~count:n ] ]
  let%process until_reader = [ until_read ]

  (* ---- Seg Follow (W5e 6): the core version (misc_paths.ml follower)
     follows fi; the old DSL has none (a copy is the chip's), so here fo
     is high where the core's follows: the e2e's reference is the core's
     (Core_interp: the RTL's check of Lay.follow, chip entry 3) ---- *)
  let%pin fo = output and fi = input
  let%transaction follow =
    [ wait (is fi low); drive fo high; hold (cycles 300); drive fo low; hold (cycles 50); drive fo high; hold (cycles 200); drive fo low ]
  let%process follower = [ follow ]

  (* ---- monitored ---- *)
  type mon_error = Collision

  let plain_tx = line ~tx ~rx ~bit_order:Msb_first (Timing.period (cycles 20))
  let%transaction mon_send = [ send plain_tx [ monitored ~else_:[ fail Collision ] [ field b ] ] ]
  let%process mon_sender = [ mon_send ]

  (* its last word read back (~into): the region ends in its own IN *)
  let%result mrb = bits 8
  let%transaction mon_into = [ send plain_tx [ monitored ~else_:[ fail Collision ] [ field b ~into:mrb ] ] ]
  let%process mon_into_sender = [ mon_into ]

  (* ---- stuffing ---- *)
  let stx = line ~tx ~bit_order:Msb_first (Timing.period (cycles 20))
  let srx = line ~rx ~bit_order:Msb_first (Timing.period (cycles 20))
  let%to_host sgot = bits 9

  type sstate = Go | Bad

  let%transaction stuff_send = [ send stx [ stuffed ~after:3 [ field b ] ] ]

  let%transaction stuff_receive =
    [ machine Go (function
        | Go -> [ wait (falls rx); receive srx [ stuffed ~after:3 ~else_:[ goto Bad ] [ field r ] ]; push sgot (gnd @: r) ]
        | Bad -> [ push sgot (vdd @: r) ]) ]

  let%process stuff_sender = [ stuff_send ]
  let%process stuff_receiver = [ stuff_receive ]

  (* ---- push-pull sharing: two inouts on one uio pin ---- *)
  let%pin io = inout
  let%transaction drive_a = [ drive io high; hold (cycles 100); drive io released; hold (cycles 10) ]
  let%transaction drive_b = [ hold (cycles 50); drive io low; hold (cycles 100); drive io released; hold (cycles 10) ]
  let%process pp_a = [ drive_a ]
  let%process pp_b = [ drive_b ]

  (* ---- frame buffers: a 64-word from_host FIFO streamed, a cut, the words sent again ---- *)
  let%pin abort = input
  let%from_host fb_out = bits 8 ~depth:64
  let%to_host fb_in = bits 8 ~depth:64
  let%param words = bits 8

  type fstate = Frame | Cut | Over

  let%transaction fb_send =
    [ machine Frame ~on:[ (is abort high, Cut) ] (function
        | Frame -> [ send stx [ reserved gnd; stream fb_out ~words ]; goto Over ]
        | Cut -> [ hold (cycles 100); goto Frame ]
        | Over -> []) ]

  let%transaction fb_receive = [ forever [ wait (falls rx); receive srx [ reserved gnd; stream fb_in ~words ] ] ]
  let%process fb_sender = [ fb_send ]
  let%process fb_receiver = [ fb_receive ]

  (* ---- stable, ~elapsed ---- *)
  let%pin a = input
  let%param plen = bits 16
  let%var len = bits 16 and f = bits 1 and e1 = bits 16 and e2 = bits 16 and e3 = bits 4
  let%to_host log = bits 16

  let%transaction timers =
    [ len := plen;
      (* a run-time length, loaded as the wait starts *)
      wait (stable (is a high) ~for_:(cycles_of len));
      push log (of_int ~width:16 1);
      f := vdd;
      wait (stable f ~for_:(cycles 50));
      push log (of_int ~width:16 2);
      f := vdd (* the same value: restarts it *);
      hold (cycles 20);
      f := vdd;
      wait (stable f ~for_:(cycles 50));
      push log (of_int ~width:16 3);
      wait (rises a) ~elapsed:e1;
      wait (falls a) ~elapsed:e2;
      hold (cycles 100);
      wait (rises a) ~elapsed:e3 ]

  let%process timer = [ timers ]

  (* ---- r3-g: stables past one condition entry (the barrel counts them in software) ---- *)
  let%pin la = input and lq = output
  let%var lv = bits 1

  let%transaction long_waits =
    [ lv := vdd;
      hold (cycles 1_200_000);
      wait (stable lv ~for_:(cycles 2_000_000));
      drive lq high;
      wait (stable (is la high) ~for_:(cycles 1_100_000));
      drive lq low;
      wait (is la low);
      wait (stable (is la high) ~for_:(cycles 1_100_000));
      drive lq high;
      hold (cycles 1000) ]

  let%process long_timer = [ long_waits ]

  (* ---- SPI mode 1 (CPOL 0, CPHA 1): a target sends, then a timed step ---- *)
  let%pin sck = input and cs_n = input and miso = output
  let mode1 = line ~tx:miso (Timing.clocked_by ~min_period:(cycles 12) ~sample:Fall sck)
  let%param tb = bits 8
  let%to_host tlog = bits 4

  let after_byte = [ push tlog (of_int ~width:4 1); hold (cycles 5); push tlog (of_int ~width:4 2) ]
  let%transaction reply = [ wait (falls cs_n); send mode1 [ field tb ] ] @ after_byte

  type sel = Sel

  let%transaction reply_on =
    [ machine Sel ~on:[ (is cs_n high, Sel) ] (function Sel -> [ wait (falls cs_n); send mode1 [ field tb ] ] @ after_byte) ]

  let%process mode1_target = [ reply; reply_on ]

  (* its controller: SCK idles low, rises at each bit's start, read on the fall *)
  let%pin c_sck = output and c_cs = inout and c_miso = input
  let m1c = line ~rx:c_miso (Timing.clocked ~sample:Fall ~idle:low c_sck ~t_low:(cycles 6) ~t_high:(cycles 6))
  let%result cr = bits 8

  let%transaction xfer =
    [ drive c_cs low; hold (cycles 10); receive m1c [ field cr ]; hold (cycles 10); drive c_cs high; hold (cycles 10) ]

  let%process mode1_controller = [ xfer ]

  (* ---- Manchester ---- *)
  let mtx = line ~tx ~coding:Manchester (Timing.period (cycles 20))
  let mrx = line ~rx ~coding:Manchester (Timing.period (cycles 20))
  let%transaction m_send = [ send mtx [ field b ] ]
  let%transaction m_receive = [ wait (falls rx); receive mrx [ field r ]; push got r ]
  let%process m_sender = [ m_send ]
  let%process m_receiver = [ m_receive ]

  (* ---- lanes: 2 bits a bit time ---- *)
  let%pin k = output and d1 = output and d0 = output
  let%pin ki = input and e1 = input and e0 = input
  let ltx = line ~tx:(lanes [ d1; d0 ]) (Timing.clocked ~sample:Rise k ~t_low:(cycles 6) ~t_high:(cycles 6))
  let lrx = line ~rx:(lanes [ e1; e0 ]) (Timing.clocked_by ~min_period:(cycles 12) ~sample:Rise ki)
  let%transaction l_send = [ hold (cycles 20); send ltx [ field b ] ]
  let%transaction l_receive = [ receive lrx [ field r ]; push got r ]
  let%process l_sender = [ l_send ]
  let%process l_receiver = [ l_receive ]

  (* ---- an open-drain clock sampled on its fall (PS/2's device side) ---- *)
  let%pin oc = open_drain and od = open_drain
  let%pin cc = input and dd = input
  let odf = line ~tx:od (Timing.clocked ~sample:Fall oc ~t_low:(cycles 100) ~t_high:(cycles 100) ~t_hold:(cycles 3))
  let odf_rx = line ~rx:dd (Timing.clocked_by ~min_period:(cycles 200) ~sample:Fall cc)
  let%param nb = bits 4
  let%var rr = bits 4
  let%to_host gotf = bits 4
  let%transaction odf_send = [ send odf [ field nb ] ]
  let%transaction odf_receive = [ receive odf_rx [ field rr ]; push gotf rr ]
  let%process odf_sender = [ odf_send ]
  let%process odf_receiver = [ odf_receive ]

  (* ---- a one-word stream of a byte channel (LSB first) ---- *)
  let lsb_tx = line ~tx ~bit_order:Lsb_first (Timing.period (cycles 20))
  let%from_host one_out = bits 8 ~depth:4
  let%transaction stream_one = [ send lsb_tx [ stream one_out ] ]
  let%process one_streamer = [ stream_one ]

  (* ---- a send's read-back (~into): SPI mode 0, slow enough for 1 slot ---- *)
  let%pin s_sck = output and s_mosi = output and s_miso = input
  let%pin s_cs = inout
  let slow_spi = line ~tx:s_mosi ~rx:s_miso (Timing.clocked ~sample:Rise s_sck ~t_low:(cycles 40) ~t_high:(cycles 40))
  let%result rb = bits 8

  let%transaction exchange =
    [ drive s_cs low; hold (cycles 10); send slow_spi [ field b ~into:rb ]; hold (cycles 10); drive s_cs released; hold (cycles 10) ]

  let%process spi_exchanger = [ exchange ]

  (* ---- r4-h3fix: a transfer on another port after a send ---- *)
  let%pin aout = output and bin = input
  let a_line = line ~tx:aout ~idle:low (Timing.period ~sample:(cycles 399) (cycles 400))
  let b_line = line ~rx:bin ~bit_order:Lsb_first (Timing.period (cycles 20))
  let%transaction after_send = [ send a_line [ reserved vdd ]; receive b_line [ field r ]; push got r ]
  let%process after_sender = [ after_send ]

  (* ---- r4-h3e2: a wait after a send, in a loop (a machine state) ---- *)
  let%transaction wait_after = [ forever [ wait (rises bin); send a_line [ reserved vdd ] ] ]
  let%process wait_afterer = [ wait_after ]

  (* ---- r4-h3e2: a receive continuing a send on our clock, rx on an
     input pin (no clock-out) ---- *)
  let%pin ck = output and dout = output and din = input
  let oc_line = line ~tx:dout ~rx:din ~bit_order:Lsb_first (Timing.clocked ~sample:Rise ck ~t_low:(cycles 20) ~t_high:(cycles 20))
  let%var rv = bits 8
  let%transaction cmd_answer =
    [ send oc_line [ reserved (of_int ~width:4 0b0110) ];
      receive oc_line [ field rv ];
      push got rv ]
  let%process oc_master = [ cmd_answer ]
end

(* ---------------- Manchester ---------------- *)

(* 0xA5 MSB first, 1 = low then high: bit k's first half issued at 20k
   (wire 20k + 1), its second at 20k + 10: from idle high, edges at 1v
   11^ (bit 0), 31v, 51^, 71v, 81^ 91v (bit 4: 0 after 0, a boundary
   change), 111^, 131v, 151^; the release at bit 8's change (161) is
   high already. The receiver: the fall seen at 3, the wait acts in 4,
   the receive's S = 5; the first transition from there (wire 11, seen 13)
   is bit 0's middle, read 1/4 bit (5) later; each next middle is the
   first transition 3/4 bit (15) or more after the last: bit 4's boundary
   change (seen 83, 10 after bit 3's middle) is passed over. *)
let manchester () =
  print_endline "manchester: 0xA5 on a 20-cycle period line";
  let a = program "m_tx" [ place P.m_sender P.[ tx => uo 0 ] ] in
  let b = program "m_rx" [ place P.m_receiver P.[ rx => ui 0 ] ] in
  let bn = bench [ a; b ] [ ("tx", [ (0, uo 0); (1, ui 0) ]) ] in
  let ca = chip bn 0 and cb = chip bn 1 in
  I.write ca "m_sender" "b" (bits 8 0xA5);
  I.start ca "m_sender" "m_send";
  I.start cb "m_receiver" "m_receive";
  run bn 300;
  check_eq "tx edges" show_edges
    [ (1, false); (11, true); (31, false); (51, true); (71, false); (81, true); (91, false); (111, true); (131, false);
      (151, true) ]
    (edges bn "tx");
  check_eq "received" show_hexes [ 0xA5 ] (drain cb "m_receiver" "got")

(* ---------------- lanes ---------------- *)

(* 0xB4 MSB first on lanes [d1; d0]: bit times (1,0) (1,1) (0,1) (0,0).
   hold 20 (S = 0, E = 19), the send's S = 20: bit time k's first phase at
   20 + 12k (k low, lanes issued: wire 21 + 12k), the rise at 26 + 12k
   (wire 27 + 12k). From idle high: d1 falls at 45 (bit time 2), d0 at 21,
   rises at 33, falls at 57; the release at bit time 4's first edge (68,
   wire 69): both idle high. The receiver reads both lanes where it sees
   each rise (29 + 12k). *)
let lanes () =
  print_endline "lanes: 2 bits a bit time, clocked send, clocked_by receive";
  let a = program "l_tx" [ place P.l_sender P.[ k => uo 0; d1 => uo 1; d0 => uo 2 ] ] in
  let b = program "l_rx" [ place P.l_receiver P.[ ki => ui 0; e1 => ui 1; e0 => ui 2 ] ] in
  let bn =
    bench [ a; b ] [ ("k", [ (0, uo 0); (1, ui 0) ]); ("d1", [ (0, uo 1); (1, ui 1) ]); ("d0", [ (0, uo 2); (1, ui 2) ]) ]
  in
  let ca = chip bn 0 and cb = chip bn 1 in
  I.write ca "l_sender" "b" (bits 8 0xB4);
  I.start ca "l_sender" "l_send";
  I.start cb "l_receiver" "l_receive";
  run bn 200;
  check_eq "d1 edges" show_edges [ (45, false); (69, true) ] (edges bn "d1");
  check_eq "d0 edges" show_edges [ (21, false); (33, true); (57, false); (69, true) ] (edges bn "d0");
  check_eq "k rises" show_ints [ 27; 39; 51; 63 ] (List.filter_map (fun (c, v) -> if v then Some c else None) (edges bn "k"));
  check_eq "received" show_hexes [ 0xB4 ] (drain cb "l_receiver" "got");
  check_eq "sender" show_status I.Done (I.status ca "l_sender")

(* ---------------- An open-drain clock sampled on its fall ---------------- *)

(* nb = 0b1010 MSB first on an open-drain clock (high first, t_high 100,
   t_low 100, t_hold 3: phases a thread can follow, docs/arch.md F11; the
   high phase starts when the clock is read high and ends at our fall or a
   read-low before it, the low phase counts from there). Free: our falls
   at wire 101 + 203k, the rises 100 later; the data changes t_hold after
   each rise as read; the reader (clocked_by, fall) reads 1 0 1 0. Held
   low from outside through wire 29 (inhibit): the first high phase from
   wire 30. Pulled low from outside at wire 250 .. 261 (bit 1's high
   phase, longer than a thread's reaction): our low from the pull read
   low (plus the reaction), 100 cycles. *)
let od_fall () =
  print_endline "open-drain clock sampled on its fall: free, held low (inhibit), pulled early";
  let case ext =
    let a = program "odf_tx" [ place P.odf_sender P.[ oc => uio 0; od => uio 1 ] ] in
    let b = program "odf_rx" [ place P.odf_receiver P.[ cc => ui 0; dd => ui 1 ] ] in
    let bn = bench [ a; b ] [ ("clk", [ (0, uio 0); (1, ui 0) ]); ("dat", [ (0, uio 1); (1, ui 1) ]) ] in
    drive bn "clk" ext;
    let ca = chip bn 0 and cb = chip bn 1 in
    I.write ca "odf_sender" "nb" (bits 4 0b1010);
    I.start ca "odf_sender" "odf_send";
    I.start cb "odf_receiver" "odf_receive";
    run bn 1200;
    check_eq "sender" show_status I.Done (I.status ca "odf_sender");
    check_eq "read on the falls" show_ints [ 0b1010 ] (drain cb "odf_receiver" "gotf");
    (edges bn "clk", edges bn "dat")
  in
  (* the expected edges are the core's (the port spec: docs/arch.md, fit.md
     od_fall), the old model's beside them until W10 deletes it: the data
     released [hold] after the last rise as the port reads it (3 cycles
     later than the old model's), the clock pulled early followed by a
     thread (our low from the pull read low plus the thread's reaction,
     2 cycles later than the old model's) *)
  let either name show core old got = check_either name show ~core ~old got in
  let ck, dt = case (fun _ -> None) in
  check_eq "free: clock" show_edges
    [ (101, false); (201, true); (304, false); (404, true); (507, false); (607, true); (710, false); (810, true) ] ck;
  either "free: data" show_edges [ (207, false); (410, true); (613, false); (816, true) ] [ (207, false); (410, true); (613, false); (813, true) ] dt;
  let ck, dt = case (fun c -> if c < 30 then low_ else None) in
  check_eq "inhibit: clock" show_edges
    [ (30, true); (133, false); (233, true); (336, false); (436, true); (539, false); (639, true); (742, false); (842, true) ]
    ck;
  either "inhibit: data" show_edges [ (239, false); (442, true); (645, false); (848, true) ] [ (239, false); (442, true); (645, false); (845, true) ] dt;
  (* pulled low from outside at wire 250 .. 261: longer than a thread's
     reaction, so our low holds the line before the pull ends *)
  let ck, dt = case (fun c -> if c >= 250 && c < 262 then low_ else None) in
  either "pulled early: clock" show_edges
    [ (101, false); (201, true); (250, false); (355, true); (457, false); (557, true); (660, false); (760, true) ]
    [ (101, false); (201, true); (250, false); (353, true); (456, false); (556, true); (659, false); (759, true) ]
    ck;
  either "pulled early: data" show_edges [ (207, false); (361, true); (563, false); (766, true) ] [ (207, false); (359, true); (562, false); (762, true) ] dt

(* ---------------- NRZI ---------------- *)

(* The send's S = 0 (no setup): bit k issued at 20k, on the wire at 20k + 1,
   from tx's level (high: an output's idle). SYNC 0x80 LSB first is seven
   0s (each a change) and a 1; then 0xA5 = 1,0,1,0,0,1,0,1: changes at bits
   9, 11, 12, 14. The release at bit 16's change (wire 321) idles tx high.

   The receiver sees the first fall at 3, its wait acts at 4; the receive's
   S = 5, its level the one seen there (wire 3: bit 0, low); it reads bit k
   at 15 + 20k: bit 0 as 1 (no change from that level: reading 10), bits 1
   to 6 as 0, bit 7 as 1, so the hunt for 0,1 (0b10, LSB first) ends at bit
   7, and r gets bits 8 .. 15. *)
let nrzi () =
  print_endline "nrzi: SYNC + 0xA5, NRZI period line";
  let a = program "nrzi_tx" [ place P.nrzi_sender P.[ tx => uo 0 ] ] in
  let b = program "nrzi_rx" [ place P.nrzi_receiver P.[ rx => ui 0 ] ] in
  let bn = bench [ a; b ] [ ("tx", [ (0, uo 0); (1, ui 0) ]) ] in
  let ca = chip bn 0 and cb = chip bn 1 in
  I.write ca "nrzi_sender" "b" (bits 8 0xA5);
  I.start ca "nrzi_sender" "nrzi_send";
  I.start cb "nrzi_receiver" "nrzi_receive";
  run bn 400;
  check_eq "tx edges" show_edges
    [ (1, false); (21, true); (41, false); (61, true); (81, false); (101, true); (121, false); (181, true); (221, false);
      (241, true); (281, false); (321, true) ]
    (edges bn "tx");
  check_eq "received" show_hexes [ 0xA5 ] (drain cb "nrzi_receiver" "got");
  check_eq "sender" show_status I.Done (I.status ca "nrzi_sender")

(* ---------------- ~hunt / ~within ---------------- *)

(* Bits on the wire from 0, 20 cycles each, MSB first; the receive reads
   each where it is steady (S <= 3: reads at wire S + 8 + 20k).
   - within 30: 0x00, then 0x7E (found at bit 15), r = the next byte;
   - within 10: zeros: the 10th bit read (k = 9, at S + 190) is the last,
     else_ (r := ones 8, 1 cycle), push (1): the word after cycle S + 192;
   - within 0: else_ at once, no bit read. *)
let hunt () =
  print_endline "receive ~hunt ~within: found, not within 10 bits, within 0";
  let case within src =
    let p = program "hunter" [ place P.hunter P.[ rx => ui 0 ] ] in
    let bn = bench [ p ] [ ("rx", [ (0, ui 0) ]) ] in
    let c = chip bn 0 in
    drive bn "rx" src;
    I.write c "hunter" "within" (bits 8 within);
    I.start c "hunter" "hunt";
    let at = ref (-1) in
    for cy = 0 to 999 do
      step bn;
      if !at < 0 && I.level c "hunter" "got" > 0 then at := cy
    done;
    (drain c "hunter" "got", !at, I.status c "hunter")
  in
  let got, _, st = case 30 (bit_source ~at:0 (msb_bits 8 0 @ msb_bits 8 0x7E @ msb_bits 8 0xC3)) in
  check_eq "within 30: r" show_hexes [ 0xC3 ] got;
  check_eq "within 30: status" show_status I.Done st;
  let got, at, _ = case 10 (bit_source ~at:0 (List.init 24 (fun _ -> false))) in
  check_eq "within 10: else_" show_hexes [ 0xFF ] got;
  (* S: the setup of ~within (a param) *)
  check_eq "within 10: pushed in cycle S + 192 (S = 0)" show_int 192 at;
  let got, at, _ = case 0 (fun _ -> None) in
  check_eq "within 0: else_" show_hexes [ 0xFF ] got;
  check "within 0: at once (before cycle 5)" (at >= 0 && at < 5)

(* ---------------- stream ~until ~count ---------------- *)

(* The receive's setup is its UNTIL header (1: cycle 0), S = 1: bit k read
   at 11 + 20k (wire 9 + 20k). Bytes 0x11 0x22 0x33 LSB first, then four 1s
   (a partial word); stop rises on the wire at 560, seen 562: ~until acts in
   563, the transfer's last cycle (bit 28's read, due 571, does not
   happen). 3 words pushed, the partial one dropped, n = 3; the end in 564.
   With stop high from the start, the receive ends at once: n = 0. *)
let until () =
  print_endline "stream ~until ~count: 3 words and a partial one, then until at the start";
  let case stop_at =
    let p = program "until" [ place P.until_reader P.[ rx => ui 0; stop => ui 1 ] ] in
    let bn = bench [ p ] [ ("rx", [ (0, ui 0) ]); ("stop", [ (0, ui 1) ]) ] in
    let c = chip bn 0 in
    drive bn "rx" (bit_source ~at:0 (lsb_bits 8 0x11 @ lsb_bits 8 0x22 @ lsb_bits 8 0x33 @ [ true; true; true; true ]));
    drive bn "stop" (fun cy -> if cy >= stop_at then high_ else low_);
    I.start c "until_reader" "until_read";
    (bn, c)
  in
  let bn, c = case 560 in
  run bn 564;
  check_eq "busy through cycle 563" show_status I.Busy (I.status c "until_reader");
  run bn 1;
  check_eq "done in 564" show_status I.Done (I.status c "until_reader");
  check_eq "words" show_hexes [ 0x11; 0x22; 0x33 ] (drain c "until_reader" "got");
  check_eq "count" show_int 3 (int (I.read c "until_reader" "n"));
  let bn, c = case 0 in
  run bn 20;
  check_eq "until at the start: done" show_status I.Done (I.status c "until_reader");
  check_eq "until at the start: count" show_int 0 (int (I.read c "until_reader" "n"));
  check_eq "until at the start: words" show_hexes [] (drain c "until_reader" "got")

(* ---------------- monitored ---------------- *)

(* 0xF0 MSB first, S = 0: bit k issued at 20k (wire 20k + 1), read back at
   13 + 20k (wire 11 + 20k). Pulled low from outside in wire 41 .. 60 (bit
   2): read back as 0 at 53, else_: fail. The transfer ends there; tx is
   released at bit 3's change (issued 60), and the transaction ends then:
   Failed after cycle 60. Bit 4's 0 is never sent: the only edges are the
   outside pull's. *)
let monitored () =
  print_endline "monitored: a read-back difference fails the send";
  let p = program "mon" [ place P.mon_sender P.[ tx => uo 0; rx => ui 0 ] ] in
  let bn = bench [ p ] [ ("line", [ (0, uo 0); (0, ui 0) ]) ] in
  let c = chip bn 0 in
  drive bn "line" (fun cy -> if cy >= 41 && cy <= 60 then low_ else None);
  I.write c "mon_sender" "b" (bits 8 0xF0);
  I.start c "mon_sender" "mon_send";
  run bn 60;
  check_eq "busy through 59" show_status I.Busy (I.status c "mon_sender");
  run bn 1;
  check_eq "failed in 60" show_status (I.Failed 0) (I.status c "mon_sender");
  run bn 200;
  check_eq "edges" show_edges [ (41, false); (61, true) ] (edges bn "line")

(* The readback's end (barrel: the OFF that disarms the ~else_ waits for
   the last bit's read). The line held low from outside all along: 0x01
   (MSB first) differs only in its last bit, 0xF0 in its first, 0x00
   nowhere. Each run ends long before cycle 1000, so the bench's start
   latency (e2e) does not matter. *)
let monitored_held () =
  print_endline "monitored: the line held low; a difference in the last bit, the first, none";
  let case v =
    let p = program "mon" [ place P.mon_sender P.[ tx => uo 0; rx => ui 0 ] ] in
    let bn = bench [ p ] [ ("line", [ (0, uo 0); (0, ui 0) ]) ] in
    let c = chip bn 0 in
    drive bn "line" (fun _ -> low_);
    I.write c "mon_sender" "b" (bits 8 v);
    I.start c "mon_sender" "mon_send";
    run bn 1000;
    I.status c "mon_sender"
  in
  check_eq "0x01: the last bit differs" show_status (I.Failed 0) (case 0x01);
  check_eq "0xF0: the first bit differs" show_status (I.Failed 0) (case 0xF0);
  check_eq "0x00: no difference" show_status I.Done (case 0x00)

(* The same with the word read back (~into): the region's last port op is
   already its IN (barrel: drain_checked's other branch, no IN added; the
   OFF of no entry still comes before the OFF that disarms the ~else_). *)
let monitored_into () =
  print_endline "monitored ~into: the line held low; a difference in the last bit, the first, none";
  let case v =
    let p = program "mon" [ place P.mon_into_sender P.[ tx => uo 0; rx => ui 0 ] ] in
    let bn = bench [ p ] [ ("line", [ (0, uo 0); (0, ui 0) ]) ] in
    let c = chip bn 0 in
    drive bn "line" (fun _ -> low_);
    I.write c "mon_into_sender" "b" (bits 8 v);
    I.start c "mon_into_sender" "mon_into";
    run bn 1000;
    I.status c "mon_into_sender"
  in
  check_eq "0x01: the last bit differs" show_status (I.Failed 0) (case 0x01);
  check_eq "0xF0: the first bit differs" show_status (I.Failed 0) (case 0xF0);
  check_eq "0x00: no difference" show_status I.Done (case 0x00)

(* A stream with no ~words moves one word: one byte of the two the host
   pushed goes out (8 bits LSB first from S = 0: bit k issued at 20k,
   wire 20k + 1; the last bit's end at 160), the other stays queued. 0x5A
   = 0 1 0 1 1 0 1 0 LSB first; idle (released) after. *)
let stream_one () =
  print_endline "stream: one word of a byte channel, not a pair";
  let p = program "one" [ place P.one_streamer P.[ tx => uo 0 ] ] in
  let bn = bench [ p ] [ ("tx", [ (0, uo 0) ]) ] in
  let c = chip bn 0 in
  ignore (I.push c "one_streamer" "one_out" (bits 8 0x5A));
  ignore (I.push c "one_streamer" "one_out" (bits 8 0xC3));
  I.start c "one_streamer" "stream_one";
  run bn 1000;
  check_eq "done" show_status I.Done (I.status c "one_streamer");
  check_eq "one byte left" show_int 1 (I.level c "one_streamer" "one_out");
  check_eq "tx: 0x5A, LSB first" show_edges [ (1, false); (21, true); (41, false); (61, true); (101, false); (121, true); (141, false) ]
    (List.filter (fun (cy, _) -> cy < 161) (edges bn "tx"));
  I.start c "one_streamer" "stream_one";
  run bn 1000;
  check_eq "the second run: none left" show_int 0 (I.level c "one_streamer" "one_out")

(* ~into on a send: the bits read on MISO while MOSI shifts 0xA6 out
   (barrel: the OUT must be a keep word, or its IN never returns). MISO is
   held at a level (e2e runs the RTL open loop against the interpreter's
   wires, a few bit times apart: a level does not depend on that), so the
   read-back is 0x00 or 0xFF, not the byte sent. *)
let send_into () =
  print_endline "send ~into: the read-back of a send, MISO held low, then high";
  let case lv =
    let p = program "xchg" [ place P.spi_exchanger P.[ s_sck => uo 0; s_mosi => uo 1; s_miso => ui 0; s_cs => uio 0 ] ] in
    let bn = bench [ p ] [ ("sck", [ (0, uo 0) ]); ("mosi", [ (0, uo 1) ]); ("miso", [ (0, ui 0) ]); ("cs", [ (0, uio 0) ]) ] in
    let c = chip bn 0 in
    drive bn "miso" (fun _ -> if lv then high_ else low_);
    I.write c "spi_exchanger" "b" (bits 8 0xA6);
    I.start c "spi_exchanger" "exchange";
    run bn 3000;
    check_eq "done" show_status I.Done (I.status c "spi_exchanger");
    int (I.read c "spi_exchanger" "rb")
  in
  check_eq "MISO low: read back" show_hex 0x00 (case false);
  check_eq "MISO high: read back" show_hex 0xFF (case true)

(* ---------------- stuffing ---------------- *)

(* after:3, 0x0F MSB first: 0 0 0 [1] 0 1 1 1 [0] 1 (the stuff bits in
   brackets; the last 1 is a run of one, so none after it). Bit k on the
   wire at 20k + 1. The receiver (wait for the fall: S = 5) drops the stuff
   bits: 0x0F. From outside, four 0s: the 4th equal bit sets off ~else_
   (Bad: 1 @: r, r not written). *)
let stuffing () =
  print_endline "stuffed: complement bits sent and dropped; a stuffing error";
  let a = program "stx" [ place P.stuff_sender P.[ tx => uo 0 ] ] in
  let b = program "srx" [ place P.stuff_receiver P.[ rx => ui 0 ] ] in
  let bn = bench [ a; b ] [ ("tx", [ (0, uo 0); (1, ui 0) ]) ] in
  let ca = chip bn 0 and cb = chip bn 1 in
  I.write ca "stuff_sender" "b" (bits 8 0x0F);
  I.start ca "stuff_sender" "stuff_send";
  I.start cb "stuff_receiver" "stuff_receive";
  run bn 400;
  check_eq "tx edges" show_edges [ (1, false); (61, true); (81, false); (101, true); (161, false); (181, true) ] (edges bn "tx");
  check_eq "received" show_hexes [ 0x00F ] (drain cb "stuff_receiver" "sgot");
  let b = program "srx" [ place P.stuff_receiver P.[ rx => ui 0 ] ] in
  let bn = bench [ b ] [ ("rx", [ (0, ui 0) ]) ] in
  let c = chip bn 0 in
  drive bn "rx" (bit_source ~at:10 [ false; false; false; false; true; true; true; true ]);
  I.start c "stuff_receiver" "stuff_receive";
  run bn 400;
  check_eq "stuffing error" show_hexes [ 0x100 ] (drain c "stuff_receiver" "sgot")

(* ---------------- a stop bit read as 0 ---------------- *)

(* uart.ml's receiver, divisor 20, 8E1: a character 0x55 (parity 0) whose
   stop bit is 0, then a good 0x33: else_ (framing, error 2), then the
   byte. *)
let stop_bit () =
  print_endline "chars: a stop bit read as 0 runs ~else_";
  let p = program "uart_rx" [ place Uart.receiver Uart.[ rx => ui 0 ] ] in
  let bn = bench [ p ] [ ("rx", [ (0, ui 0) ]) ] in
  let c = chip bn 0 in
  I.write c "receiver" "baud_divisor" (bits 16 20);
  let char v ~stop = (false :: lsb_bits 8 v) @ [ false; stop ] in
  let s1 = bit_source ~at:20 (char 0x55 ~stop:false) and s2 = bit_source ~at:440 (char 0x33 ~stop:true) in
  drive bn "rx" (fun cy -> match s1 cy with Some x -> Some x | None -> s2 cy);
  I.start c "receiver" "receive_bytes";
  run bn 800;
  check_eq "rx_data" show_hexes [ 0x102; 0x033 ] (drain c "receiver" "rx_data")

(* ---------------- after a send ---------------- *)

(* r4-h3fix: the steps after a send start after its last bit's read
   (proto.mli, End), on any port. aout is high for one 400-cycle bit (S =
   0: wire 1 .. 400, read at 399); the receive on bin starts fresh at 400
   and reads bit k at 410 + 20k (the wire 2 cycles before). bin is low
   until 300, then high: all 8 bits read 1. A receive started before the
   send's end (the RTL once: as the send's item was queued) reads 0s. *)
let after_send () =
  print_endline "after a send: a receive on another pin starts at its end";
  let p = program "after_send" [ place P.after_sender P.[ aout => uo 0; bin => ui 0 ] ] in
  let bn = bench [ p ] [ ("a", [ (0, uo 0) ]); ("b", [ (0, ui 0) ]) ] in
  let c = chip bn 0 in
  drive bn "b" (fun cy -> if cy >= 300 then high_ else low_);
  I.start c "after_sender" "after_send";
  run bn 700;
  check_eq "a edges" show_edges [ (1, true); (401, false) ] (edges bn "a");
  check_eq "got (read after the send)" show_hexes [ 0xFF ] (drain c "after_sender" "got")

(* r4-h3e2: a wait after a send starts after its end, also in a loop
   (each pass a machine state's entry). bin rises at 200 (the wait
   catches it, seen at 202: aout high 205 .. 605), at 500 (during the send: not seen)
   and at 900 (the second bit: 905 .. 1305). Waiting from the send's
   queueing (the RTL once), the rise at 500 started the second bit at 605. *)
let wait_after () =
  print_endline "after a send: a wait in a loop starts at its end";
  let p = program "wait_after" [ place P.wait_afterer P.[ aout => uo 0; bin => ui 0 ] ] in
  let bn = bench [ p ] [ ("a", [ (0, uo 0) ]); ("b", [ (0, ui 0) ]) ] in
  let c = chip bn 0 in
  drive bn "b" (fun cy -> if (cy >= 200 && cy < 300) || (cy >= 500 && cy < 600) || cy >= 900 then high_ else low_);
  I.start c "wait_afterer" "wait_after";
  run bn 1400;
  check_eq "a edges" show_edges [ (205, true); (605, false); (905, true); (1305, false) ] (edges bn "a")

(* r4-h3e2: a receive that continues a send's grid on our clock. ck is
   ours (40-cycle bits, low then high, read at the rise); dout's port
   drives it (clock-out), din's (a ui pin) has none. The command 0110 is 4
   bits; the answer A5 (LSB first) follows at once, each bit changed after
   a clock fall, as a target would. On the RTL the receive ran on din's
   port: at once (reading the command's own bits), its clock words on a
   port that does not drive ck (the chip routes ck from dout's). *)
let oc_answer () =
  print_endline "our clock: a receive continuing a send (rx on an input pin)";
  let p = program "oc_answer" [ place P.oc_master P.[ ck => uo 0; dout => uo 1; din => ui 0 ] ] in
  let bn = bench [ p ] [ ("ck", [ (0, uo 0) ]); ("dout", [ (0, uo 1) ]); ("din", [ (0, ui 0) ]) ] in
  let c = chip bn 0 in
  let bits = lsb_bits 8 0xA5 in
  let falls = ref 0 and prev = ref false in
  drive bn "din" (fun _ ->
      let v = match bn.last.(net bn "ck") with Some v -> v | None -> false in
      if !prev && not v then incr falls;
      prev := v;
      (* bit k of the answer from the fall after the command's 4th rise *)
      let k = !falls - 4 in
      if k >= 0 && k < List.length bits then Some { I.value = List.nth bits k; enable = true } else low_);
  I.start c "oc_master" "cmd_answer";
  run bn 1200;
  check_eq "status" show_status_ I.Done (I.status c "oc_master");
  check_eq "got" show_hexes [ 0xA5 ] (drain c "oc_master" "got")

(* ---------------- push-pull conflict ---------------- *)

(* pp_a drives high from 1 (wire 2), releases at 102 (wire 103); pp_b
   drives low from 51 (wire 52), releases at 152 (wire 153). Both enabled
   on the wire in 52 .. 102: a conflict, set as the outputs of cycle 52 are
   worked out (in cycle 51); pp_a, first in chip order, drives: high. Then
   pp_b alone (low) until 153. *)
let push_pull () =
  print_endline "push-pull: two inouts on one uio pin";
  let p = program "pp" [ place P.pp_a P.[ io => uio 0 ]; place P.pp_b P.[ io => uio 0 ] ] in
  let bn = bench [ p ] [ ("io", [ (0, uio 0) ]) ] in
  let c = chip bn 0 in
  I.start c "pp_a" "drive_a";
  I.start c "pp_b" "drive_b";
  run bn 51;
  check "no conflict through cycle 50" (not (I.conflict c (uio 0)));
  run bn 1;
  check "conflict after cycle 51" (I.conflict c (uio 0));
  run bn 70;
  check "still set at 122 (sticky)" (I.conflict c (uio 0));
  I.clear_conflict c (uio 0);
  run bn 100;
  check "cleared, none since" (not (I.conflict c (uio 0)));
  check_eq "io edges (pp_a wins the overlap)" show_edges [ (103, false); (153, true) ] (edges bn "io")

(* ---------------- frame buffers ---------------- *)

(* A 64-word from_host FIFO (a frame buffer) streamed 4 words after a 0.
   S = 0: bit k issued at 20k. abort pulses on the wire in 100 .. 109,
   seen 102: the ~on cuts the send in 103 (its takes rewind: 4 words stay),
   Cut: hold 100 (S = 104, E = 203), goto (204), the send again (S = 205):
   bit k on the wire at 206 + 20k, the frame's last (bit 32) at 846 ..
   865 (issued 845); the words leave once it ends, at its last bit's
   read: 845 + 10 = 855 (a bit nobody reads: its read point as issued,
   ambiguity 2 of the first version). The receiver (started at 150) reads the 4 words into a 64-word
   to_host frame buffer. *)
let frame_buffer () =
  print_endline "frame buffers: a stream cut off, its words sent again";
  let a = program "fb_tx" [ place P.fb_sender P.[ tx => uo 0; abort => ui 0 ] ] in
  let b = program "fb_rx" [ place P.fb_receiver P.[ rx => ui 0 ] ] in
  let bn = bench [ a; b ] [ ("tx", [ (0, uo 0); (1, ui 0) ]); ("abort", [ (0, ui 0) ]) ] in
  let ca = chip bn 0 and cb = chip bn 1 in
  drive bn "abort" (fun cy -> if cy >= 100 && cy < 110 then high_ else low_);
  List.iter (fun v -> ignore (I.push ca "fb_sender" "fb_out" (bits 8 v))) [ 0x12; 0x34; 0x56; 0x78 ];
  I.write ca "fb_sender" "words" (bits 8 4);
  I.write cb "fb_receiver" "words" (bits 8 4);
  I.start ca "fb_sender" "fb_send";
  run bn 150;
  check_eq "after the cut: 4 words stay" show_int 4 (I.level ca "fb_sender" "fb_out");
  I.start cb "fb_receiver" "fb_receive";
  run bn 705;
  check_eq "taken, not removed, through 854" show_int 4 (I.level ca "fb_sender" "fb_out");
  run bn 1;
  check_eq "removed in 855, as the frame ends" show_int 0 (I.level ca "fb_sender" "fb_out");
  run bn 200;
  check_eq "sender" show_status I.Done (I.status ca "fb_sender");
  check_eq "received" show_hexes [ 0x12; 0x34; 0x56; 0x78 ] (drain cb "fb_receiver" "fb_in");
  check_eq "first tx fall of the second send" show_edges [ (206, false) ] (List.filteri (fun i _ -> i = 0) (edges_from bn "tx" 150))

(* ---------------- stable, ~elapsed ---------------- *)

(* len := plen (0); the wait's setup stores its run-time stable length (1),
   S = 2, SL = 30. a high on the wire from 100, seen 102: cnt 30 at 131,
   the wait acts in 132; push 1 (133). f := vdd (134): written there, so
   cnt is 1 in 135; the wait (S = 135) acts at 185 (cnt 50 at 184); push 2
   (186). f := vdd again (187), hold 20 (188 .. 207), f := vdd (208): a
   store of the same value restarts it, so the last wait (S = 209) acts in
   259, not at once; push 3 (260).
   ~elapsed: wait (rises a) from 261: a falls at 300, rises at 400 (seen
   402, acts 403): e1 = 403 - 259 = 144; wait (falls a): the fall at 437
   acts in 440: e2 = 37, the pulse; hold 100 (441 .. 540); the rise at 600
   (acts 603): 63 cycles, into 4 bits: 15. *)
let timers () =
  print_endline "stable (run-time length, restart on a store), ~elapsed";
  let p = program "timer" [ place P.timer P.[ a => ui 0 ] ] in
  let bn = bench [ p ] [ ("a", [ (0, ui 0) ]) ] in
  let c = chip bn 0 in
  drive bn "a" (fun cy ->
      if (cy >= 100 && cy < 300) || (cy >= 400 && cy < 437) || cy >= 600 then high_ else low_);
  I.write c "timer" "plen" (bits 16 30);
  I.start c "timer" "timers";
  let log = ref [] in
  for cy = 0 to 699 do
    let before = I.level c "timer" "log" in
    step bn;
    if I.level c "timer" "log" > before then log := (cy, List.hd (List.rev (drain c "timer" "log"))) :: !log
  done;
  check_eq "log (cycle, entry)" (fun l -> String.concat " " (List.map (fun (c, v) -> Printf.sprintf "%d:%d" c v) l))
    [ (133, 1); (186, 2); (260, 3) ] (List.rev !log);
  check_eq "e1" show_int 144 (int (I.read c "timer" "e1"));
  check_eq "e2" show_int 37 (int (I.read c "timer" "e2"));
  check_eq "e3 (saturated)" show_int 15 (int (I.read c "timer" "e3"));
  check_eq "done" show_status I.Done (I.status c "timer")

(* r3-g: stables longer than one condition entry holds (4095 x 256
   cycles), which the barrel counts in software (barrel_lower
   soft_stable). lv := vdd in 0 (cnt 1 in 1): the stable of 2000000 holds
   from 2000000, though its wait starts at 1200001 (after the hold), and
   acts in 2000001; its drive lands as the run ends (2000002) and the wire
   follows. la high from 1900000 (100000 cycles of run as the second wait
   starts), low for 10 cycles from 2500000, high again from 2500010 (seen
   2500012): stable 1100000 at 3600011, acts in 3600012. la low for 100
   cycles from 3700000; high from 3700100 (seen 3700102), so the third
   stable starts low: 4800101, acts in 4800102. Each lq change is 3
   cycles after its wait acts; the last falls as the transaction ends
   (pins rest low). *)
let long_stable () =
  print_endline "stable past one condition entry (vars: after a long hold; pins: a break, a start low)";
  let p = program "long_timer" [ place P.long_timer P.[ la => ui 0; lq => uo 0 ] ] in
  (* the barrel (e2e): count the pins' 1100000 in software too (past one
     entry, not only past a chain of 4), as its image is built here *)
  let keep = !Protodsl.Cond_net.soft_pins_from in
  Protodsl.Cond_net.soft_pins_from := 1_048_320;
  let bn = Fun.protect ~finally:(fun () -> Protodsl.Cond_net.soft_pins_from := keep) (fun () -> bench [ p ] [ ("la", [ (0, ui 0) ]); ("lq", [ (0, uo 0) ]) ]) in
  let c = chip bn 0 in
  drive bn "la" (fun cy ->
      if (cy >= 1_900_000 && cy < 2_500_000) || (cy >= 2_500_010 && cy < 3_700_000) || cy >= 3_700_100 then high_ else low_);
  I.start c "long_timer" "long_waits";
  run bn 4_900_000;
  check_eq "lq" show_edges [ (2_000_004, true); (3_600_015, false); (4_800_105, true); (4_801_105, false) ] (edges bn "lq");
  check_eq "done" show_status I.Done (I.status c "long_timer")

(* ---------------- SPI mode 1: the release at S2 ---------------- *)

(* Ambiguity 6 of the first version. Mode 1: the target changes MISO on
   SCK's rise and the controller reads on the fall; after the last bit
   SCK rests low, so no change edge follows. The second revision released
   the target's tx then only on a cut-off (proto.mli Lines: End; isa.ml 5
   "none if the other side's clock makes no change edge") while S2 made
   the next timed step wait for it: a real deadlock, [reply]'s hold never
   started (this test checked that). The third revision (proto.mli End,
   isa.ml 5: Release): tx releases as the next timed step that does not
   continue the grid, or the end, reaches S2. So the hold's S2 releases
   MISO and the hold runs at once.

   Controller: drive c_cs low (0), hold 10 (S = 1: CS low on the wire at
   2), the receive's S = 11: bit k rises at 11 + 12k (wire + 1), falls at
   17 + 12k, read at 20 + 12k; the clock rests low from the next first
   edge, 107; hold 10 (E = 116), CS high (117; hold S = 118, wire 119).
   Target: the fall of CS seen at 4, the wait acts in 5, the send's S = 6:
   bit 0 changes at once (no change edge yet: wire 7), bit k at the rise
   seen at 14 + 12k (wire 15 + 12k: 27 for bit 1). tb = 0xA4 = 1010 0100:
   its last bit 0 holds MISO low. *)
let spi_mode1 () =
  print_endline "spi mode 1 target: a timed step after a send releases MISO at its S2 (ambiguity 6)";
  let case tr =
    let a = program "m1c" [ place P.mode1_controller P.[ c_sck => uo 0; c_cs => uio 0; c_miso => ui 0 ] ] in
    let b = program "m1t" [ place P.mode1_target P.[ sck => ui 0; cs_n => ui 1; miso => uo 0 ] ] in
    let bn = bench [ a; b ] [ ("sck", [ (0, uo 0); (1, ui 0) ]); ("cs_n", [ (0, uio 0); (1, ui 1) ]); ("miso", [ (1, uo 0); (0, ui 0) ]) ] in
    twin bn 0 1;
    let ca = chip bn 0 and cb = chip bn 1 in
    I.write cb "mode1_target" "tb" (bits 8 0xA4);
    I.start ca "mode1_controller" "xfer";
    I.start cb "mode1_target" tr;
    (bn, ca, cb)
  in
  let bn, ca, cb = case "reply" in
  (* bit 7's fall on the wire at 102, seen 104: the send's last read (E);
     push 1 in 105; the hold reaches S2 in 106: MISO released (idle high)
     then, on the wire at 107; the hold's S = 106, E = 110; push 2 in 111;
     the end at 112 *)
  run bn 105;
  check_eq "no push through 104" show_int 0 (I.level cb "mode1_target" "tlog");
  run bn 1;
  check_eq "push 1 in 105" show_int 1 (I.level cb "mode1_target" "tlog");
  run bn 6;
  check_eq "push 2 by 111" show_int 2 (I.level cb "mode1_target" "tlog");
  check_eq "target busy through 111" show_status I.Busy (I.status cb "mode1_target");
  run bn 1;
  check_eq "target done in 112" show_status I.Done (I.status cb "mode1_target");
  run bn (5000 - 113);
  check_eq "controller" show_status I.Done (I.status ca "mode1_controller");
  check_eq "controller read" show_hex 0xA4 (int (I.read ca "mode1_controller" "cr"));
  check_eq "target: pushed 1, 2" show_ints [ 1; 2 ] (drain cb "mode1_target" "tlog");
  check_eq "miso: bits, then released at the hold's S2 (wire 107)" show_edges
    [ (27, false); (39, true); (51, false); (75, true); (87, false); (107, true) ]
    (edges bn "miso");
  check_eq "sck: bit 7 (rise 96, fall 102), then rests low" show_edges [ (90, false); (96, true); (102, false) ]
    (edges_from bn "sck" 90);
  (* with the ~on: the same (CS high comes at 119, after the end) *)
  let bn, _, cb = case "reply_on" in
  run bn 5000;
  check_eq "reply_on: pushed 1, 2" show_ints [ 1; 2 ] (drain cb "mode1_target" "tlog");
  check_eq "reply_on: miso idle from 107" show_edges [ (107, true) ] (edges_from bn "miso" 100);
  check_eq "reply_on: done" show_status I.Done (I.status cb "mode1_target")

(* fi: low from 40, toggles at 100, 180, 260 .. (80 apart) to 900: the
   follower starts after it is low and is done by 700 *)
let follow () =
  print_endline "Seg Follow: fo follows fi (the core version), low 50 between";
  let p = program "follow" [ place P.follower P.[ fo => uo 0; fi => ui 0 ] ] in
  let bn = bench [ p ] [ ("fi", [ (0, ui 0) ]); ("fo", [ (0, uo 0) ]) ] in
  let c = chip bn 0 in
  drive bn "fi" (fun cy -> if cy < 40 || cy >= 900 then high_ else if ((cy - 20) / 80) mod 2 = 0 then high_ else low_);
  I.start c "follower" "follow";
  run bn 700;
  check_eq "done by 700" show_status I.Done (I.status c "follower")

let tests =
  [ ("follow", follow); ("nrzi", nrzi); ("hunt", hunt); ("until", until); ("monitored", monitored); ("monitored_held", monitored_held); ("monitored_into", monitored_into); ("stream_one", stream_one);
    ("send_into", send_into); ("stuffing", stuffing);
    ("stop_bit", stop_bit); ("push_pull", push_pull); ("frame_buffer", frame_buffer); ("timers", timers); ("long_stable", long_stable);
    ("spi_mode1", spi_mode1); ("manchester", manchester); ("lanes", lanes);
    ("od_fall", od_fall); ("after_send", after_send); ("wait_after", wait_after); ("oc_answer", oc_answer) ]
