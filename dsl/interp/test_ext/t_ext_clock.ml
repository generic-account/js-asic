(* lang-ext (clock): each construct against a partner (docs/studies/lang-ext.md
   F4). Cycle conventions as dsl/interp/test/t_paths.ml: what an engine
   issues in n is on the wire in n + 1; it sees the wire of n - 2 in n. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let ( => ) = Proto.( => )
let place = Proto.place
let ui = Proto.ui and uo = Proto.uo and uio = Proto.uio
let low_ = Some { I.value = false; enable = true }
let high_ = Some { I.value = true; enable = true }

(* A net's level on the wire in cycle [c] (before the cycle being stepped),
   from its edges; [init] before the first. *)
let level_at ?(init = true) bn name c =
  List.fold_left (fun v (t, l) -> if t <= c then l else v) init (edges bn name)

let rises l = List.filter_map (fun (c, v) -> if v then Some c else None) l
let falls l = List.filter_map (fun (c, v) -> if v then None else Some c) l

module P = struct
  open Protodsl.Proto

  (* ---- clocked ~read: a strobe-high read window (HD44780-like) ---- *)
  let%pin e = output and db = input
  let%var got = bits 8

  let strobe ?read () =
    line ~rx:db (Timing.clocked ~sample:Fall ~idle:low ~t_low:(cycles 20) ~t_high:(cycles 30) ?read e)

  let%transaction read_at = [ receive (strobe ~read:(cycles 20) ()) [ field got ] ]
  let%transaction read_edge = [ receive (strobe ()) [ field got ] ]
  let%process strobe_reader = [ read_at; read_edge ]

  (* ---- park: RFFE-like bus park on our clock, then the other side answers ---- *)
  let%pin sclk = output and sdata = inout
  let%param cmd = bits 8
  let%var answer = bits 4

  let rffe = line ~tx:sdata ~rx:sdata (Timing.clocked ~sample:Fall ~idle:low ~t_low:(cycles 10) ~t_high:(cycles 10) sclk)

  let%transaction park_read = [ send rffe [ field cmd; park gnd ]; receive rffe [ field answer ] ]
  let%process parker = [ park_read ]

  (* park on a period line: released at the read point *)
  let%pin pio = inout
  let pline = line ~tx:pio (Timing.period (cycles 20))
  let%transaction park_period = [ send pline [ reserved vdd; park gnd; reserved vdd ] ]
  let%process period_parker = [ park_period ]

  (* the same on a 40-cycle line (the barrel: each part 16 cycles or more) *)
  let pline40 = line ~tx:pio (Timing.period (cycles 40))
  let%transaction park_period40 = [ send pline40 [ reserved vdd; park gnd; reserved vdd ] ]
  let%process period_parker40 = [ park_period40 ]

  (* ---- ~sample:Both: DDR, our clock to their clock and back ---- *)
  let%pin dck = output and dout = output and din = input
  let%pin cki = input and dxo = output and dxi = input
  let%param word = bits 16
  let%var wgot = bits 16

  let ddr_out = line ~tx:dout (Timing.clocked ~sample:Both ~t_hold:(cycles 3) ~t_low:(cycles 10) ~t_high:(cycles 10) dck)
  let ddr_in = line ~rx:din (Timing.clocked ~sample:Both ~t_low:(cycles 10) ~t_high:(cycles 10) dck)
  let their_in = line ~rx:dxi (Timing.clocked_by ~sample:Both ~min_period:(cycles 20) cki)
  let their_out = line ~tx:dxo (Timing.clocked_by ~sample:Both ~min_period:(cycles 20) cki)

  let%transaction ddr_send = [ send ddr_out [ field word ] ]
  let%transaction ddr_receive = [ receive ddr_in [ field wgot ] ]
  let%process ddr_master = [ ddr_send; ddr_receive ]

  let%transaction ddr_take = [ receive their_in [ field wgot ] ]
  let%transaction ddr_give = [ send their_out [ field word ] ]
  let%process ddr_slave = [ ddr_take; ddr_give ]

  (* ---- clocked_by ~preload: a PS/2-like host ---- *)
  let%pin kclk = open_drain and kdat = open_drain
  let%param byte = bits 8

  let ps2 ~preload = line ~tx:kdat ~bit_order:Lsb_first (Timing.clocked_by ~preload ~sample:Rise ~min_period:(cycles 40) kclk)

  let request ~preload = [ drive kclk low; hold (cycles 50); drive kclk released; hold (cycles 5); send (ps2 ~preload) [ reserved gnd; field byte; reserved vdd ] ]
  let%transaction host_send = request ~preload:true
  let%transaction host_send_late = request ~preload:false
  let%process ps2_host = [ host_send; host_send_late ]
  (* the preloaded send alone (the RTL: the request's hold above is v1's
     ADDT now+, ~20 cycles long on a 1-thread barrel, outside kclk's
     5-cycle edge tolerance); the device starts clocking on the start bit *)
  let%transaction host_send_pre = [ send (ps2 ~preload:true) [ reserved gnd; field byte; reserved vdd ] ]
  let%process ps2_host_pre = [ host_send_pre ]

  (* ---- field ~order ---- *)
  let%pin otx = output and orx = input
  let%param a8 = bits 8 and b8 = bits 8
  let%var r16 = bits 16 and ra = bits 8 and rb = bits 8

  let o_tx = line ~tx:otx (Timing.period (cycles 20))
  let o_rx = line ~rx:orx (Timing.period (cycles 20))
  let%transaction order_send = [ send o_tx [ reserved gnd; field ~order:Lsb_first a8; field b8 ] ]
  let%transaction order_plain = [ wait (falls orx); receive o_rx [ reserved gnd; field r16 ] ]
  let%transaction order_both = [ wait (falls orx); receive o_rx [ reserved gnd; field ~order:Lsb_first ra; field rb ] ]
  let%process order_sender = [ order_send ]
  let%process order_receiver = [ order_plain; order_both ]

  (* the same for the RTL (e2e/test_ext): both sides started at cycle 0
     (the RTL host's start after it is late by its own latency), a 4-bit
     preamble (a fresh receive's 1-bit first word overruns on the barrel) *)
  let pre4 = of_int ~width:4 0b0101
  let%transaction order_send0 = [ send o_tx [ reserved pre4; field ~order:Lsb_first a8; field b8 ] ]
  let%transaction order_plain0 = [ wait (falls orx); receive o_rx [ reserved pre4; field r16 ] ]
  let%transaction order_both0 = [ wait (falls orx); receive o_rx [ reserved pre4; field ~order:Lsb_first ra; field rb ] ]
  let%process order_sender0 = [ order_send0 ]
  let%process order_receiver0 = [ order_plain0; order_both0 ]

  (* ---- line ~de: RS-485 ---- *)
  let%pin rs_tx = output and rs_rx = input and rs_de = output
  let%var ack = bits 1

  let rs485 = line ~tx:rs_tx ~rx:rs_rx ~de:rs_de (Timing.period (cycles 20))
  let%transaction rs_send = [ send rs485 [ field b8 ] ]
  let%transaction rs_send_ack = [ send rs485 [ field b8; by_receiver [ field ack ] ] ]
  let%process rs_node = [ rs_send; rs_send_ack ]

  (* three items (a start delay on the barrel: DE and tx from one @T) *)
  let rs485s = line ~tx:rs_tx ~de:rs_de (Timing.period (cycles 40))
  let%transaction rs_send2 = [ send rs485s [ reserved gnd; field b8; field b8 ] ]
  let%process rs_node2 = [ rs_send2 ]

  (* ---- clocked_by ~release_at_edge: an SMBus-like target's ACK ---- *)
  let%pin scl = input and sda = open_drain
  let%var tb = bits 8

  let target ~release_at_edge = line ~tx:sda ~rx:sda (Timing.clocked_by ~release_at_edge ~sample:Rise ~min_period:(cycles 40) scl)
  let ack_then_wait ~release_at_edge = [ receive (target ~release_at_edge) [ field tb; by_receiver [ reserved gnd ] ]; hold (cycles 4) ]
  let%transaction ack_early = ack_then_wait ~release_at_edge:false
  let%transaction ack_at_edge = ack_then_wait ~release_at_edge:true
  let%process smb_target = [ ack_early; ack_at_edge ]
end

(* ---------------- clocked ~read ----------------

   E: fresh, the first (high) phase starts at once, on the wire at 1, so E
   rises at 1 + 50k and falls at 31 + 50k. The partner drives DB bit k (MSB
   first) only in [rise + 10, rise + 25), else releases it (pull-up: 1).
   ~read:20 reads the wire at rise + 20; the default reads at the fall (the
   wire the engine sees as it issues it, rise + 27): released. *)
let strobe_read () =
  print_endline "clocked ~read: a strobe-high read window";
  let a = program "strobe" [ place P.strobe_reader P.[ e => uo 0; db => ui 0 ] ] in
  let bn = bench [ a ] [ ("e", [ (0, uo 0) ]); ("db", [ (0, ui 0) ]) ] in
  let c = chip bn 0 in
  let value = 0xA5 in
  drive bn "db" (fun t ->
      let ups = rises (List.filter (fun (x, _) -> x < t) (edges bn "e")) in
      match List.rev ups with
      | r :: _ when t >= r + 10 && t < r + 25 ->
          let k = (List.length ups - 1) mod 8 in
          if (value lsr (7 - k)) land 1 = 1 then high_ else low_
      | _ -> None);
  I.start c "strobe_reader" "read_at";
  run bn 450;
  check_eq "E rises" show_ints (List.init 8 (fun k -> 1 + (50 * k))) (rises (edges bn "e"));
  check_eq "E falls" show_ints (List.init 8 (fun k -> 31 + (50 * k))) (falls (edges bn "e"));
  check_eq "read at rise + 20" show_hex value (int (I.read c "strobe_reader" "got"));
  run bn 50;
  I.start c "strobe_reader" "read_edge";
  run bn 500;
  check_eq "read at the fall: released" show_hex 0xFF (int (I.read c "strobe_reader" "got"))

(* The ~read transaction alone, from cycle 0 (the RTL's form: e2e/test_ext;
   the RTL host's later start is late by its own latency). *)
let strobe_read_rtl () =
  print_endline "clocked ~read: the read window alone";
  let a = program "strobe1" [ place P.strobe_reader P.[ e => uo 0; db => ui 0 ] ] in
  let bn = bench [ a ] [ ("e", [ (0, uo 0) ]); ("db", [ (0, ui 0) ]) ] in
  let c = chip bn 0 in
  let value = 0x96 in
  drive bn "db" (fun t ->
      let ups = rises (List.filter (fun (x, _) -> x < t) (edges bn "e")) in
      match List.rev ups with
      | r :: _ when t >= r + 10 && t < r + 25 ->
          let k = (List.length ups - 1) mod 8 in
          if (value lsr (7 - k)) land 1 = 1 then high_ else low_
      | _ -> None);
  I.start c "strobe_reader" "read_at";
  run bn 450;
  check_eq "read at rise + 20" show_hex value (int (I.read c "strobe_reader" "got"));
  check_eq "status" show_status I.Done (I.status c "strobe_reader")

(* ---------------- park ----------------

   SCLK, 10 + 10, sample Fall: bit k's high phase from wire 1 + 20k, its
   fall at 11 + 20k. cmd = 0x81: bit 7 (the last) is 1; the park bit 8
   drives low at its rise (161) and releases at its fall, 171, with the
   clock: the partner can drive from the next rise. *)
let park_test () =
  print_endline "park: RFFE-like bus park";
  let a = program "park" [ place P.parker P.[ sclk => uo 0; sdata => uio 0 ] ] in
  let bn = bench [ a ] [ ("sclk", [ (0, uo 0) ]); ("sdata", [ (0, uio 0) ]) ] in
  let c = chip bn 0 in
  (* the partner answers 0b1010 from the rise after the park, one bit a
     rising edge, 2 cycles after it on the wire *)
  drive bn "sdata" (fun t ->
      let ups = rises (List.filter (fun (x, _) -> x < t - 1) (edges bn "sclk")) in
      let k = List.length ups - 10 in
      if k >= 0 && k < 4 then if (0b1010 lsr (3 - k)) land 1 = 1 then high_ else low_ else None);
  let out = ref [] in
  let rec watch n = if n > 0 then (out := (bn.now, (I.outputs c).(I.index (uio 0))) :: !out; step bn; watch (n - 1)) in
  I.write c "parker" "cmd" (bits 8 0x81);
  I.start c "parker" "park_read";
  watch 400;
  let sclk = edges bn "sclk" in
  check_eq "SCLK falls" show_ints (List.init 13 (fun k -> 11 + (20 * k))) (falls sclk);
  (* our drive of sdata: outputs read before stepping cycle t are on the wire in t *)
  let en = List.filter_map (fun (t, (o : I.out)) -> if o.enable then Some t else None) !out in
  let last = List.fold_left max 0 en and first_low = List.fold_left (fun m (t, (o : I.out)) -> if o.enable && not o.value && t > 150 then min m t else m) max_int !out in
  check_eq "park bit driven low from its rise" show_int 161 first_low;
  check_eq "released at its fall (last driven 170)" show_int 170 last;
  check_eq "answer" show_hex 0b1010 (int (I.read c "parker" "answer"));
  check_eq "status" show_status I.Done (I.status c "parker")


(* park on a period line: bit 1 (park, 0) changes at wire 21 and releases
   at its read point, 10 into it: the wire is pulled up from 31. *)
let park_period () =
  print_endline "park: period line, released at the read point";
  let a = program "pp" [ place P.period_parker P.[ pio => uio 0 ] ] in
  let bn = bench [ a ] [ ("pio", [ (0, uio 0) ]) ] in
  let c = chip bn 0 in
  I.start c "period_parker" "park_period";
  run bn 100;
  check_eq "pio edges" show_edges [ (21, false); (31, true) ] (edges bn "pio")

(* The same at 40 cycles a bit: bit 1 changes at 41, released at 61. *)
let park_period40 () =
  print_endline "park: period line of 40, released at the read point";
  let a = program "pp40" [ place P.period_parker40 P.[ pio => uio 0 ] ] in
  let bn = bench [ a ] [ ("pio", [ (0, uio 0) ]) ] in
  let c = chip bn 0 in
  I.start c "period_parker40" "park_period40";
  run bn 200;
  check_eq "pio edges" show_edges [ (41, false); (61, true) ] (edges bn "pio");
  check_eq "status" show_status I.Done (I.status c "period_parker40")

(* ---------------- ~sample:Both ----------------

   Our clock, 10 + 10, idle low, started in 5: fresh, bit 0 is the low
   phase from at once (wire 6), bit k starts at 6 + 10k, an edge for k >= 1,
   and bit 15 ends at the edge at 166. Data changes t_hold (3) after each
   edge, so the other side, reading each bit at the edge that ends it, sees
   it settled; its own sends change as it sees our edges (3 after them on
   the wire), and we read in the middle of each phase (5 after). *)
let ddr () =
  print_endline "~sample:Both: DDR, our clock and theirs";
  let m = program "ddr_m" [ place P.ddr_master P.[ dck => uo 0; dout => uo 1; din => ui 1 ] ] in
  let s = program "ddr_s" [ place P.ddr_slave P.[ cki => ui 0; dxi => ui 2; dxo => uo 2 ] ] in
  let bn = bench [ m; s ] [ ("dck", [ (0, uo 0); (1, ui 0) ]); ("mosi", [ (0, uo 1); (1, ui 2) ]); ("miso", [ (1, uo 2); (0, ui 1) ]) ] in
  let cm = chip bn 0 and cs = chip bn 1 in
  I.write cm "ddr_master" "word" (bits 16 0xA5C3);
  I.write cs "ddr_slave" "word" (bits 16 0x3C5A);
  I.start cs "ddr_slave" "ddr_take";
  run bn 5;
  I.start cm "ddr_master" "ddr_send";
  run bn 250;
  let dck = edges bn "dck" in
  check_eq "dck edges, one a bit" show_ints (List.init 16 (fun k -> 16 + (10 * k))) (List.map fst dck);
  check_eq "their clock read it" show_hex 0xA5C3 (int (I.read cs "ddr_slave" "wgot"));
  check_eq "master done" show_status I.Done (I.status cm "ddr_master");
  I.start cs "ddr_slave" "ddr_give";
  run bn 5;
  I.start cm "ddr_master" "ddr_receive";
  run bn 250;
  check_eq "our clock read theirs" show_hex 0x3C5A (int (I.read cm "ddr_master" "wgot"));
  check_eq "slave done" show_status I.Done (I.status cs "ddr_slave")

(* ---------------- clocked_by ~preload ----------------

   The host holds the clock low, releases it, and sends. The device (a
   model) waits for the clock high and data low (the start bit, a request
   to send), then clocks: low from c0 + 10 + 40k, high from c0 + 30 + 40k;
   the host changes a bit at each fall and the device reads it as the
   clock rises: the 8 data bits, then the stop bit. With ~preload the
   start bit is on the wire as the send starts; without, the host waits
   for a falling edge that the device never makes. *)
let ps2_device bn c0 t =
  match !c0 with
  | None ->
      if t > 60 && level_at bn "kclk" (t - 1) && not (level_at bn "kdat" (t - 1)) then c0 := Some t;
      None
  | Some s ->
      let k = (t - s - 10) / 40 and r = (t - s - 10) mod 40 in
      if t - s >= 10 && k < 11 && r < 20 then low_ else None

let ps2 () =
  print_endline "clocked_by ~preload: a PS/2-like host";
  let a = program "ps2" [ place P.ps2_host P.[ kclk => uio 0; kdat => uio 1 ] ] in
  let bn = bench [ a ] [ ("kclk", [ (0, uio 0) ]); ("kdat", [ (0, uio 1) ]) ] in
  let c = chip bn 0 in
  let c0 = ref None in
  drive bn "kclk" (ps2_device bn c0);
  I.write c "ps2_host" "byte" (bits 8 0x5A);
  I.start c "ps2_host" "host_send";
  run bn 600;
  let s = Option.value !c0 ~default:0 in
  let read k = level_at bn "kdat" (s + 30 + (40 * k)) in
  let got = List.init 9 read in
  check "device saw the start bit" (!c0 <> None);
  check_eq "bits read (0x5A LSB first, stop)" show_ints
    (List.map Bool.to_int (List.init 8 (fun i -> (0x5A lsr i) land 1 = 1) @ [ true ]))
    (List.map Bool.to_int got);
  check_eq "host done" show_status I.Done (I.status c "ps2_host");
  (* without ~preload: the start bit waits for a fall that never comes *)
  let b2 = bench [ a ] [ ("kclk", [ (0, uio 0) ]); ("kdat", [ (0, uio 1) ]) ] in
  let c2 = chip b2 0 and c0' = ref None in
  drive b2 "kclk" (ps2_device b2 c0');
  I.write c2 "ps2_host" "byte" (bits 8 0x5A);
  I.start c2 "ps2_host" "host_send_late";
  run b2 600;
  check "no preload: no start bit" (!c0' = None);
  check_eq "no preload: still waiting" show_status I.Busy (I.status c2 "ps2_host")

(* ~preload alone (the RTL: e2e/test_ext; ps2_host's second transaction
   waits forever by design) *)
let ps2_pre () =
  print_endline "clocked_by ~preload: a PS/2-like host, the preloaded send alone";
  let a = program "ps2p" [ place P.ps2_host_pre P.[ kclk => uio 0; kdat => uio 1 ] ] in
  let bn = bench [ a ] [ ("kclk", [ (0, uio 0) ]); ("kdat", [ (0, uio 1) ]) ] in
  let c = chip bn 0 in
  let c0 = ref None in
  drive bn "kclk" (ps2_device bn c0);
  I.write c "ps2_host_pre" "byte" (bits 8 0x5A);
  I.start c "ps2_host_pre" "host_send_pre";
  run bn 600;
  let s = Option.value !c0 ~default:0 in
  let got = List.init 9 (fun k -> level_at bn "kdat" (s + 30 + (40 * k))) in
  check "device saw the start bit" (!c0 <> None);
  check_eq "bits read (0x5A LSB first, stop)" show_ints
    (List.map Bool.to_int (List.init 8 (fun i -> (0x5A lsr i) land 1 = 1) @ [ true ]))
    (List.map Bool.to_int got);
  check_eq "host done" show_status I.Done (I.status c "ps2_host_pre")

(* ---------------- field ~order ----------------

   a8 = 0x01 sent LSB first on an MSB-first line, then b8 = 0x80: the wire
   carries 0x8080 after the start bit. *)
let order () =
  print_endline "field ~order: an LSB-first field on an MSB-first line";
  let a = program "o_tx" [ place P.order_sender P.[ otx => uo 0 ] ] in
  let b = program "o_rx" [ place P.order_receiver P.[ orx => ui 0 ] ] in
  let run_one rx =
    let bn = bench [ a; b ] [ ("o", [ (0, uo 0); (1, ui 0) ]) ] in
    let ca = chip bn 0 and cb = chip bn 1 in
    I.write ca "order_sender" "a8" (bits 8 0x01);
    I.write ca "order_sender" "b8" (bits 8 0x80);
    I.start cb "order_receiver" rx;
    run bn 2;
    I.start ca "order_sender" "order_send";
    run bn 500;
    cb
  in
  let cb = run_one "order_plain" in
  check_eq "read as one MSB-first word" show_hex 0x8080 (int (I.read cb "order_receiver" "r16"));
  let cb = run_one "order_both" in
  check_eq "read back in its own order" show_hex 0x01 (int (I.read cb "order_receiver" "ra"));
  check_eq "and the next" show_hex 0x80 (int (I.read cb "order_receiver" "rb"))

(* The same, the RTL's form (P.order_send0): the preamble 0101 from wire
   1, a8 LSB first from 81, b8 from 241. *)
let order_rtl () =
  print_endline "field ~order: the same, both sides from cycle 0";
  let a = program "o_tx0" [ place P.order_sender0 P.[ otx => uo 0 ] ] in
  let b = program "o_rx0" [ place P.order_receiver0 P.[ orx => ui 0 ] ] in
  let run_one rx =
    let bn = bench [ a; b ] [ ("o", [ (0, uo 0); (1, ui 0) ]) ] in
    let ca = chip bn 0 and cb = chip bn 1 in
    I.write ca "order_sender0" "a8" (bits 8 0x01);
    I.write ca "order_sender0" "b8" (bits 8 0x80);
    I.start cb "order_receiver0" rx;
    I.start ca "order_sender0" "order_send0";
    run bn 500;
    check_eq (rx ^ ": sender done") show_status I.Done (I.status ca "order_sender0");
    (bn, cb)
  in
  let bn, cb = run_one "order_plain0" in
  check_eq "wire" show_edges [ (1, false); (21, true); (41, false); (61, true); (101, false); (241, true); (261, false); (401, true) ] (edges bn "o");
  check_eq "read as one MSB-first word" show_hex 0x8080 (int (I.read cb "order_receiver0" "r16"));
  let _, cb = run_one "order_both0" in
  check_eq "read back in its own order" show_hex 0x01 (int (I.read cb "order_receiver0" "ra"));
  check_eq "and the next" show_hex 0x80 (int (I.read cb "order_receiver0" "rb"))

(* ---------------- line ~de ----------------

   A period line of 20: bit k changes on the wire at 1 + 20k. 0x0F: tx
   falls at 1, rises at 81; it releases (idle high) at 161, with DE. With
   a by_receiver bit after it, DE falls at that bit's change (161); the
   partner leaves rx high. *)
let rs485 () =
  print_endline "line ~de: an RS-485 driver enable";
  let a = program "rs" [ place P.rs_node P.[ rs_tx => uo 0; rs_rx => ui 0; rs_de => uo 1 ] ] in
  let one tr =
    let bn = bench [ a ] [ ("tx", [ (0, uo 0) ]); ("rx", [ (0, ui 0) ]); ("de", [ (0, uo 1) ]) ] in
    let c = chip bn 0 in
    I.write c "rs_node" "b8" (bits 8 0x0F);
    I.start c "rs_node" tr;
    run bn 300;
    check_eq (tr ^ " status") show_status I.Done (I.status c "rs_node");
    bn
  in
  let bn = one "rs_send" in
  check_eq "tx" show_edges [ (1, false); (81, true) ] (edges bn "tx");
  check_eq "de: from the first bit to the release" show_edges [ (1, true); (161, false) ] (edges bn "de");
  let bn = one "rs_send_ack" in
  check_eq "de: low in the other side's bit" show_edges [ (1, true); (161, false) ] (edges bn "de")

(* Three items on a 40-cycle line: the start bit and 0x0F 0x0F, 17 bits
   from wire 1; tx at idle (high) after its last bit, at 681, as DE falls. *)
let rs485_lead () =
  print_endline "line ~de: three items";
  let a = program "rs2" [ place P.rs_node2 P.[ rs_tx => uo 0; rs_de => uo 1 ] ] in
  let bn = bench [ a ] [ ("tx", [ (0, uo 0) ]); ("de", [ (0, uo 1) ]) ] in
  let c = chip bn 0 in
  I.write c "rs_node2" "b8" (bits 8 0x0F);
  I.start c "rs_node2" "rs_send2";
  run bn 800;
  check_eq "status" show_status I.Done (I.status c "rs_node2");
  check_eq "tx" show_edges [ (1, false); (201, true); (361, false); (521, true) ] (edges bn "tx");
  check_eq "de" show_edges [ (1, true); (681, false) ] (edges bn "de")

(* ---------------- clocked_by ~release_at_edge ----------------

   The controller (a model) clocks 9 bits, SCL low 20, high 20, from 0: it
   falls at 20 + 40k and rises at 40 + 40k; it drives SDA 0x5A (MSB first)
   from each fall, then releases it (340) for the ACK. The target's ACK
   (bit 8) is driven from the fall at 340 (seen 342, on the wire 343); bit
   8 is read at the rise at 360. Without ~release_at_edge the hold after
   the receive releases it at once (on the wire 364, while SCL is high: a
   STOP on I2C); with it, at the next fall (380, seen 382, wire 383). *)
let smbus () =
  print_endline "clocked_by ~release_at_edge: a target's ACK";
  let a = program "smb" [ place P.smb_target P.[ scl => ui 0; sda => uio 0 ] ] in
  let one tr =
    let bn = bench [ a ] [ ("scl", [ (0, ui 0) ]); ("sda", [ (0, uio 0) ]) ] in
    let c = chip bn 0 in
    drive bn "scl" (fun t -> if t < 20 then high_ else if t < 400 && (t - 20) mod 40 < 20 then low_ else high_);
    drive bn "sda" (fun t ->
        let k = (t - 20) / 40 in
        if t >= 21 && k < 8 then if (0x5A lsr (7 - k)) land 1 = 1 then None else low_ else None);
    I.start c "smb_target" tr;
    run bn 450;
    check_eq (tr ^ " byte") show_hex 0x5A (int (I.read c "smb_target" "tb"));
    check_eq (tr ^ " status") show_status I.Done (I.status c "smb_target");
    List.filter (fun (t, _) -> t > 330) (edges bn "sda")
  in
  check_eq "default: released as the hold starts (SCL high)" show_edges [ (340, true); (343, false); (364, true) ] (one "ack_early");
  check_eq "~release_at_edge: at the next fall" show_edges [ (340, true); (343, false); (383, true) ] (one "ack_at_edge")

let tests : (string * (unit -> unit)) list =
  [ ("strobe_read", strobe_read); ("strobe_read_rtl", strobe_read_rtl); ("park", park_test); ("park_period", park_period); ("park_period40", park_period40); ("ddr", ddr); ("ps2_preload", ps2); ("ps2_pre", ps2_pre);
    ("field_order", order); ("field_order_rtl", order_rtl); ("rs485_de", rs485); ("rs485_de_lead", rs485_lead); ("release_at_edge", smbus) ]
