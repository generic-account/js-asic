(* lang-ext (alpha): each construct against a partner (docs/studies/lang-ext.md).
   As in dsl/interp/test: what an engine issues in n is on the wire in n + 1;
   it sees the wire of n - 2 in n. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let ( => ) = Proto.( => )
let place = Proto.place
let ui = Proto.ui and uo = Proto.uo and uio = Proto.uio
let low_ = Some { I.value = false; enable = true }
let high_ = Some { I.value = true; enable = true }
let msb n v = List.init n (fun i -> (v lsr (n - 1 - i)) land 1 = 1)
let lsb n v = List.init n (fun i -> (v lsr i) land 1 = 1)

(* The edges of a wire that has [cells] (first first) of [len] cycles each
   from cycle [at], from [idle]. *)
let cell_edges ~at ~len ~idle cells =
  let _, es =
    List.fold_left
      (fun (prev, acc) (i, c) -> (c, if c <> prev then (at + (i * len), c) :: acc else acc))
      (idle, [])
      (List.mapi (fun i c -> (i, c)) cells)
  in
  List.rev es

(* Segments (level, cycles) from [at] as edges, from [idle]. *)
let seg_edges ~at ~idle segs =
  let _, _, es =
    List.fold_left (fun (t, prev, acc) (l, n) -> (t + n, l, if l <> prev then (t, l) :: acc else acc)) (at, idle, []) segs
  in
  List.rev es

(* Biphase mark from state 0 (low): every bit starts with a change, a 1
   changes again in its middle. *)
let bmc bits =
  let _, cells =
    List.fold_left
      (fun (lv, acc) b ->
        let a = not lv in
        let c = if b then not a else a in
        (c, acc @ [ a; c ]))
      (false, []) bits
  in
  cells

module P = struct
  open Protodsl.Proto

  type err = Bad

  let%pin tx = output and rx = input
  let%param b = bits 8 and b2 = bits 8
  let%var r = bits 8 and r2 = bits 8 and k = bits 2
  let%to_host got = bits 8

  (* ---- biphase mark ---- *)
  let bmc_tx = line ~tx ~idle:low ~coding:Coding.biphase_mark (Timing.period (cycles 32))
  let bmc_rx = line ~rx ~idle:low ~coding:Coding.biphase_mark (Timing.period (cycles 32))
  let%transaction bmc_send = [ send bmc_tx [ field b; field b2 ] ]
  let%transaction bmc_send_bad = [ send bmc_tx [ field b; cells "00"; field b2 ] ]
  let%transaction bmc_receive =
    [ wait (rises rx);
      receive bmc_rx [ coded ~else_:[ push got r; push got (of_int ~width:8 0xEE); fail Bad ] [ field r; field r2 ] ];
      push got r;
      push got r2 ]

  let%process bmc_sender = [ bmc_send; bmc_send_bad ]
  let%process bmc_receiver = [ bmc_receive ]

  (* ---- an alphabet with a sync, read by lengths ---- *)
  let s0 = [ (high, cycles 8); (low, cycles 24) ]
  let s1 = [ (high, cycles 24); (low, cycles 8) ]
  let sync = [ (high, cycles 8); (low, cycles 248) ]
  let trit = Timing.pulses ~zero:s0 ~one:s1 ~others:[ sync ] ~tol:(cycles 4) ()
  let s_tx = line ~tx ~idle:low ~bit_order:Msb_first trit
  let s_rx = line ~rx ~idle:low ~bit_order:Msb_first trit
  let%param n4 = bits 4 and kk = bits 2
  let%var r4 = bits 4

  let%transaction s_send = [ send s_tx [ sym sync; field n4; syms ~into:kk [ s0; s1; sync ]; sym sync ] ]
  let%transaction s_receive =
    [ receive s_rx
        [ coded ~else_:[ push got (of_int ~width:8 0xEE); fail Bad ]
            [ sym ~else_:[ push got (of_int ~width:8 0xE1); fail Bad ] sync;
              field r4;
              syms ~into:k ~else_:[ push got (of_int ~width:8 0xE2); fail Bad ] [ s0; s1; sync ] ] ];
      push got (r4 @: uresize k 4) ]

  let%process s_sender = [ s_send ]
  let%process s_receiver = [ s_receive ]

  (* ---- KNX-like: a 0 starts low, a 1 is all high ---- *)
  let knx = Timing.pulses ~zero:[ (low, cycles 20); (high, cycles 40) ] ~one:[ (high, cycles 60) ] ~tol:(cycles 6) ()
  let k_tx = line ~tx ~idle:high ~bit_order:Lsb_first knx
  let k_rx = line ~rx ~idle:high ~bit_order:Lsb_first knx
  let%transaction k_send = [ send k_tx [ reserved (of_int ~width:1 0) (* start *); field b ] ]
  let%transaction k_receive = [ receive k_rx [ coded ~else_:[ fail Bad ] [ expect ~else_:[ fail Bad ] (of_int ~width:1 0); field r ] ]; push got r ]
  let%process k_sender = [ k_send ]
  let%process k_receiver = [ k_receive ]

  (* ---- chars: 9 data bits; 7E1 on an inverted line ---- *)
  let%param n9 = bits 9 and c1 = bits 7 and c2 = bits 7
  let%var r9 = bits 9 and q1 = bits 7 and q2 = bits 7 and ok = bits 1
  let%to_host got16 = bits 16
  let u_tx = line ~tx ~idle:high ~bit_order:Lsb_first (Timing.period (cycles 20))
  let u_rx = line ~rx ~idle:high ~bit_order:Lsb_first (Timing.period (cycles 20))
  let%transaction c9_send = [ send u_tx [ chars ~data:9 ~stop:1 [ field n9 ] ] ]
  let%transaction c9_receive = [ receive u_rx [ chars ~data:9 ~stop:1 ~else_:[ fail Bad ] [ field r9 ] ]; push got16 (uresize r9 16) ]
  let%process c9_sender = [ c9_send ]
  let%process c9_receiver = [ c9_receive ]
  let i_tx = line ~tx ~idle:high ~inverted:true ~bit_order:Lsb_first (Timing.period (cycles 20))
  let i_rx = line ~rx ~idle:high ~inverted:true ~bit_order:Lsb_first (Timing.period (cycles 20))
  let%transaction e1_send = [ send i_tx [ chars ~data:7 ~parity:`Even ~stop:1 [ field c1; field c2 ] ] ]
  let%transaction e1_receive =
    [ receive i_rx [ chars ~data:7 ~parity:`Even ~stop:1 ~ok [ field q1; field q2 ] ]; push got16 (ok @: q1 @: q2 @: zero 1) ]
  let%process e1_sender = [ e1_send ]
  let%process e1_receiver = [ e1_receive ]

  (* ---- raw cells on an NRZ line ---- *)
  let n_tx = line ~tx ~idle:high (Timing.period (cycles 20))
  let n_rx = line ~rx ~idle:high (Timing.period (cycles 20))
  let%transaction raw_send = [ send n_tx [ cells "0110"; field b ] ]
  let%transaction raw_send_bad = [ send n_tx [ cells "0100"; field b ] ]
  let%transaction raw_receive =
    [ wait (falls rx); receive n_rx [ cells ~else_:[ push got (of_int ~width:8 0xEE); fail Bad ] "0110"; field r ]; push got r ]
  let%process raw_sender = [ raw_send; raw_send_bad ]
  let%process raw_receiver = [ raw_receive ]

  (* ---- pulses whose symbols start released, on open drain ---- *)
  let%pin dq = open_drain
  let rel = Timing.pulses ~zero:[ (released, cycles 10); (low, cycles 30) ] ~one:[ (released, cycles 30); (low, cycles 10) ] ~read:(cycles 20) ()
  let p_line = line ~tx:dq ~rx:dq ~bit_order:Lsb_first rel
  let%transaction p_send = [ drive dq low; hold (cycles 50); drive dq released; send p_line [ field b ] ]
  let%transaction p_receive = [ wait (falls dq); receive p_line [ field r ]; push got r ]
  let%process p_sender = [ p_send ]
  let%process p_receiver = [ p_receive ]
end

let pair name a pa b pb nets = (program (name ^ "_a") [ place a pa ], program (name ^ "_b") [ place b pb ], nets)

let two (a, b, nets) =
  let bn = bench [ a; b ] nets in
  (bn, chip bn 0, chip bn 1)

(* 0xA5 then 0x3C, biphase mark, 16-cycle cells: the send's S = 0 issues
   cell 0 (wire 1), each next 16 on. The receiver's wait sees the first
   rise in 3, acts in 4; its receive starts at 5 and reads cell i at
   5 + 8 + 16i (seen), wire 11 + 16i: inside each cell. Then the same
   with raw cells "00" between them: after 0xA5 the coding is in state 0
   (low), where "00" is no bit: the coded's else_ runs. *)
let bmc_loopback () =
  print_endline "bmc_loopback: Coding.biphase_mark, a violation";
  let bn, ca, cb = two (pair "bmc" P.bmc_sender P.[ tx => uo 0 ] P.bmc_receiver P.[ rx => ui 0 ] [ ("w", [ (0, uo 0); (1, ui 0) ]) ]) in
  I.write ca "bmc_sender" "b" (bits 8 0xA5);
  I.write ca "bmc_sender" "b2" (bits 8 0x3C);
  I.start ca "bmc_sender" "bmc_send";
  I.start cb "bmc_receiver" "bmc_receive";
  run bn 700;
  check_eq "tx edges: the cells of 0xA5 0x3C" show_edges (cell_edges ~at:1 ~len:16 ~idle:false (bmc (msb 8 0xA5 @ msb 8 0x3C))) (edges bn "w");
  check_eq "received" show_hexes [ 0xA5; 0x3C ] (drain cb "bmc_receiver" "got");
  check_eq "receiver" show_status I.Done (I.status cb "bmc_receiver");
  let bn, ca, cb = two (pair "bmc2" P.bmc_sender P.[ tx => uo 0 ] P.bmc_receiver P.[ rx => ui 0 ] [ ("w", [ (0, uo 0); (1, ui 0) ]) ]) in
  I.write ca "bmc_sender" "b" (bits 8 0xA5);
  I.write ca "bmc_sender" "b2" (bits 8 0x3C);
  I.start ca "bmc_sender" "bmc_send_bad";
  I.start cb "bmc_receiver" "bmc_receive";
  run bn 800;
  (* the sender goes on: 0x3C from state 0, the raw cells kept it *)
  check_eq "tx edges: 0xA5, cells 00, 0x3C" show_edges
    (cell_edges ~at:1 ~len:16 ~idle:false (bmc (msb 8 0xA5) @ [ false; false ] @ bmc (msb 8 0x3C)))
    (edges bn "w");
  check_eq "received: 0xA5, then the violation" show_hexes [ 0xA5; 0xEE ] (drain cb "bmc_receiver" "got");
  check_eq "receiver" show_status (I.Failed 0) (I.status cb "bmc_receiver")

(* sync, 0x9 (1001), the trit kk, sync: segments from the send's S = 0
   (wire 1). The reader starts fresh at the first rise (seen 3) and
   matches lengths within 4: a zero's low ends at its change, sync's at
   the next symbol's rise. kk = 2 sends sync as the trit. *)
let symbols_tol () =
  print_endline "symbols_tol: an alphabet with a sync, read by lengths (~tol)";
  let go kk =
    let bn, ca, cb = two (pair "sym" P.s_sender P.[ tx => uo 0 ] P.s_receiver P.[ rx => ui 0 ] [ ("w", [ (0, uo 0); (1, ui 0) ]) ]) in
    I.write ca "s_sender" "n4" (bits 4 0x9);
    I.write ca "s_sender" "kk" (bits 2 kk);
    I.start ca "s_sender" "s_send";
    I.start cb "s_receiver" "s_receive";
    run bn 1400;
    (bn, cb)
  in
  let bn, cb = go 1 in
  let segs =
    [ (true, 8); (false, 248) ]
    @ List.concat_map (fun b -> if b then [ (true, 24); (false, 8) ] else [ (true, 8); (false, 24) ]) [ true; false; false; true; true ]
    @ [ (true, 8); (false, 248) ]
  in
  check_eq "tx edges" show_edges (seg_edges ~at:1 ~idle:false segs) (edges bn "w");
  check_eq "read: 0x9, trit 1" show_hexes [ 0x91 ] (drain cb "s_receiver" "got");
  let _, cb = go 2 in
  check_eq "read: 0x9, trit 2 (sync)" show_hexes [ 0x92 ] (drain cb "s_receiver" "got");
  let _, cb = go 0 in
  check_eq "read: 0x9, trit 0" show_hexes [ 0x90 ] (drain cb "s_receiver" "got")

(* Out of tolerance: an outside driver sends sync, then a high of 16
   (neither 8 nor 24 within 4): the data bit's coded else_. A sync that
   is too short: the sym's else_. *)
let symbols_violation () =
  print_endline "symbols_violation: lengths out of ~tol";
  let wave segs c =
    let rec go t = function
      | [] -> None
      | (l, n) :: rest -> if c < t + n then (if l then high_ else low_) else go (t + n) rest
    in
    if c < 10 then low_ else go 10 segs
  in
  let run_wave segs =
    let b = program "sv" [ place P.s_receiver P.[ rx => ui 0 ] ] in
    let bn = bench [ b ] [ ("w", [ (0, ui 0) ]) ] in
    drive bn "w" (wave segs);
    let cb = chip bn 0 in
    I.start cb "s_receiver" "s_receive";
    run bn 1200;
    cb
  in
  let cb = run_wave [ (true, 8); (false, 248); (true, 16); (false, 16); (true, 8); (false, 24) ] in
  check_eq "high 16: a code violation" show_hexes [ 0xEE ] (drain cb "s_receiver" "got");
  check_eq "receiver" show_status (I.Failed 0) (I.status cb "s_receiver");
  let cb = run_wave [ (true, 8); (false, 200); (true, 8); (false, 24) ] in
  check_eq "sync low 200: sym's else_" show_hexes [ 0xE1 ] (drain cb "s_receiver" "got");
  let cb =
    run_wave
      [ (true, 9); (false, 251); (true, 21); (false, 11); (true, 11); (false, 21); (true, 5); (false, 27); (true, 27); (false, 5);
        (true, 20); (false, 12); (true, 8); (false, 300) ]
  in
  check_eq "every length off by 3 or 4 (within 4): 0x9, trit 1" show_hexes [ 0x91 ] (drain cb "s_receiver" "got");
  check_eq "receiver" show_status I.Done (I.status cb "s_receiver")

(* KNX-like: a start 0 (low 20, high 40), then 0xA5 LSB first; a 1 is
   high 60, a 0 starts low: from the send's S = 0 (wire 1), the falls are
   at the 0s' starts. The reader starts at the first change (the start
   bit's fall). *)
let knx_like () =
  print_endline "knx_like: symbols that start at other levels";
  let bn, ca, cb = two (pair "knx" P.k_sender P.[ tx => uo 0 ] P.k_receiver P.[ rx => ui 0 ] [ ("w", [ (0, uo 0); (1, ui 0) ]) ]) in
  I.write ca "k_sender" "b" (bits 8 0xA5);
  I.start ca "k_sender" "k_send";
  I.start cb "k_receiver" "k_receive";
  run bn 800;
  let segs = List.concat_map (fun b -> if b then [ (true, 60) ] else [ (false, 20); (true, 40) ]) (false :: lsb 8 0xA5) in
  check_eq "tx edges" show_edges (seg_edges ~at:1 ~idle:true segs) (edges bn "w");
  check_eq "received" show_hexes [ 0xA5 ] (drain cb "k_receiver" "got");
  check_eq "receiver" show_status I.Done (I.status cb "k_receiver")

(* 9 data bits: start, 0x1A5 LSB first, stop; 20-cycle bits from S = 0
   (wire 1). 7E1 inverted: idle (logical high) is low on the wire, a
   start bit high; 'J' (0x4A, 3 ones: parity 1) and 'k' (0x6B, 5 ones:
   parity 1). *)
let chars_widths () =
  print_endline "chars_widths: ~data:9, 7E1 on an inverted line";
  let bn, ca, cb = two (pair "c9" P.c9_sender P.[ tx => uo 0 ] P.c9_receiver P.[ rx => ui 0 ] [ ("w", [ (0, uo 0); (1, ui 0) ]) ]) in
  I.write ca "c9_sender" "n9" (bits 9 0x1A5);
  I.start ca "c9_sender" "c9_send";
  I.start cb "c9_receiver" "c9_receive";
  run bn 400;
  check_eq "tx edges" show_edges (cell_edges ~at:1 ~len:20 ~idle:true ((false :: lsb 9 0x1A5) @ [ true ])) (edges bn "w");
  check_eq "received" show_hexes [ 0x1A5 ] (drain cb "c9_receiver" "got16");
  let bn, ca, cb = two (pair "e1" P.e1_sender P.[ tx => uo 0 ] P.e1_receiver P.[ rx => ui 0 ] [ ("w", [ (0, uo 0); (1, ui 0) ]) ]) in
  I.write ca "e1_sender" "c1" (bits 7 0x4A);
  I.write ca "e1_sender" "c2" (bits 7 0x6B);
  I.start ca "e1_sender" "e1_send";
  I.start cb "e1_receiver" "e1_receive";
  run bn 600;
  let ch c = (false :: lsb 7 c) @ [ true; true ] in
  let logical = ch 0x4A @ ch 0x6B in
  check "idle low on the wire before the send" (I.outputs ca).(I.index (uo 0)).I.enable;
  check_eq "tx edges: the characters inverted" show_edges
    (cell_edges ~at:1 ~len:20 ~idle:false (List.map not logical))
    (List.filter (fun (c, _) -> c > 0) (edges bn "w"));
  check_eq "received: ok, 'J', 'k'" show_hexes [ (1 lsl 15) lor (0x4A lsl 8) lor (0x6B lsl 1) ] (drain cb "e1_receiver" "got16")

(* Symbols that start released on open drain: the low of 50 ends at the
   send's start (the rise, wire 52 or so); a reader reads each symbol from
   its rise (released reads high), 20 on: a 0 low, a 1 still high. (It
   took the start as a fall: a symbol's low, 10 or 30 early.) *)
let pulses_released () =
  print_endline "pulses_released: a pulses reader of released-first symbols";
  let a = program "pr_a" [ place P.p_sender P.[ dq => uio 0 ] ] in
  let b = program "pr_b" [ place P.p_receiver P.[ dq => uio 0 ] ] in
  let bn = bench [ a; b ] [ ("dq", [ (0, uio 0); (1, uio 0) ]) ] in
  let ca = chip bn 0 and cb = chip bn 1 in
  I.write ca "p_sender" "b" (bits 8 0xA5);
  I.start ca "p_sender" "p_send";
  I.start cb "p_receiver" "p_receive";
  run bn 600;
  check_eq "received" show_hexes [ 0xA5 ] (drain cb "p_receiver" "got");
  let es = edges bn "dq" in
  check_eq "dq: the reset low, then 8 symbols (a low each)" show_int 9 (List.length (List.filter (fun (_, v) -> not v) es))

(* Raw cells "0110" then 0x5A, 20-cycle bits from S = 0 (wire 1), idle
   (the release) at the next change, 241; the reader compares the cells; "0100" differs in its third: the else_. *)
let raw_cells () =
  print_endline "raw_cells: cells on an NRZ line, read and compared";
  let go tr =
    let bn, ca, cb = two (pair "raw" P.raw_sender P.[ tx => uo 0 ] P.raw_receiver P.[ rx => ui 0 ] [ ("w", [ (0, uo 0); (1, ui 0) ]) ]) in
    I.write ca "raw_sender" "b" (bits 8 0x5A);
    I.start ca "raw_sender" tr;
    I.start cb "raw_receiver" "raw_receive";
    run bn 400;
    (bn, cb)
  in
  let bn, cb = go "raw_send" in
  check_eq "tx edges" show_edges (cell_edges ~at:1 ~len:20 ~idle:true ([ false; true; true; false ] @ msb 8 0x5A @ [ true ])) (edges bn "w");
  check_eq "received" show_hexes [ 0x5A ] (drain cb "raw_receiver" "got");
  let _, cb = go "raw_send_bad" in
  check_eq "other cells: else_" show_hexes [ 0xEE ] (drain cb "raw_receiver" "got");
  check_eq "receiver" show_status (I.Failed 0) (I.status cb "raw_receiver")

let tests =
  [ ("bmc_loopback", bmc_loopback); ("symbols_tol", symbols_tol); ("symbols_violation", symbols_violation); ("knx_like", knx_like);
    ("chars_widths", chars_widths); ("pulses_released", pulses_released); ("raw_cells", raw_cells) ]
