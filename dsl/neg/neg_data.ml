(* lang-ext (data): its build errors, each with a near-identical case that builds. *)
open Protodsl.Proto
open Neg_util

let%pin d_tx = output and d_rx = input and d_btn = input and d_led = output
let%var d8 = bits 8 and d4 = bits 4 and d3 = bits 3 and d2 = bits 2 and d1 = bits 1 and d16 = bits 16
let%from_host d_in = bits 8
let%to_host d_out = bits 8
let%acc d_sum = sum_acc ~width:8 ()
let%acc d_sum2 = sum_acc ~width:8 ~op:`Xor ()
let%acc d_crc = crc_acc ~width:8 ~poly:0x07 ()
let%table d_const = table ~width:8 [ 1; 2; 3; 4 ]
let%table d_arr = array ~len:4 (bits 8)
let%table d_host = array ~host:true ~len:4 (bits 8)
let%shared d_link = bits 1 and d_level = bits 8

let d_line = line ~tx:d_tx ~rx:d_rx ~bit_order:Lsb_first (Timing.period (cycles 20))
let tx_ items = proc "dt" [ send d_line items ]
let rx_ items = proc "dr" [ receive d_line items ]

(* a var of its own, for each process of a program *)
let own name = Declare.var name (bits 8)
let own2 name = Declare.var name (bits 2)

let program_of name procs =
  Declare.program name (chip ~engines:[ { Chip.std with count = 4 } ] (List.map (fun pr -> place pr []) procs))

let cases () =
  (* accumulators *)
  expect_error "crc_acc ~init wider than it" (fun () -> crc_acc ~width:8 ~poly:0x07 ~init:0x100 ());
  ignore (crc_acc ~width:8 ~poly:0x07 ~init:0xff ());
  builds "crc_acc ~init that fits" (fun () -> crc_acc ~width:8 ~poly:0x07 ~init:0xff ());
  expect_error "sum_acc ~word wider than the sum" (fun () -> sum_acc ~width:8 ~word:16 ());
  builds "sum_acc ~word narrower than the sum" (fun () -> sum_acc ~width:16 ~word:8 ());
  expect_error "feed a sum: not whole words" (fun () -> feed d_sum [ field d4 ]);
  builds "feed a sum: whole words" (fun () -> feed d_sum [ field d4; field d4 ]);
  builds "feed a sum: words through chars" (fun () -> feed d_sum [ chars ~stop:1 [ field d8 ] ]);
  expect_error "feed inside a feed of itself" (fun () -> feed d_sum [ feed d_sum [ field d8 ] ]);
  builds "feed inside a feed of another" (fun () -> feed d_sum [ feed d_sum2 [ field d8 ] ]);
  expect_error "its checksum inside its feed" (fun () -> feed d_crc [ field d8; checksum d_crc ]);
  builds "its checksum after its feed" (fun () -> tx_ [ feed d_crc [ field d8 ]; checksum d_crc ]);
  builds "another's checksum inside a feed (fed)" (fun () -> tx_ [ feed d_crc [ field d8; checksum d_sum ] ]);
  expect_error "feed over a skip" (fun () -> feed d_crc [ field d8; skip (of_int ~width:2 2) ]);
  builds "feed over a reserved" (fun () -> feed d_crc [ field d8; reserved (of_int ~width:2 2) ]);
  expect_error "checksum read with no ~ok or ~else_" (fun () -> rx_ [ feed d_crc [ field d8 ]; checksum d_crc ]);
  builds "checksum read with ~ok" (fun () -> rx_ [ feed d_crc [ field d8 ]; checksum d_crc ~ok:d1 ]);
  builds "checksum read with ~else_" (fun () -> rx_ [ feed d_crc [ field d8 ]; checksum d_crc ~else_:[ fail () ] ]);
  expect_error "checksum ~ok of 2 bits" (fun () -> checksum d_crc ~ok:d2);
  builds "feed in a frame" (fun () -> tx_ [ feed d_crc [ field d8 ] ]);
  (* peek, keep, commit *)
  expect_error "peek ~at an expression" (fun () -> peek d_in ~at:(d4 +: d4) ~into:d8);
  builds "peek ~at a register" (fun () -> proc "pk" [ peek d_in ~at:d4 ~into:d8 ]);
  expect_error "peek ~at past the FIFO's depth" (fun () -> peek d_in ~at:(of_int ~width:8 200) ~into:d8);
  builds "peek ~at inside it" (fun () -> peek d_in ~at:(of_int ~width:8 3) ~into:d8);
  expect_error "peek into the wrong width" (fun () -> peek d_in ~into:d16);
  expect_error "peek into a param" (fun () -> peek d_in ~into:(Declare.param "pk_p" (bits 8)));
  expect_error "stream ~keep on a reader's FIFO" (fun () -> stream d_out ~keep:true);
  builds "stream ~keep on a sender's" (fun () -> tx_ [ stream d_in ~keep:true; field d8 ]);
  builds "commit a from_host FIFO" (fun () -> proc "cm" [ commit d_in ]);
  (* tables and arrays *)
  expect_error "table element too wide" (fun () -> table ~width:4 [ 1; 16 ]);
  builds "table elements that fit" (fun () -> table ~width:4 [ 1; 15 ]);
  expect_error "store into a constant table" (fun () -> d_const.%(d2) <- d8);
  expect_error "store into a host array" (fun () -> d_host.%(d2) <- d8);
  builds "store into a var array" (fun () -> proc "st" [ d_arr.%(d2) <- d8 ]);
  expect_error "store of the wrong width" (fun () -> d_arr.%(d2) <- d4);
  builds "an index wider than needed" (fun () -> proc "wi" [ d8 := d_const.%(d16); d_arr.%(d16) <- d_host.%(d8) ]);
  expect_error "a var array in two processes"
    (fun () -> program_of "tw" [ proc "a1" [ d_arr.%(own2 "i1") <- own "x1" ]; proc "a2" [ own "x2" := d_arr.%(own2 "i2") ] ]);
  builds "a constant table in two processes"
    (fun () -> program_of "tc" [ proc "c1" [ own "x3" := d_const.%(own2 "i3") ]; proc "c2" [ own "x4" := d_const.%(own2 "i4") ] ]);
  (* loop *)
  expect_error "loop with a hold in it" (fun () -> loop (of_int ~width:3 4) [ hold (cycles 2) ]);
  expect_error "loop with a send in it" (fun () -> loop (of_int ~width:3 4) [ send d_line [ field d8 ] ]);
  expect_error "loop with a goto in it" (fun () -> machine 0 (fun _ -> [ loop (of_int ~width:3 4) [ goto 0 ]; hold (cycles 1) ]));
  builds "loop of steps that take no time" (fun () -> proc "lp" [ loop ~index:d3 (of_int ~width:3 4) [ d8 := d8 +: d_const.%(d3) ] ]);
  builds "loop with a branch, fail and pop" (fun () -> proc "lb" [ loop d4 [ branch d1 [ fail () ]; pop d_in ~into:d8 ] ]);
  expect_error "loop of an expression count" (fun () -> loop (d4 +: d4) [ d8 := d8 ]);
  expect_error "loop ~index too narrow" (fun () -> loop ~index:d2 (of_int ~width:3 5) [ d8 := d8 ]);
  builds "loop ~index just wide enough" (fun () -> loop ~index:d2 (of_int ~width:3 4) [ d8 := d8 ]);
  expect_error "loop ~index narrower than a register count" (fun () -> loop ~index:d2 d3 [ d8 := d8 ]);
  builds "loop ~index as wide as a register count" (fun () -> loop ~index:d3 d3 [ d8 := d8 ]);
  (* shared vars *)
  expect_error "shared var in machine ~on" (fun () -> machine 0 ~on:[ (d_link, 0) ] (fun _ -> [ hold (cycles 1) ]));
  expect_error "shared var in stable" (fun () -> stable d_link ~for_:(cycles 4));
  expect_error "shared var in stream ~until" (fun () -> stream d_out ~count:d4 ~until:d_link);
  builds "shared var in wait and branch" (fun () -> proc "sw" [ wait d_link; branch d_link [ d8 := d_level ] ]);
  expect_error "shared var written by two processes"
    (fun () -> program_of "sh2" [ proc "w1" [ d_level := own "x5" ]; proc "w2" [ d_level := own "x6" ] ]);
  builds "shared var: one writer, two readers"
    (fun () -> program_of "sh1" [ proc "w1" [ d_level := own "x7" ]; proc "r1" [ own "x8" := d_level ]; proc "r2" [ wait d_link; own "x9" := d_level ] ]);
  expect_error "a var (not shared) in two processes"
    (fun () -> let x = own "x10" in program_of "vv" [ proc "v1" [ x := own "x11" ]; proc "v2" [ x := own "x12" ] ])
