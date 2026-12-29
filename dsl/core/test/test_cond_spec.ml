(* Cond_spec (dsl/core/cond_spec.ml) against the cond unit's RTL
   (hw/src/cond.ml, the chip's sizes) in Cyclesim: entry 0 (counter,
   tick, stamp; filter N = 1) on pins 0 and 1, a random LUT and mode,
   random pins and CLRs; level, fired and the stamp compared each cycle.
   Usage: test_cond_spec.exe [seeds] [cycles] *)
open Hardcaml
module Cond = Js_asic.Cond
module U = Cond.Make (struct let p = Cond.chip end)
module CS = Jscore.Cond_spec.Make (Bits)
module Sim = Cyclesim.With_interface (U.I) (U.O)

let seeds = try int_of_string Sys.argv.(1) with _ -> 200
let cycles = try int_of_string Sys.argv.(2) with _ -> 3000

let run seed =
  Random.init seed;
  let sim = Sim.create U.create in
  let i = Cyclesim.inputs sim and o = Cyclesim.outputs ~clock_edge:Before sim in
  let set r v = r := Bits.of_int ~width:(Bits.width !r) v in
  let cyc = ref 0 in
  let tick () = set i.tbase (!cyc land 0xFFFF); Cyclesim.cycle sim; incr cyc in
  set i.reset 1; tick (); set i.reset 0;
  let cfg fld v = set i.wr 1; set i.op Cond.op_cfg; set i.k 0; set i.fld fld; set i.wd v; tick (); set i.wr 0 in
  let mode = Random.int 4 and ts = if Random.int 3 = 0 then 1 else 0 in
  let thr = 1 + Random.int 6 and lut = Random.int 0x10000 in
  cfg Cond.f_src (Cond.src_word 0 1);
  cfg Cond.f_thr thr;
  cfg Cond.f_ctl (Cond.ctl_word ~ts ~mode ~n:1 ());
  cfg Cond.f_lut lut;
  let c = { CS.lut = Bits.of_int ~width:16 lut; mode = Bits.of_int ~width:2 mode; thr = Bits.of_int ~width:12 thr; ts = Bits.of_int ~width:2 ts } in
  let s = ref CS.reset in
  let pins = ref 0 in
  let fail = ref None in
  let n = ref 0 in
  while !fail = None && !n < cycles do
    incr n;
    if Random.int 6 = 0 then pins := !pins lxor (1 lsl Random.int 2);
    set i.pin_s !pins;
    let clr = Random.int 40 = 0 in
    let clr_f = clr && Random.bool () and clr_c = clr && Random.bool () in
    if clr then (set i.wr 1; set i.op Cond.op_clr; set i.wd ((if clr_f then 1 else 0) lor (if clr_c then 0x100 else 0)));
    set i.rsel 0; set i.rcnt 0;
    Cyclesim.cycle_check sim; Cyclesim.cycle_before_clock_edge sim;
    let lv = Bits.to_int (Bits.bit !(o.level) 0) and fi = Bits.to_int (Bits.bit !(o.fired) 0) and st = Bits.to_int !(o.rdata) in
    let lv' = Bits.to_int (CS.out c !s) and fi' = Bits.to_int !s.fired and st' = Bits.to_int !s.stamp in
    if lv <> lv' || fi <> fi' || st <> st' then fail := Some (Printf.sprintf "cycle %d: level %d/%d fired %d/%d stamp %d/%d (mode %d ts %d thr %d lut %04x)" !cyc lv lv' fi fi' st st' mode ts thr lut);
    let b k = Bits.of_bool ((!pins lsr k) land 1 = 1) in
    s := CS.step c !s ~a:(b 0) ~b:(b 1) ~clr_fired:(Bits.of_bool clr_f) ~clr_cnt:(Bits.of_bool clr_c) ~tbase:(Bits.of_int ~width:16 (!cyc land 0xFFFF));
    Cyclesim.cycle_at_clock_edge sim; Cyclesim.cycle_after_clock_edge sim;
    incr cyc;
    set i.tbase (!cyc land 0xFFFF);
    set i.wr 0
  done;
  !fail

let () =
  let bad = ref 0 in
  for seed = 1 to seeds do
    match run seed with None -> () | Some m -> incr bad; if !bad <= 5 then Printf.printf "seed %d FAIL %s\n" seed m
  done;
  Printf.printf "cond_spec vs cond RTL: %d/%d seeds PASS\n" (seeds - !bad) seeds;
  if !bad > 0 then exit 1
