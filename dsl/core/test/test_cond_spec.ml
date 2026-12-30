(* Cond_spec (hw/src/cond_spec.ml) against the cond unit's RTL
   (hw/src/cond.ml, the chip's sizes) in Cyclesim: entry 0 (counter,
   tick, stamp; filter N = 1) on pins 0 and 1, a random LUT and mode,
   random pins and CLRs; level, fired and the stamp compared each cycle.
   Then the cascade (cond.ml with [cascade]): entries 0 (L) and 1 (H, ts
   3) as Cond_spec.pair_cfg gives them for a random long Held t, the
   spec's pair step (L with ~succ, H with ~casc: L's wrap) against the
   RTL's levels and fired bits, and H's level against the declarative
   held time (f stable for t + 1 cycles), each cycle.
   Usage: test_cond_spec.exe [seeds] [cycles] *)
open Hardcaml
module Cond = Js_asic.Cond
module U = Cond.Make (struct let p = Cond.chip end)
module CS = Js_asic.Cond_spec.Make (Bits)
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

module Uc = Cond.Make (struct let p = { Cond.chip with cascade = true } end)
module Simc = Cyclesim.With_interface (Uc.I) (Uc.O)

let run_pair seed =
  Random.init (1000 + seed);
  let sim = Simc.create Uc.create in
  let i = Cyclesim.inputs sim and o = Cyclesim.outputs ~clock_edge:Before sim in
  let set r v = r := Bits.of_int ~width:(Bits.width !r) v in
  let cyc = ref 0 in
  let tick () = set i.tbase (!cyc land 0xFFFF); Cyclesim.cycle sim; incr cyc in
  set i.reset 1; tick (); set i.reset 0;
  (* t past one entry's reach; small at u = 1 often (wraps soon: B near 4095) *)
  let reach = Js_asic.Cond_spec.reach in
  let t = reach + 1 + Random.int 20000 in
  (* the held time the pair gives (exact at u = 1) *)
  let te = match Js_asic.Cond_spec.pair_of t with Some (b, ts, a, _) -> ((a lsl 12) - b) * Cond.tick_unit ~tick:8 ts | None -> assert false in
  let lut = Cond.lut (fun ~a ~a':_ ~b:_ ~b':_ -> a) in
  let lc, hc = CS.pair_cfg ~lut t in
  let cfg k fld v = set i.wr 1; set i.op Cond.op_cfg; set i.k k; set i.fld fld; set i.wd v; tick (); set i.wr 0 in
  List.iter
    (fun (k, (c : CS.cfg)) ->
      cfg k Cond.f_src (Cond.src_word 0 1);
      cfg k Cond.f_thr (Bits.to_int c.thr);
      cfg k Cond.f_ctl (Cond.ctl_word ~ts:(Bits.to_int c.ts) ~mode:(Bits.to_int c.mode) ~n:1 ());
      cfg k Cond.f_lut lut)
    [ (0, lc); (1, hc) ];
  (* the spec starts as the RTL: both configured, f low (pin 0 low) *)
  let ls = ref CS.reset and hs = ref CS.reset in
  let pin = ref 0 and run = ref 0 in
  let fail = ref None and n = ref 0 in
  (* f(t) = pin_s(t - 1): the run of f high is the run of the pin a cycle late *)
  let cycles = t + 40000 in
  while !fail = None && !n < cycles do
    incr n;
    (* mostly long highs, a break now and then *)
    (* a few short highs first, then one long run, then breaks *)
    if (!n < 20000 && Random.int 3000 = 0) || (!n >= 20000 && !pin = 0 && Random.int 50 = 0) || (!n > t + 25000 && Random.int 5000 = 0) then pin := 1 - !pin;
    set i.pin_s !pin;
    Cyclesim.cycle_check sim; Cyclesim.cycle_before_clock_edge sim;
    let lv k = Bits.to_int (Bits.bit !(o.level) k) and fi k = Bits.to_int (Bits.bit !(o.fired) k) in
    let hl = Bits.to_int (CS.out hc !hs) in
    let f = Bits.to_int !hs.f in
    let want = if f = 1 && !run >= te then 1 else 0 in
    if lv 1 <> hl || fi 1 <> Bits.to_int !hs.fired || lv 0 <> Bits.to_int (CS.out lc !ls) || hl <> want then
      fail := Some (Printf.sprintf "cycle %d: H level %d/%d (held %d) fired %d/%d, L level %d/%d (t %d)" !cyc (lv 1) hl want (fi 1) (Bits.to_int !hs.fired) (lv 0) (Bits.to_int (CS.out lc !ls)) t);
    let a = Bits.of_bool (!pin = 1) and b = Bits.gnd and tbase = Bits.of_int ~width:16 (!cyc land 0xFFFF) in
    let w = CS.wrap lc !ls in
    run := if f = 1 then !run + 1 else 0;
    ls := CS.step ~succ:Bits.vdd lc !ls ~a ~b ~clr_fired:Bits.gnd ~clr_cnt:Bits.gnd ~tbase;
    hs := CS.step ~casc:w hc !hs ~a ~b ~clr_fired:Bits.gnd ~clr_cnt:Bits.gnd ~tbase;
    Cyclesim.cycle_at_clock_edge sim; Cyclesim.cycle_after_clock_edge sim;
    incr cyc;
    set i.tbase (!cyc land 0xFFFF)
  done;
  !fail

let () =
  let n = max 2 (seeds / 50) in
  let bad = ref 0 in
  for seed = 1 to n do
    match run_pair seed with None -> () | Some m -> incr bad; if !bad <= 5 then Printf.printf "pair seed %d FAIL %s\n" seed m
  done;
  Printf.printf "cond_spec cascade pair vs cond RTL: %d/%d seeds PASS\n" (n - !bad) n;
  if !bad > 0 then exit 1

let () =
  let bad = ref 0 in
  for seed = 1 to seeds do
    match run seed with None -> () | Some m -> incr bad; if !bad <= 5 then Printf.printf "seed %d FAIL %s\n" seed m
  done;
  Printf.printf "cond_spec vs cond RTL: %d/%d seeds PASS\n" (seeds - !bad) seeds;
  if !bad > 0 then exit 1
