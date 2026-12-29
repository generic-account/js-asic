(* Port_spec over Bits (Port_spec.rtl: the RTL's resync rule) against the
   real timed port (Tport.Make, Cyclesim) at the default features, and
   again with hs: the same inputs each cycle from reset (random legal
   command streams, pins and nets), every output compared each cycle
   (pin_o pin_oe ck_o ck_oe txr rxv flags busy, q while rxv).

   Legal (tport.ml section 2, tport_props [legal]): CFG only while not
   busy, x1 cleared before a mode write (no illegal intermediate mode);
   at most one of ck, stamp, co; es / rsy only plain; hs (second run)
   not with es; mon / arb only plain or co; no items in stamp mode; a
   repeating TX word has n = 16, no keep, no arb; ck: the clock net is a
   square wave whose half period exceeds the hold (no sample edge within
   it). Not covered: manch, lanes, the code table, x9 / x15 (not in the
   RTL), the coder.

   test_port_spec.exe [SEEDS [CYCLES]] (default 200 x 3000, ~5 min; runtest: 30 x 1500).
   MUTANT=1 adds a run with Port_spec.default (the new resync rule), which
   must diverge (10 of 60 seeds do): the check is sensitive. A Cyclesim per
   seed (one reused across seeds showed stale state after its reset). *)
module B = Hardcaml.Bits
module Tp = Js_asic.Tport
module PS = Jscore.Port_spec
module S = PS.Make (B)

module Run (P : sig
  val p : Tp.params
  val hs : bool
  val ps : PS.params
end) =
struct
  module T = Tp.Make (struct
    let p = P.p
  end)

  module Sim = Hardcaml.Cyclesim.With_interface (T.I) (T.O)

  let circuit = lazy (Sim.create T.create)
  let ps = P.ps

  (* coverage: items accepted, results, flag bits seen, cycles per kind (plain, ck, co, stamp), pin changes *)
  let cov_items = ref 0 and cov_res = ref 0 and cov_fl = Array.make 5 0 and cov_kind = Array.make 4 0 and cov_pin = ref 0
  let cov_co = ref false
  let bank = List.init 8 (fun _ -> B.zero (Linecoder.row_w ~sb:3))
  let ( % ) a n = Random.int n < a

  type cfg = { ck : bool; st : bool; half : int; mode : int }

  (* run one seed; [Ok ()] or the first divergence *)
  let run seed cycles =
    Random.init seed;
    let sim = Sim.create T.create in
    ignore circuit;
    let i = Hardcaml.Cyclesim.inputs sim and o = Hardcaml.Cyclesim.outputs ~clock_edge:Before sim in
    let set (r : B.t ref) w v = r := B.of_int ~width:w v in
    i.reset := B.vdd;
    Hardcaml.Cyclesim.cycle sim;
    i.reset := B.gnd;
    let s = ref (S.reset ps) in
    let cfg = ref { ck = false; st = false; half = 8; mode = 0 } in
    let pending = Queue.create () in
    let hist = ref [] in
    let pin = ref 0 and nets = ref 0 in
    let prev_wd = ref 0 and prev_f = ref 0 in
    let err = ref None in
    let t = ref 0 in
    (* a new config: CFG writes, queued *)
    let new_cfg () =
      let kind = Random.int 6 in
      let ck = kind = 1 and co = kind = 2 and st = kind = 3 in
      let plain = not (ck || co || st) in
      let a = if ck then Random.int 4 else 1 + Random.int 6 in
      let b = 1 + Random.int 6 in
      let edge = if 3 % 4 then 1 + Random.int 3 else 0 in
      let es, rsy = if plain then (match Random.int 4 with 0 -> (true, false) | 1 -> (false, true) | _ -> (false, false)) else (false, false) in
      let hs = P.hs && (not es) && 1 % 2 in
      let bit b k = if b then 1 lsl k else 0 in
      let csel = Random.int 4 in
      let mode =
        bit (1 % 2) Tp.m_idle_lvl lor bit (1 % 2) Tp.m_idle_drv lor bit (1 % 3) Tp.m_od lor bit ck Tp.m_ck
        lor bit (1 % 4) Tp.m_nsel lor (csel lsl Tp.m_csel) lor (edge lsl Tp.m_erise) lor bit es Tp.m_es lor bit rsy Tp.m_rsy
        lor bit hs Tp.m_hs lor bit st Tp.m_stamp
      in
      let mode = if ck || st then mode lor (if edge = 0 then 1 lsl Tp.m_erise else 0) else mode in
      let cw r v = (Tp.op_cfg, r, v) in
      let x k v = (Tp.op_cfg, Tp.f_ext k, v) in
      let tick = if ck then 0 else if 1 % 8 then 1 else 0 in
      List.iter (fun c -> Queue.add c pending)
        [ x Tp.x_ck 0; cw Tp.r_mode mode; cw Tp.r_a a; cw Tp.r_b b; x Tp.x_rnet (Random.int 8); x Tp.x_tick tick;
          x Tp.x_ck (bit co Tp.xc_co lor (Random.int 8 lsl 1)) ];
      cov_co := co;
      cfg := { ck; st; half = a + 4 + Random.int 6; mode }
    in
    let item () =
      let c = !cfg in
      let bit b k = if b then 1 lsl k else 0 in
      if 1 % 4 then
        let raw = 1 % 3 in
        (Tp.op_item, bit true Tp.f_seg lor bit (1 % 2) Tp.f_tx lor bit (1 % 2) Tp.f_keep lor bit (1 % 3) Tp.f_last lor bit raw Tp.f_raw lor bit (1 % 8) Tp.f_late,
         1 + Random.int 8)
      else
        let tx = 2 % 3 and keep = 1 % 2 in
        let rep = 1 % 4 in
        let plain = not (c.ck || c.st) in
        let mon = plain && tx && 1 % 4 and arb = plain && tx && 1 % 4 in
        let n, keep, arb = if tx && rep then (16, false, false) else (1 + Random.int 16, keep, arb) in
        ( Tp.op_item,
          (n - 1) lor bit tx Tp.f_tx lor bit keep Tp.f_keep lor bit (1 % 3) Tp.f_last lor bit rep Tp.f_rep lor bit mon Tp.f_mon lor bit arb Tp.f_arb
          lor bit (1 % 8) Tp.f_late,
          Random.int 0x10000 )
    in
    (try
       while !t < cycles && !err = None do
         let so = S.outputs !s in
         (* the command *)
         let busy = B.to_bool so.busy in
         let cmd =
           if not (Queue.is_empty pending) then if busy then None else Some (Queue.take pending)
           else if (not busy) && (if !cfg.st then 1 % 300 else 3 % 100) then (new_cfg (); if busy then None else Some (Queue.take pending))
           else if 1 % 150 then Some (Tp.op_stop, 0, 0)
           else if 1 % 50 then Some (Tp.op_clr, Random.int 32, 0)
           else if (not !cfg.st) && (if B.to_bool so.txr then 1 % 3 else 1 % 40) then Some (item ())
           else None
         in
         (* a pending config waits until idle: drop what is queued after a STOP-free busy *)
         let wr, op, f, wd = match cmd with Some (op, f, wd) -> (1, op, f, wd) | None -> (0, 0, 0, 0) in
         if wr = 1 then hist := Printf.sprintf "%d: op %d f %x wd %x" !t op f wd :: !hist;
         let rd = if 1 % 2 then 1 else 0 in
         if wr = 1 && op = Tp.op_item && B.to_bool so.txr then incr cov_items;
         let k = if !cfg.ck then 1 else if !cfg.st then 3 else if !cov_co then 2 else 0 in
         cov_kind.(k) <- cov_kind.(k) + 1;
         let fl = B.to_int so.flags in
         Array.iteri (fun j c -> if (fl lsr j) land 1 = 1 then cov_fl.(j) <- c + 1) cov_fl;
         (* pins: slow random; the ck net a square wave *)
         if 1 % 12 then pin := 1 - !pin;
         nets := !nets lxor (if 1 % 10 then 1 lsl Random.int 4 else 0);
         if !cfg.ck then (
           let k = (!cfg.mode lsr Tp.m_csel) land 3 in
           let lv = (!t / !cfg.half) land 1 in
           nets := !nets land lnot (1 lsl k) lor (lv lsl k));
         set i.wr 1 wr; set i.op 2 op; set i.f Tp.f_width f; set i.wd 16 wd; set i.rd 1 rd;
         set i.wd_q 16 !prev_wd; set i.f_q Tp.f_width !prev_f;
         set i.pin_s 1 !pin; set i.nets 4 !nets; set i.lane_s 3 0; set i.tbase 16 (!t land 0xffff);
         prev_wd := wd; prev_f := f;
         Hardcaml.Cyclesim.cycle sim;
         (* compare (Before: this cycle's outputs) *)
         let chk name (r : B.t) (g : B.t) =
           if !err = None && not (B.equal r g) then err := Some (Printf.sprintf "cycle %d %s: rtl %s spec %s" !t name (B.to_string r) (B.to_string g))
         in
         chk "pin_o" !(o.pin_o) so.pin_o; chk "pin_oe" !(o.pin_oe) so.pin_oe; chk "ck_o" !(o.ck_o) so.ck_o; chk "ck_oe" !(o.ck_oe) so.ck_oe;
         chk "txr" !(o.txr) so.txr; chk "rxv" !(o.rxv) so.rxv; chk "flags" !(o.flags) so.flags; chk "busy" !(o.busy) so.busy;
         if B.to_bool so.rxv then chk "q" !(o.q) so.q;
         let inp = { S.wr = B.of_int ~width:1 wr; op = B.of_int ~width:2 op; f = B.of_int ~width:Tp.f_width f; wd = B.of_int ~width:16 wd;
                     rd = B.of_int ~width:1 rd; pin_s = B.of_int ~width:1 !pin; nets = B.of_int ~width:4 !nets; tbase = B.of_int ~width:16 (!t land 0xffff); bank } in
         let s' = S.step ps !s inp in
         if B.to_bool s'.gres && not (B.to_bool !s.gres) then incr cov_res;
         if not (B.equal s'.glvl !s.glvl) then incr cov_pin;
         s := s';
         incr t
       done
     with e -> err := Some (Printf.sprintf "cycle %d raised %s" !t (Printexc.to_string e)));
    match !err with
    | None -> Ok ()
    | Some m -> Error (m ^ "\n    last commands: " ^ String.concat "; " (List.rev (List.filteri (fun k _ -> k < 10) !hist)))

  let coverage () =
    Printf.printf "  coverage: %d items accepted, %d results, %d pin level changes; cycles with a flag set (under over mis lost late): %s; cycles plain/ck/co/stamp: %s\n%!"
      !cov_items !cov_res !cov_pin
      (String.concat " " (Array.to_list (Array.map string_of_int cov_fl)))
      (String.concat "/" (Array.to_list (Array.map string_of_int cov_kind)))
end

module type R = sig val run : int -> int -> (unit, string) result val coverage : unit -> unit end

let () =
  let seeds = if Array.length Sys.argv > 1 then int_of_string Sys.argv.(1) else 200 in
  let cycles = if Array.length Sys.argv > 2 then int_of_string Sys.argv.(2) else 3000 in
  let bad = ref 0 in
  let go name (module R : R) =
    let fails = ref 0 in
    for seed = 1 to seeds do
      match R.run seed cycles with
      | Ok () -> ()
      | Error m -> incr fails; if !fails <= 3 then Printf.printf "%s seed %d FAIL %s\n%!" name seed m
    done;
    Printf.printf "%s: %d/%d seeds PASS (%d cycles each)\n%!" name (seeds - !fails) seeds cycles;
    R.coverage ();
    bad := !bad + !fails
  in
  go "default" (module Run (struct let p = Tp.default let hs = false let ps = PS.rtl end));
  go "hs" (module Run (struct let p = { Tp.default with feat = { Tp.default.feat with hs = true } } let hs = true let ps = PS.rtl end));
  (* the check checks: the new resync rule (Port_spec.default) is not the RTL's: some seed must diverge *)
  if Sys.getenv_opt "MUTANT" <> None then go "mutant rsy_new" (module Run (struct let p = Tp.default let hs = false let ps = PS.default end));
  if !bad > 0 then exit 1
