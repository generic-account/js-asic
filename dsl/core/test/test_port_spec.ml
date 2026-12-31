(* Port_spec (hw/src/port_spec.ml) over Bits (Port_spec.rtl: tport 6, F8's result register) against the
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
   it); x9 (until) on in 1 config of 3 (a random net), segments with
   f_mon (Follow, net 3) while plain. Third run ("coder", tport 6 at R5's
   port features: +coder +hs +odr, the oe a flop): x15 on in 2 configs of 3 (din, dout, inv, base at
   random; plain timing, es / rsy / hs as above), a random bank per seed
   (two library codes packed by Linecoder.pack, or random rows), raw words
   (f[12]). The step is Linecoder.Step in both (no copy). Fourth run
   ("lanes", tport's lead port): mode bit 15 in 2 configs of 3 (plain or
   co timing; no od, es, rsy, hs, mon / arb), n in nibbles, random
   lane_s; lane_o and lane_oe compared too.
   DBG=seed [DBG_FROM=cycle]: each cycle's spec state and the RTL's
   internals (Tport's m) from that cycle on. ONLY=run: one run.

   test_port_spec.exe [SEEDS [CYCLES]] (default 200 x 3000, ~5 min; runtest: 30 x 1500).
   MUTANT=1 adds a run with Port_spec.v4 (tport 4's coupled result, no
   F8), which must diverge: the check is sensitive. A Cyclesim per
   seed (one reused across seeds showed stale state after its reset). *)
module B = Hardcaml.Bits
module Tp = Js_asic.Tport
module PS = Js_asic.Port_spec
module S = PS.Make (B)

module Run (P : sig
  val p : Tp.params
  val hs : bool
  val coder : bool
  val lanes : bool
  val ps : PS.params
end) =
struct
  module T = Tp.Make (struct
    let p = P.p
  end)

  module Sim = Hardcaml.Cyclesim.With_interface (T.I) (T.O)

  let circuit = lazy (Sim.create T.create)

  (* DBG: the port's internals (Tport's m) beside its outputs *)
  let dbg_names = [ "cx_s"; "cx_pl"; "erd"; "hunt"; "lastrd"; "left"; "k_keep"; "k_tx"; "k_raw"; "cx_dn"; "ph"; "full"; "cv"; "sr"; "k_n"; "lend"; "rx"; "mode" ]
  let dbg_create () =
    let module Sg = Hardcaml.Signal in
    let i = T.I.map T.I.port_names_and_widths ~f:(fun (n, w) -> Sg.input n w) in
    let o, m = T.build i in
    let dbg = [ m.cx_s; m.cx_pl; m.erd; m.hunt; m.lastrd; m.left; m.k_keep; m.k_tx; m.k_raw; m.cx_dn; m.ph; m.full; m.cv; m.sr; m.k_n; m.lend; m.rx; m.mode ] in
    let outs = T.O.to_list (T.O.map2 T.O.port_names o ~f:Sg.output) @ List.map2 (fun n s -> Sg.output ("dbg_" ^ n) s) dbg_names dbg in
    let sim = Hardcaml.Cyclesim.create (Hardcaml.Circuit.create_exn ~name:"tport_dbg" outs) in
    let i = T.I.map T.I.port_names_and_widths ~f:(fun (n, w) -> try Hardcaml.Cyclesim.in_port sim n with _ -> ref (B.zero w)) in
    let o = T.O.map T.O.port_names ~f:(Hardcaml.Cyclesim.out_port ~clock_edge:Before sim) in
    (sim, i, o, List.map (fun n -> (n, Hardcaml.Cyclesim.out_port ~clock_edge:Before sim ("dbg_" ^ n))) dbg_names)
  let ps = P.ps

  (* coverage: items accepted, results, flag bits seen, cycles per kind (plain, ck, co, stamp), pin changes *)
  let cov_items = ref 0 and cov_res = ref 0 and cov_fl = Array.make 5 0 and cov_kind = Array.make 4 0 and cov_pin = ref 0
  let cov_co = ref false
  let row_w = Linecoder.row_w ~sb:ps.sb
  let bank = ref (List.init ps.rows (fun _ -> B.zero row_w))

  (* the coder run's bank: library codes packed (Linecoder.pack), or random rows *)
  let lib = Linecoder.[ manchester; manchester_ii; nrzi; nrzm; biphase_mark; diff_manchester; miller; usb; hdlc_nrz; can; ws2812; dshot; nec; sirc; arinc; ami; eth_rx; dcc; knx ]
  let new_bank () =
    let rnd () = List.init ps.rows (fun _ -> B.of_int ~width:row_w (Random.int (1 lsl row_w))) in
    bank :=
      if Random.bool () then rnd ()
      else
        let pick () = List.nth lib (Random.int (List.length lib)) in
        let rec go k = if k = 0 then rnd () else
          match Linecoder.pack ~rows:ps.rows [ pick (); pick () ] with
          | tab, endf, _ -> List.map (B.of_int ~width:row_w) (Linecoder.bank_words ~rows:ps.rows (tab, endf))
          | exception Failure _ -> go (k - 1) in
        go 5
  let ( % ) a n = Random.int n < a

  type cfg = { ck : bool; st : bool; half : int; mode : int; ln : bool; un : bool }

  (* run one seed; [Ok ()] or the first divergence *)
  let run seed cycles =
    Random.init seed;
    ignore circuit;
    let sim, i, o, dbgo = dbg_create () in
    let set (r : B.t ref) w v = r := B.of_int ~width:w v in
    i.reset := B.vdd;
    Hardcaml.Cyclesim.cycle sim;
    i.reset := B.gnd;
    if P.coder then new_bank ();
    (* REPLAY=file: the inputs per cycle (a props counterexample, tools:
       one line "bank <row hex...>", then "wr op f wd rd pin nets" a cycle) *)
    let replay =
      match Sys.getenv_opt "REPLAY" with
      | None -> None
      | Some file ->
          let ls = In_channel.with_open_text file In_channel.input_all |> String.split_on_char '\n' |> List.filter (( <> ) "") in
          (match String.split_on_char ' ' (List.hd ls) with
           | "bank" :: rows -> bank := List.map (fun h -> B.of_int ~width:row_w (int_of_string ("0x" ^ h))) rows
           | _ -> ());
          Some (Array.of_list (List.map (fun l -> Array.of_list (List.map int_of_string (String.split_on_char ' ' l))) (List.tl ls)))
    in
    i.bank := B.concat_lsb !bank;
    (let module Cs = Linecoder.Step (B) in
     i.bank_f := B.concat_lsb (List.map (Cs.flags ~sb:ps.sb) !bank));
    let s = ref (S.reset ps) in
    let cfg = ref { ck = false; st = false; half = 8; mode = 0; ln = false; un = false } in
    let pending = Queue.create () in
    let hist = ref [] in
    let pin = ref 0 and nets = ref 0 and lanes = ref 0 in
    let ft = P.p.feat in
    let prev_wd = ref 0 and prev_f = ref 0 in
    let err = ref None in
    let t = ref 0 in
    (* a new config: CFG writes, queued *)
    let new_cfg () =
      let con = P.coder && 2 % 3 in
      (* lanes (the lead port): plain or co, no od, es, rsy, hs, mon / arb *)
      let ln = P.lanes && 2 % 3 in
      let kind = if con then (match Random.int 6 with 1 | 2 | 3 -> 0 | k -> k) else if ln then (if 1 % 3 then 2 else 0) else Random.int 6 in
      let ck = kind = 1 and co = kind = 2 and st = kind = 3 in
      let plain = not (ck || co || st) in
      let a = if ck then Random.int 4 else 1 + Random.int 6 in
      let b = 1 + Random.int 6 in
      let edge = if 3 % 4 then 1 + Random.int 3 else 0 in
      let es, rsy = if plain && not ln then (match Random.int 5 with 0 -> (true, false) | 1 -> (false, true) | 2 -> (true, true) | _ -> (false, false)) else (false, false) in
      let hs = P.hs && (not es) && (not ln) && 1 % 2 in
      let bit b k = if b then 1 lsl k else 0 in
      let csel = Random.int 4 in
      let un = (not ln) && 1 % 3 in
      let mode =
        bit (1 % 2) Tp.m_idle_lvl lor bit (1 % 2) Tp.m_idle_drv lor bit ((not ln) && 1 % 3) Tp.m_od lor bit ck Tp.m_ck
        lor bit (1 % 4) Tp.m_nsel lor (csel lsl Tp.m_csel) lor (edge lsl Tp.m_erise) lor bit es Tp.m_es lor bit rsy Tp.m_rsy
        lor bit hs Tp.m_hs lor bit st Tp.m_stamp lor bit ln Tp.m_lanes lor bit (ft.alt && 1 % 2) Tp.m_altr
        lor bit (ft.ifol && Tp.has_follow P.p && 1 % 3) Tp.m_ifol
      in
      let mode = if ck || st then mode lor (if edge = 0 then 1 lsl Tp.m_erise else 0) else mode in
      let cw r v = (Tp.op_cfg, r, v) in
      let x k v = (Tp.op_cfg, Tp.f_ext k, v) in
      let tick = if ck then 0 else if 1 % 8 then 1 else 0 in
      List.iter (fun c -> Queue.add c pending)
        ([ x Tp.x_ck 0; cw Tp.r_mode mode; cw Tp.r_a a; cw Tp.r_b b; x Tp.x_rnet (Random.int 8); x Tp.x_tick tick;
          x Tp.x_ck (bit co Tp.xc_co lor (Random.int 8 lsl 1));
          x Tp.x_until (if un then bit true Tp.xu_on lor (Random.int 4 lsl Tp.xu_esel) else 0) ]
        @ (if ft.alt then [ x Tp.x_a2 (1 + Random.int 6); x Tp.x_b2 (1 + Random.int 6) ] else [])
        @ (if P.coder then
             let base = Random.int ps.rows in
             [ x PS.x_coder
                 (if con then bit true Linecoder.xc_on lor bit (1 % 4) Linecoder.xc_din lor bit (1 % 3) Linecoder.xc_dout lor bit (1 % 3) Linecoder.xc_inv
                              lor (base lsl Linecoder.xc_base)
                  else 0) ]
           else []));
      cov_co := co;
      cfg := { ck; st; half = a + 4 + Random.int 6; mode; ln; un }
    in
    let item () =
      let c = !cfg in
      let bit b k = if b then 1 lsl k else 0 in
      if 1 % 4 then
        let raw = 1 % 3 in
        let fol = (not (c.ck || c.st || c.ln)) && 1 % 4 in
        (Tp.op_item, bit true Tp.f_seg lor bit fol Tp.f_mon lor bit (1 % 2) Tp.f_tx lor bit (1 % 2) Tp.f_keep lor bit (1 % 3) Tp.f_last lor bit raw Tp.f_raw lor bit (1 % 8) Tp.f_late
                     lor bit (ft.alt && 1 % 2) Tp.f_alt,
         1 + Random.int 8)
      else
        (* until: repeating RX words with keep (ended by the net) half the time *)
        let uw = c.un && 1 % 2 in
        let tx = (not uw) && 2 % 3 and keep = uw || 1 % 2 in
        let rep = uw || 1 % 4 in
        let plain = not (c.ck || c.st || c.ln) in
        let mon = plain && tx && 1 % 4 and arb = plain && tx && 1 % 4 in
        (* a shadow word (feature shadow): mon without tx, no rep, arb or hs *)
        let hs_on = (c.mode lsr Tp.m_hs) land 1 = 1 in
        let shadow = ft.shadow && plain && (not tx) && (not rep) && (not hs_on) && 1 % 3 in
        let mon = mon || shadow in
        (* lanes: n counts nibbles *)
        let full = if c.ln then 4 else ps.d in
        let n, keep, arb = if tx && rep then (full, false, false) else (1 + Random.int full, keep, arb) in
        ( Tp.op_item,
          (n - 1) lor bit (P.coder && 1 % 6) Tp.f_raw lor bit tx Tp.f_tx lor bit keep Tp.f_keep lor bit (1 % 3) Tp.f_last lor bit rep Tp.f_rep lor bit mon Tp.f_mon lor bit arb Tp.f_arb
          lor bit (1 % 8) Tp.f_late lor bit (ft.alt && 1 % 2) Tp.f_alt,
          Random.int 0x10000 )
    in
    (try
       while !t < cycles && !err = None do
         let so = S.outputs ps !s in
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
         let wr, op, f, wd, rd =
           match replay with
           | Some a when !t < Array.length a -> let r = a.(!t) in pin := r.(5); nets := r.(6); (r.(0), r.(1), r.(2), r.(3), r.(4))
           | Some _ -> raise Exit
           | None -> (wr, op, f, wd, rd)
         in
         (* pins: slow random; the ck net a square wave *)
         if replay = None then (
         if 1 % 12 then pin := 1 - !pin;
         if 1 % 12 then lanes := Random.int 8;
         nets := !nets lxor (if 1 % 10 then 1 lsl Random.int 4 else 0));
         if replay = None && !cfg.ck then (
           let k = (!cfg.mode lsr Tp.m_csel) land 3 in
           let lv = (!t / !cfg.half) land 1 in
           nets := !nets land lnot (1 lsl k) lor (lv lsl k));
         set i.wr 1 wr; set i.op 2 op; set i.f Tp.f_width f; set i.wd 16 wd; set i.rd 1 rd;
         set i.wd_q 16 !prev_wd; set i.f_q Tp.f_width !prev_f;
         set i.pin_s 1 !pin; set i.nets 4 !nets; set i.lane_s 3 !lanes; set i.tbase 16 (!t land 0xffff);
         prev_wd := wd; prev_f := f;
         Hardcaml.Cyclesim.cycle sim;
         (* compare (Before: this cycle's outputs) *)
         let chk name (r : B.t) (g : B.t) =
           if !err = None && not (B.equal r g) then err := Some (Printf.sprintf "cycle %d %s: rtl %s spec %s" !t name (B.to_string r) (B.to_string g))
         in
         chk "pin_o" !(o.pin_o) so.pin_o; chk "pin_oe" !(o.pin_oe) so.pin_oe; chk "ck_o" !(o.ck_o) so.ck_o; chk "ck_oe" !(o.ck_oe) so.ck_oe;
         if P.lanes then (chk "lane_o" !(o.lane_o) so.lane_o; chk "lane_oe" !(o.lane_oe) so.lane_oe);
         chk "txr" !(o.txr) so.txr; chk "rxv" !(o.rxv) so.rxv; chk "flags" !(o.flags) so.flags; chk "busy" !(o.busy) so.busy;
         if B.to_bool so.rxv then chk "q" !(o.q) so.q;
         let inp = { S.wr = B.of_int ~width:1 wr; op = B.of_int ~width:2 op; f = B.of_int ~width:Tp.f_width f; wd = B.of_int ~width:16 wd;
                     rd = B.of_int ~width:1 rd; pin_s = B.of_int ~width:1 !pin; lane_s = B.of_int ~width:3 !lanes; nets = B.of_int ~width:4 !nets; tbase = B.of_int ~width:16 (!t land 0xffff); bank = !bank } in
         let s' = S.step ps !s inp in
         (match Sys.getenv_opt "DBG" with
          | Some d when int_of_string d = seed && !t >= (match Sys.getenv_opt "DBG_FROM" with Some x -> int_of_string x | None -> 0) ->
              let g x = B.to_int x in
              let st = !s in
              Printf.printf "%d: wr%d op%d f%x wd%x pin%d | spec ph%d cnt%d tgt%d q0v%d s%d n%d tx%d keep%d raw%d seg%d q1v%d gk%d full%d hunt%d cs%d cpl%d fr%d acc%04x lvl%d drv%d fl%x | txr %d/%d fl %x/%d pin %d/%d q %04x/%04x rxv %d/%d\n"
                !t wr op f wd !pin (g st.gph) (g st.gcnt) (g st.gtgt) (g st.q0v) (g st.q0s) (g st.q0n) (g st.q0tx) (g st.q0keep) (g st.q0raw) (g st.q0seg) (g st.q1v)
                (g st.gk) (g st.gfull) (g st.ghunt) (g st.cs) (g st.cpl) (g st.cfresh) (g st.gacc) (g st.glvl) (g st.gdrv) (g st.gfl)
                (g !(o.txr)) (g so.txr) (g !(o.flags)) (g so.flags) (g !(o.pin_o)) (g so.pin_o) (g !(o.q)) (g so.q) (g !(o.rxv)) (g so.rxv);
              print_endline ("    rtl " ^ String.concat " " (List.map (fun (n, r) -> Printf.sprintf "%s%d" n (g !r)) dbgo))
          | _ -> ());
         if B.to_bool s'.gres && not (B.to_bool !s.gres) then incr cov_res;
         if not (B.equal s'.glvl !s.glvl) then incr cov_pin;
         s := s';
         incr t
       done
     with Exit -> () | e -> err := Some (Printf.sprintf "cycle %d raised %s" !t (Printexc.to_string e)));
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
  let only = Sys.getenv_opt "ONLY" in
  let go name m = if only = None || only = Some name then go name m in
  go "default" (module Run (struct let p = Tp.default let hs = false let coder = false let lanes = false let ps = PS.rtl end));
  go "hs" (module Run (struct let p = { Tp.default with feat = { Tp.default.feat with hs = true } } let hs = true let coder = false let lanes = false let ps = PS.rtl end));
  (* tport 6 at R5's features: odr, the coder (x15 on in 2 configs of 3: din,
     dout, inv, base at random), a random bank (library codes
     packed, or random rows), raw words, hs *)
  go "coder" (module Run (struct let p = { Tp.default with feat = { Tp.default.feat with hs = true; coder = true; odr = true } } let hs = true let coder = true let lanes = false let ps = PS.rtl end));
  (* tport 7 at R5's features: + alt (x10 / x11 at random, altr in 1
     config of 2, alt items half the time) and shadow (RX words with mon), ifol (mode bit 3 in 1 config of 3) *)
  let r5f = { Tp.default.feat with hs = true; coder = true; odr = true; alt = true; shadow = true; ifol = true } in
  go "r5" (module Run (struct let p = { Tp.default with feat = r5f } let hs = true let coder = true let lanes = false let ps = PS.rtl end));
  go "alt" (module Run (struct let p = { Tp.default with feat = { Tp.default.feat with alt = true; shadow = true; ifol = true } } let hs = false let coder = false let lanes = false let ps = PS.rtl end));
  (* the proofs' instance (hw/src/tport_props.ml: d = 4, w = 3, tick 2,
     the coder; Port_spec at its params): what a counterexample's scale sees *)
  go "props" (module Run (struct let p = Js_asic.Tport_props.p let hs = true let coder = true let lanes = false let ps = Js_asic.Tport_props.pp end));
  (* the lead port: lanes (plain or co timing) *)
  go "lanes" (module Run (struct let p = { Tp.default with feat = { Tp.default.feat with lanes = true } } let hs = false let coder = false let lanes = true let ps = { PS.rtl with lanes = true } end));
  (* the check checks: tport 4's coupled result (Port_spec.v4) is not the RTL's: some seed must diverge *)
  if Sys.getenv_opt "MUTANT" <> None then begin
    go "mutant v4" (module Run (struct let p = Tp.default let hs = false let coder = false let lanes = false let ps = PS.v4 end));
    (* tport 7's rules: the switch a read early; a shadow word that drives *)
    go "mutant early_switch" (module Run (struct let p = { Tp.default with feat = r5f } let hs = true let coder = true let lanes = false let ps = { PS.rtl with mutant = `Early_switch } end));
    go "mutant shadow_drives" (module Run (struct let p = { Tp.default with feat = r5f } let hs = true let coder = true let lanes = false let ps = { PS.rtl with mutant = `Shadow_drives } end));
    go "mutant ifol_late" (module Run (struct let p = { Tp.default with feat = r5f } let hs = true let coder = true let lanes = false let ps = { PS.rtl with mutant = `Ifol_late } end))
  end;
  if !bad > 0 then exit 1
