(* Layer 3b on the core (docs/verification.md "The chain on the core"):
   the line lemmas restated on Port_spec, the port's one definition.

   The old lemmas (line_uart.ml) take the receiver's sample point and the
   transmitter's edges from the old DSL's model (Ir.read_point, interp.ml's
   period_bit). Here both come from the core program running on
   Port_spec.Make (Smt_comb), cycle by cycle:
   - the program's port: its Config's coder (Core_interp.coder_regs,
     port_params, idle_pin: the interpreter's configure) and its Put's
     item (Core_interp.Cmd.item: the bus word), the timer's phases
     evaluated at the bit time p (uart.ml: bt = p, half = p / 2);
   - [port_rx]: the receiver (start_on fall, a repeating 11-bit read word)
     on the adversary's waveform (Line_kit.period_tx: drift, jitter):
     Port_spec's result (Cmd.result: the Get's value) equals the
     positional sampler Line_kit.period_rx at sample point s. So the
     positional lemmas (Line_uart.rx, rx_limit: any char by induction,
     the tolerance limit and its teeth) at that s are lemmas of the core's
     port; s is found here, not assumed (a wrong s refutes: the teeth);
   - [port_tx]: the transmitter (two characters queued back to back, the
     byte symbolic): Port_spec's pin is exactly the ideal 8E1 waveform,
     each bit p cycles from the start T (the old tx lemmas' premise,
     "a char's bit k changes exactly at T + k p", line_uart.ml); T is the
     Put's start (Core.Window.start: now + 3 on the pad, here the cycle
     Port_spec's pin takes it). The 16550 receiver lemmas (Line_uart.tx,
     tx_limit) then apply as they stand.
   The pin input is Port_spec's pin_s (the synchronised pad): a waveform
   position is a pin_s cycle (Line_kit's sampled-cycle unit); the pad's 2
   cycles cancel out of every read (relative to an edge seen the same way). *)
open Line_kit
module S = Jsverif.Smt
module SC = Jsverif.Smt_comb
module PSp = Js_asic.Port_spec
module K = PSp.Make (SC)
module Core = Jscore.Core
module CI = Jscore.Core_interp
module Cmd = CI.Cmd (SC)
module Ev = Jscore.Core_eval.Make (SC)
module Tp = Js_asic.Tport

let pf = Printf.sprintf

(* the core program's port on [pin]: its first Config's coder, its first Put's item *)
let rec flat l = List.concat_map (function Core.If (_, a, b) as s -> (s :: flat a) @ flat b | s -> [ s ]) l

let program_port (pr : Core.process) pin =
  let all = List.concat_map (fun (t : Core.transaction) -> List.concat_map (fun (b : Core.block) -> flat b.body) t.blocks) pr.transactions in
  let coder = List.find_map (function Core.Config (p, c) when p.p_name = pin -> Some c | _ -> None) all in
  let item = List.find_map (function Core.Put (p, it, _) when p.p_name = pin -> Some it | _ -> None) all in
  match (coder, item) with Some c, Some i -> (c, i) | _ -> failwith ("line_core: no Config / Put of " ^ pin)

(* an expression over named registers (the others: an error) *)
let eval env (e : Core.expr) =
  Ev.eval ~leaf:{ Jscore.Core_eval.reg = (fun r -> match List.assoc_opt r.Core.r_name env with Some v -> v | None -> failwith ("line_core: reg " ^ r.r_name)); idx = (fun _ _ -> failwith "table"); pin = (fun _ -> failwith "pin"); ev = (fun _ -> failwith "event") } e

let k16 v = S.of_int ~width:16 v

(* the port under [coder], configured (Core_interp.configure's state) *)
let configured env (coder : Core.coder) =
  let pp = CI.port_params coder in
  let r = CI.coder_regs ~where:"line_core" coder in
  let lvl, drv = CI.idle_pin coder in
  let a, b = match r.phases with `Rate (a, b) -> (eval env a, eval env b) | `K (a, b) -> (k16 a, k16 b) in
  let bank = List.init pp.rows (fun _ -> S.zero (Linecoder.row_w ~sb:pp.sb)) in
  if not (CI.is_nrz coder.code) then failwith "line_core: a coded line";
  (pp, bank, { (K.reset pp) with mode = k16 r.mode; xr = S.of_int ~width:3 r.xr; xc = S.of_int ~width:4 r.xc; xu = S.of_int ~width:3 r.xu; xcd = S.of_int ~width:11 r.xcd; a; b; glvl = S.of_bool lvl; gdrv = S.of_bool drv })

(* [h] cycles of the port: [items] its Puts from cycle 0, each written
   (one bus command a cycle) once the port has room (txr: the
   interpreter's Put blocks until then), [pin t] its pin_s, results taken
   the cycle they are valid (Window.take's start: the interpreter's
   take). Per cycle: the outputs *)
let run (pp, bank, s0) ~h ~(items : (int * S.t) list) ~(pin : int -> S.t) =
  let s = ref s0 and todo = ref items in
  List.init h (fun t ->
      let o = K.outputs pp !s in
      let cmd =
        match !todo with
        | x :: rest -> (match S.to_bool o.txr with Some true -> todo := rest; Some x | Some false -> None | None -> failwith "line_core: txr symbolic")
        | [] -> None
      in
      let wr, f, wd = match cmd with Some (f, wd) -> (S.tru, f, wd) | None -> (S.fls, 0, S.zero 16) in
      let i = { K.wr; op = S.of_int ~width:2 Tp.op_item; f = S.of_int ~width:Tp.f_width f; wd; rd = o.rxv; pin_s = pin t; lane_s = S.zero 3; nets = S.zero 4; tbase = S.zero 16; bank } in
      s := K.step pp !s i;
      o)

let p_env ~p = [ ("bt", k16 p); ("half", k16 (p / 2)); ("baud_divisor", k16 p) ]
let n_bits = 11

(* ---- rx: Port_spec's first result = the positional sampler's reads at [sample] ---- *)
let rx_bridge ~p ~tol_ppm ~jitter ~sample () =
  let coder, item = program_port (Jscore_boards.Uart.receiver ()) "rx" in
  let env = p_env ~p in
  let port = configured env coder in
  let start_max = p in
  let h = start_max + hi_of (n_bits * p) tol_ppm + jitter + p + 8 in
  let w = width_for (h + (12 * p)) in
  let bits = [ Line_uart.char_bits (List.hd (Line_uart.data ~chars:1)) ] in
  let adv = { p; tol_ppm; jitter; idle_min = 0; idle_max = None; start_min = 2; start_max = Some start_max; max_pos = h - p - 2 } in
  let tx = period_tx ~w adv bits in
  let wv = wave S.tru tx.wsegs in
  let lv = cycles wv ~w h in
  let f, wd = Cmd.item ~where:"line_core" ~coder:(Some coder) ~lanes:false item ~v:(eval env (match item with Word { v; _ } -> v | _ -> Core.K 0)) ~n:n_bits ~len:(S.zero 16) ~follow:false in
  let outs = run port ~h ~items:[ (f, wd) ] ~pin:(fun t -> lv.(t)) in
  (* the first result *)
  let found, value =
    List.fold_left (fun (fd, v) (o : K.outputs) -> (S.bor fd o.rxv, S.ite (S.band o.rxv (S.bnot fd)) (Cmd.result ~coder:(Some coder) ~lanes:false ~n:n_bits o.q) v)) (S.fls, S.zero 16) outs
  in
  let pfound, _, preads, _ = List.hd (period_rx ~p ~sample ~n:n_bits ~chars:1 wv ~from:(c ~w 0)) in
  let goal = S.ands ((found =: pfound) :: List.mapi (fun j r -> S.implies pfound (S.bit value j =: r)) preads) in
  let show ev =
    pf "sent %s port %s (found %d) positional %s (found %d; edges %s)" (bits_str ev (List.hd bits))
      (String.concat "" (List.init n_bits (fun j -> string_of_int (ev (S.bit value j))))) (ev found) (bits_str ev preads) (ev pfound) (ints_str ev (List.hd tx.edges))
  in
  (problem tx.cs goal show, h)

(* the sample point: the one at which the bridge holds at [tol_ppm]
   (searched from p/2 outwards, to +/-4); at a tolerance past the positional sampler's
   limit an edge can fall between any two sample points, so at most one
   holds, and its neighbours are the teeth *)
let find_sample ~p ~tol_ppm ~jitter =
  let ok s =
    let pb, _ = rx_bridge ~p ~tol_ppm ~jitter ~sample:s () in
    let sv = S.Solver.create ~name:(solver ()) () in
    let r = run_check sv pb in
    S.Solver.close sv;
    r = S.Solver.Unsat
  in
  List.find_opt ok (List.concat_map (fun d -> if d = 0 then [ p / 2 ] else [ (p / 2) - d; (p / 2) + d ]) (List.init 5 Fun.id))

(* ---- tx: Port_spec's pin = the ideal waveform from T ---- *)
let tx_problem ~p ~t0 () =
  let pr = Jscore_boards.Uart.transmitter () in
  let coder, item = program_port pr "tx" in
  let bytes = List.init 2 (fun j -> fresh ~w:8 (pf "byte%d" j)) in
  let words = List.map (fun b -> let env = ("tx_byte", S.zext b 16) :: p_env ~p in Cmd.item ~where:"line_core" ~coder:(Some coder) ~lanes:false item ~v:(eval env (match item with Word { v; _ } -> v | _ -> Core.K 0)) ~n:n_bits ~len:(S.zero 16) ~follow:false) bytes in
  let port = configured (p_env ~p) coder in
  let h = t0 + (2 * n_bits * p) + p in
  (* both Puts at once: the second queued behind the first (Core: it starts at its end) *)
  let outs = run port ~h ~items:words ~pin:(fun _ -> S.tru) in
  let ideal t =
    if t < t0 then S.tru
    else
      let k = (t - t0) / p in
      if k >= 2 * n_bits then S.tru else List.nth (Line_uart.char_bits (List.init 8 (fun i -> S.bit (List.nth bytes (k / n_bits)) i))) (k mod n_bits)
  in
  let goal = S.ands (List.mapi (fun t (o : K.outputs) -> S.band (S.eq o.pin_oe S.tru) (S.eq o.pin_o (ideal t))) outs) in
  let show ev = pf "bytes %s; pin %s" (ints_str ev bytes) (String.concat "" (List.map (fun (o : K.outputs) -> string_of_int (ev o.pin_o)) outs)) in
  problem S.tru goal show

let subject = "core uart (Port_spec)"

let all () : (string * (unit -> Jsverif.Report.t list)) list =
  let tol_ppm = 20_000 and jitter = 1 in
  (* the bridge's tolerance: past the sampler's limit (2.8% at p=16, 4.1%
     at p=64, line_uart.ml), so the lemmas below (within it) are lemmas of
     the port *)
  let btol p = if p >= 64 then 60_000 else 40_000 in
  let bridge p () =
    match find_sample ~p ~tol_ppm:(btol p) ~jitter with
    | None -> [ report ~subject ~claim:"rx: Port_spec = the positional sampler at some s" ~bound:(pf "p=%d" p) (Jsverif.Report.Refuted "no sample point in p/2-4 .. p/2+4") 0. ]
    | Some s ->
        let b = pf "p=%d tol=+/-%s jit=%d, 1 char" p (pct (btol p)) jitter in
        let r = prove ~subject ~claim:(pf "rx: Port_spec's result = the positional reads at s=%d" s) ~bound:b (fun () -> fst (rx_bridge ~p ~tol_ppm:(btol p) ~jitter ~sample:s ())) in
        let t k = teeth ~subject ~claim:(pf "teeth: not at s=%d" k) ~bound:b (fun () -> fst (rx_bridge ~p ~tol_ppm:(btol p) ~jitter ~sample:k ())) in
        (* the positional lemmas at the port's sample point *)
        r :: t (s - 1) :: t (s + 1) :: Line_uart.rx ~subject ~sample:s ~p ~tol_ppm ~jitter ~mode:Step () :: Line_uart.rx_limit ~subject ~sample:s ~p ~jitter ~mode:Step ()
  in
  let tx p () =
    (* T: Core.Window.start's now + 3, the Put at cycle 0 *)
    let t0 = Core.Window.start_lat in
    [ prove ~subject ~claim:(pf "tx: Port_spec's pin = 8E1, every bit %d cycles from T=%d, 2 chars back to back" p t0) ~bound:(pf "p=%d, bytes symbolic" p) (tx_problem ~p ~t0);
      teeth ~subject ~claim:(pf "teeth: not from T=%d" (t0 + 1)) ~bound:(pf "p=%d" p) (tx_problem ~p ~t0:(t0 + 1)) ]
  in
  [ ("rx16", bridge 16); ("tx16", tx 16); ("rx64", bridge 64); ("tx64", tx 64) ]
