(* The checker's barrel estimates (dsl/src/barrel_model.ml) against the
   compiler's real costs (compile/barrel.ml, barrel_time.ml), every
   instance of every board of dsl/examples and dsl/fanout. The two meet
   only through the IR.

   On the real machine (tport, one port per pin, the hunt and clock-out
   in the port, the selected issue variant: Barrel_model.real, what the
   compiler's Barrel_time simulates) the checker's estimate must be an
   upper bound of the compiler's, as compile/test requires of the engine
   target:
   - slots, per transfer and per instance (more than 8: 9);
   - program words (the checker's, ISA A);
   - ports (both: one per pin, a pin read by RDP too), watches, soft
     flags and ~on entries armed at once;
   - an instance the compiler rejects, the checker must reject too;
   - per board, the condition entries (and those in 0-3) after the image
     builder's sharing (Barrel.group_conds; the checker's
     Barrel_model.shared_conds).
   Then the barrel target's needs (Proto.Barrel, on the same model): per
   instance its slots, its tightest check, and for a transfer that misses,
   the speed it fits at.
   xcheck [-v] [-table] (xcheck.ml; xcheck/ext: the same over the
   lang-ext benches' programs): -v every transfer's events, both sides; -table the
   real machine's table in markdown. Exits 1 on a bound broken. *)
open Jscompile
module M = Protodsl.Barrel_model
module Pb = Protodsl.Proto.Barrel
module L = Barrel_lower
module Tm = Barrel_time

let verbose = Array.exists (( = ) "-v") Sys.argv
let table = Array.exists (( = ) "-table") Sys.argv
let fails = ref 0
let fail fmt = Printf.ksprintf (fun s -> incr fails; print_endline ("FAIL " ^ s)) fmt
let k9 = function None -> 9 | Some k -> k
let so = function None -> ">8" | Some k -> string_of_int k

let events_c ~crc_wide (x : L.xfer) =
  let evs = Tm.group_soft ~flush:(Tm.cost ~crc_wide Tm.A x.x_flush) (Tm.flat ~crc_wide Tm.A (List.rev x.x_trace)) in
  Printf.printf "    compiler %d P=%d s=%d %s:" (List.length evs) x.x_p x.x_sample (if x.x_recv then "rx" else "tx");
  List.iter (fun (e : Tm.fev) -> Printf.printf " %s%d/%d" (Tm.ev_name e.k) e.bits e.c) evs;
  print_newline ()

let events_k (x : M.xfer) =
  let evs = M.events x in
  Printf.printf "    checker  %d P=%s s=%d %s:" (List.length evs) (match x.p with Some p -> string_of_int p | None -> "-") x.sample (if x.recv then "rx" else "tx");
  List.iter
    (fun (e : M.fev) ->
      Printf.printf " %s%d/%d%s" (match e.fk with M.Skip -> "k" | Late_read -> "l" | M.Out -> "o" | In -> if e.frx then "i" else "b" | Soft -> "s" | Drv -> "d" | Work -> "w") e.fbits e.fc (if e.fdec then "!" else ""))
    evs;
  print_newline ()

let rows = ref []

(* every board of [boards] (name, IR); exits 1 on a bound broken *)
let check_all (boards : (string * Protodsl.Ir.program) list) =
  let n = ref 0 in
  if not table then
    Printf.printf "%-14s %-20s %8s %8s %6s | %6s %6s | %s\n" "board" "instance" "compiler" "checker" "real" "c.wds" "k.wds" "ports/watches/flags/ons, compiler : checker";
  List.iter
    (fun (board, prog) ->
      let ir = prog in
      let cis = Barrel.compile_program board ir in
      (* r3-f: the board's condition entries after sharing *)
      (if List.for_all (fun (ci : Barrel.inst) -> ci.lowered <> None) cis then (
         (* the image builder's sharing (Barrel.group_conds); the checker's must bound it *)
         let ce, cl, _ = Barrel.group_conds cis in
         let ke, kl =
           M.shared_conds
             (List.map
                (fun (inst : Protodsl.Ir.instance) ->
                  let phys id =
                    match List.find_opt (fun ((p : Protodsl.Ir.pin), _) -> p.pin_id = id) inst.pins with
                    | Some (_, Protodsl.Ir.Ui k) -> Printf.sprintf "ui%d" k
                    | Some (_, Uo k) -> Printf.sprintf "uo%d" k
                    | Some (_, Uio k) -> Printf.sprintf "uio%d" k
                    | None -> Printf.sprintf "%s.%d" inst.i_name id
                  in
                  (phys, (M.build inst.i_name inst.process).b_conds))
                ir.instances)
         in
         if (not table) && (ce > 0 || ke > 0) then Printf.printf "%-14s %-20s condition entries after sharing (all/0-3): compiler %d/%d : checker %d/%d\n" board "(board)" ce cl ke kl;
         if ke < ce then fail "%s: shared condition entries: checker %d < compiler %d" board ke ce;
         if kl < cl then fail "%s: shared condition entries in 0-3: checker %d < compiler %d" board kl cl));
      List.iter2
        (fun (ci : Barrel.inst) (inst : Protodsl.Ir.instance) ->
          incr n;
          let name = board ^ "/" ^ ci.name in
          match ci.lowered with
          | None -> (
              (* the checker rejecting it too is a bound kept (e.g. a
                 condition the condition unit cannot watch) *)
              match (Pb.of_ir inst.process).problems with
              | [] -> fail "%s: not compiled by the compiler: %s" name (Option.value ci.error ~default:"?")
              | m :: _ -> if not table then Printf.printf "%-14s %-20s both reject: compiler: %s; checker: %s\n" board ci.name (Option.value ci.error ~default:"?") m)
          | Some r ->
              let before = !fails in
              let b = M.build inst.i_name inst.process in
              let ks = List.map (M.analyse M.real) b.b_xfers in
              let need l = List.fold_left (fun a (x : M.xresult) -> match (a, x.slots) with Some a, Some s -> Some (max a s) | _ -> None) (Some 1) l in
              let crc_wide i = match List.nth_opt r.polys i with Some (w, _) -> w > 16 | None -> false in
              let cx = List.map (Tm.analyse ~crc_wide Tm.A) r.xfers in
              let real = Pb.of_ir inst.process in
              if not table then
                Printf.printf "%-14s %-20s %8s %8s %6s | %6d %6d | %d/%d/%d/%d : %d/%d/%d/%d\n" board ci.name (so ci.slots_a) (so (need ks)) (so real.slots) ci.a_words b.b_words
                  r.ports r.watches r.sflags r.ons b.b_ports b.b_watches b.b_sflags b.b_ons;
              rows := (board, ci.name, real) :: !rows;
              let need ks = match need ks with Some s when b.b_aslots <= 8 -> Some (max s b.b_aslots) | _ -> None (* lx-timing *) in
              if k9 (need ks) < k9 ci.slots_a then fail "%s: slots: checker %s < compiler %s" name (so (need ks)) (so ci.slots_a);
              if b.b_words < ci.a_words then fail "%s: program words: checker %d < compiler %d" name b.b_words ci.a_words;
              if b.b_ports < r.ports then fail "%s: ports: checker %d < compiler %d" name b.b_ports r.ports;
              if b.b_watches < r.watches then fail "%s: watches: checker %d < compiler %d" name b.b_watches r.watches;
              if b.b_sflags < r.sflags then fail "%s: soft flags: checker %d < compiler %d" name b.b_sflags r.sflags;
              if b.b_ons < r.ons then fail "%s: ~on entries: checker %d < compiler %d" name b.b_ons r.ons;
              if List.length cx <> List.length ks then fail "%s: transfers: checker %d, compiler %d" name (List.length ks) (List.length cx)
              else
                List.iteri
                  (fun j ((c : Tm.xresult), (k : M.xresult)) ->
                    let compiler_skips =
                      Tm.flat ~crc_wide Tm.A (List.rev c.x.x_trace)
                      |> List.filter_map (fun (e : Tm.fev) -> if e.k = L.Ev_skip then Some e.bits else None)
                    in
                    let checker_skips =
                      M.events k.x
                      |> List.filter_map (fun (e : M.fev) -> if e.fk = M.Skip then Some e.fbits else None)
                    in
                    if compiler_skips <> checker_skips then fail "%s: transfer %d: receive split mismatch" name j;
                    if k9 k.slots < k9 c.slots then fail "%s: transfer %d: slots: checker %s < compiler %s (compiler alone %s; at 1 slot: %s)" name j (so k.slots) (so c.slots) (so c.slots_alone) c.why1)
                  (List.combine cx ks);
              if (verbose || !fails > before) && not table then (
                List.iter (events_c ~crc_wide) r.xfers;
                List.iter (fun (c : Tm.xresult) -> Printf.printf "    compiler slots %s alone %s; at 1 slot: %s\n" (so c.slots) (so c.slots_alone) c.why1) cx;
                List.iter events_k b.b_xfers))
        cis ir.instances)
    boards;
  if table then (
    Printf.printf "Variant %s%s\n\n"
      (match M.variant with A -> "A" | B -> "B" | C -> "C")
      (match M.variant with A -> "" | B | C -> " (the checker costs each op at the rule's worst separation, 3)");
    print_endline "| board | instance | slots | tightest check (cycles to spare at those slots) | barrel | top speed it fits |";
    print_endline "|---|---|---|---|---|---|";
    List.iter
      (fun (board, inst, (nd : Pb.needs)) ->
        let t = Pb.tight nd in
        let tight = match t with Some x when x.tightest <> "" -> Printf.sprintf "%s: %s (%d)" x.line x.tightest x.slack | _ -> "-" in
        let has s = List.exists (fun m -> let n = String.length s in let rec f i = i + n <= String.length m && (String.sub m i n = s || f (i + 1)) in f 0) nd.problems in
        let verdict =
          if nd.problems = [] then if nd.pauses then "pass (our clock pauses)" else "pass"
          else
            "FAIL: "
            ^ String.concat ", "
                (List.filter_map Fun.id
                   [ (if has "decision" then Some "decision" else None);
                     (if List.exists (fun (x : Pb.xfer) -> x.problem <> None) nd.xfers && not (has "decision") then Some "timing" else None);
                     (if has "program words" then Some (Printf.sprintf "%d words" nd.words) else None);
                     (if has "watched" || has "soft flags" || has "~on" then Some "thread limits" else None) ])
        in
        let fit =
          String.concat "; "
            (List.filter_map
               (fun (x : Pb.xfer) ->
                 match x.p with
                 | Some p when p > 0 ->
                     let reached = match x.slots, x.max_p with
                       | Some _, _ -> Some p | None, slower -> slower in
                     Some (Printf.sprintf "%s / %.3g Mbit/s"
                       (match reached with Some q -> Printf.sprintf "%.3g" (60. /. float q) | None -> "?")
                       (60. /. float p))
                 | _ -> None)
               nd.xfers)
        in
        Printf.printf "| %s | %s | %s | %s | %s | %s |\n" board inst (so nd.slots) tight verdict (if fit = "" then "" else fit))
      (List.rev !rows));
  Printf.printf "%d instances: %s\n" !n (if !fails = 0 then "the checker's barrel estimates bound the compiler's" else Printf.sprintf "%d bounds broken" !fails);
  if !fails > 0 then exit 1
