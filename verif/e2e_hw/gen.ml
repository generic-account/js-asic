(* gen.exe -list | gen.exe SCENARIO DIR [-mutant] [-sim N]
   Builds one chip miter (scen.ml) into DIR:
     e2e.v        the circuit (chip + environment), Hardcaml's Verilog
     replay.yw    the recorded setup (e2e/rtl.ml's host sequence for the
                  board's jsc image), for fold.ys's [sim -r -w]
     harness.sv   the proof top (free inputs anyseq, assumes, asserts)
     strip.txt    registers made symbolic after the fold
     info         depth, what it covers, the setup length
   then runs the circuit in Cyclesim (the replay, then N cycles of random
   free inputs, re-drawn while an assumption fails) as a smoke test: every
   assertion must hold (exit 1 if one fails; the cover list is printed). *)
open! Base
open Hardcaml
module Bc = Js_asic.Bchip
module H = Js_asic.Bhost
module Cs = Cyclesim

(* the image: the core's (corec's route: each instance's core version,
   dsl/core/boards/registry.ml, compiled by Core_barrel, one coder bank;
   chip package R5), the scenario's instances all core-compiled; or, with
   E2E_HW_OLD=1, the old DSL's (Barrel.compile_program alone) *)
let image (s : Scen.t) =
  let prog = s.prog in
  let insts = Jscompile.Barrel.compile_program prog.prog_name prog in
  let insts, bank =
    if Option.is_some (Sys.getenv "E2E_HW_OLD") then insts, []
    else (
      let lookup (ii : Protodsl.Ir.instance) =
        Option.map (Jscore_boards.Registry.lookup ii) ~f:(fun (p, (r : Jscore_boards.Registry.entry)) -> p, r.min_period)
      in
      let l, bank, _ = Jscore_compile.Core_barrel.compile_program ~lookup ~board:prog.prog_name prog insts in
      List.iter2_exn prog.instances l ~f:(fun (ii : Protodsl.Ir.instance) ((ci : Jscompile.Barrel.inst), c) ->
        match c, ci.error with
        | None, _ -> failwith ("image: no core version of " ^ ii.i_name)
        | Some _, Some m -> failwith ("image: core " ^ ii.i_name ^ ": " ^ m)
        | Some _, None -> ());
      List.map l ~f:fst, bank)
  in
  let b = Jscompile.Barrel_image.of_program ~bank ~board:prog.prog_name prog insts in
  if not (List.is_empty b.problems) then failwith ("image: " ^ String.concat ~sep:"; " b.problems);
  b.image
;;

(* the e2e harness's setup on the chip with the program ROM (so the load
   writes no program words), every input recorded *)
let record (s : Scen.t) (img : H.image) =
  let data ~clock (a : Bc.port) (b : Bc.port) =
    let wr (x : Bc.port) = { Write_port.write_clock = clock; write_address = x.addr; write_data = x.din; write_enable = x.wen } in
    let rd (x : Bc.port) = { Read_port.read_clock = clock; read_address = x.addr; read_enable = x.ren } in
    let q = Ram.create ~collision_mode:Read_before_write ~size:Bc.data_words ~write_ports:[| wr a; wr b |] ~read_ports:[| rd a; rd b |] () in
    q.(0), q.(1)
  in
  Bc.mem_models := Some { prog = Env.prog_rom img.prog; data };
  let r = ref [] in
  E2e.Rtl.record := Some r;
  let t = E2e.Rtl.create { img with prog = [||] } in
  s.setup t;
  E2e.Rtl.flush_pushes t;
  E2e.Rtl.go t;
  E2e.Rtl.record := None;
  Bc.mem_models := None;
  List.rev !r
;;

let write file s = Stdio.Out_channel.with_file file ~f:(fun oc -> Stdio.Out_channel.output_string oc s)

(* the fold: the setup replayed in Cyclesim; every register's value at
   its end becomes its Verilog initial value (but the symbolic ones'),
   appended to e2e.v as an initial block *)
let replay (b : Env.built) rec_ =
  let config = { Cs.Config.default with is_internal_port = Some (fun s -> Signal.Type.is_reg s || List.exists (Signal.names s) ~f:(fun n -> String.is_prefix n ~prefix:"dbg_" || String.is_prefix n ~prefix:"obs_")) } in
  let sim = Cs.create ~config b.circuit in
  let port nm = try Some (Cs.in_port sim nm) with _ -> None in
  let set nm v = Option.iter (port nm) ~f:(fun p -> p := Bits.of_int ~width:(Bits.width !p) v) in
  let n = List.length rec_ in
  List.iteri rec_ ~f:(fun k (r, ui, uio) ->
    set "b_rst_n" r;
    set "b_ui" ui;
    set "b_uio" uio;
    set "b_end" (if k = n - 1 then 1 else 0);
    Cs.cycle sim);
  set "b_end" 1;
  set "b_rst_n" 1;
  set "b_ui" 0x80;
  set "b_uio" 0;
  sim, set

let initial_block sim (b : Env.built) =
  let strip = Env.strip_regs b in
  let lines =
    List.filter_map b.regs ~f:(fun (n, _) ->
      if List.mem strip n ~equal:String.equal
      then None
      else (
        match Cs.lookup_reg_by_name sim n with
        | Some r ->
          let v = Cs.Reg.to_bits r in
          Some (Printf.sprintf "    %s = %d'b%s;" n (Bits.width v) (Bits.to_bstr v))
        | None -> failwith ("fold: no register " ^ n)))
  in
  String.concat ~sep:"\n" ([ "  // the folded setup (verif/e2e_hw/gen.ml)"; "  initial begin" ] @ lines @ [ "  end" ])

let accessed = Hash_set.create (module Int)

let smoke ?(stop = true) (b : Env.built) (sim, set) n seed =
  let obs nm = Cs.lookup_node_by_name sim nm in
  let rng = Random.State.make [| seed |] in
  (* the symbolic registers: random values (seed 0: the setup's own) *)
  let symv =
    if seed = 0 then []
    else
      List.map (Env.strip_regs b) ~f:(fun n ->
        let r = Option.value_exn (Cs.lookup_reg_by_name sim n) in
        let v = Random.State.int rng (1 lsl Int.min 30 (Bits.width (Cs.Reg.to_bits r))) in
        Cs.Reg.of_int r v;
        Printf.sprintf "%s=%x" n v)
  in
  let ins = Env.live_inputs b in
  let consts = List.filter_map ins ~f:(fun (nm, w, k) -> match k with `Const -> Some (nm, Random.State.int rng (1 lsl Int.min w 30)) | `Seq -> None) in
  let out_names = List.map (Circuit.outputs b.circuit) ~f:(fun s -> List.hd_exn (Signal.names s)) in
  let oports = List.map out_names ~f:(fun n -> n, Cs.out_port ~clock_edge:Before sim n) in
  let get nm = Bits.to_int !(List.Assoc.find_exn oports nm ~equal:String.equal) in
  let asserts = List.filter out_names ~f:(String.is_prefix ~prefix:"a_")
  and assumes = List.filter out_names ~f:(String.is_prefix ~prefix:"u_")
  and covers = List.filter out_names ~f:(String.is_prefix ~prefix:"k_") in
  let hit = Hashtbl.create (module String) in
  let failed = ref None in
  let cyc = ref 0 in
  while (Option.is_none !failed || not stop) && !cyc < n do
    let rec draw tries =
      List.iter ins ~f:(fun (nm, w, k) ->
        match k with
        | `Const -> set nm (List.Assoc.find_exn consts nm ~equal:String.equal)
        | `Seq ->
          (* a controller's CS toggles rarely, so its transfers are long *)
          if String.is_suffix nm ~suffix:"_cs"
          then set nm (if Random.State.int rng 150 = 0 then 1 else 0)
          else set nm (Random.State.int rng (1 lsl Int.min w 30)));
      Cs.cycle_before_clock_edge sim;
      if List.for_all assumes ~f:(fun a -> get a = 1) then true else if tries > 200 then false else draw (tries + 1)
    in
    if not (draw 0) then (
      if Option.is_none !failed then failed := Some (Printf.sprintf "no input satisfies the assumptions at cycle %d" !cyc);
      Cs.cycle_at_clock_edge sim;
      Cs.cycle_after_clock_edge sim;
      Int.incr cyc)
    else (
      List.iter asserts ~f:(fun a -> if get a = 0 && Option.is_none !failed then failed := Some (Printf.sprintf "%s fails at cycle %d" a !cyc));
      List.iter covers ~f:(fun c -> if get c = 1 && not (Hashtbl.mem hit c) then Hashtbl.set hit ~key:c ~data:!cyc);
      (match obs "obs_mem_a_acc", obs "obs_mem_a_addr" with
       | Some acc, Some adr when Bits.to_int (Cs.Node.to_bits acc) = 1 -> Hash_set.add accessed (Bits.to_int (Cs.Node.to_bits adr))
       | _ -> ());
      Cs.cycle_at_clock_edge sim;
      Cs.cycle_after_clock_edge sim;
      if Option.is_some (Sys.getenv "E2E_HW_TRACE") then (
        let nodes = List.filter_map (List.concat_map (Cs.traced sim).internal_signals ~f:(fun t -> Signal.names t.signal)) ~f:(fun n -> if String.is_prefix n ~prefix:"dbg_" then Some n else None) in
        Stdio.printf "%d %s\n" !cyc (String.concat ~sep:" " (List.map nodes ~f:(fun n -> match Cs.lookup_node_by_name sim n with Some x -> Printf.sprintf "%s=%x" (String.drop_prefix n 4) (Bits.to_int (Cs.Node.to_bits x)) | None -> n ^ "?"))));
      Int.incr cyc)
  done;
  let cov = List.map covers ~f:(fun c -> match Hashtbl.find hit c with Some k -> Printf.sprintf "%s@%d" c k | None -> c ^ ":never") in
  Option.map !failed ~f:(fun f -> if List.is_empty symv then f else f ^ " (symbolic " ^ String.concat ~sep:" " symv ^ ")"), cov
;;

let () =
  let args = List.tl_exn (Array.to_list (Sys.get_argv ())) in
  match args with
  | [ "-list" ] -> List.iter Scen.all ~f:(fun (s : Scen.t) -> Stdio.printf "%s %d\t%s\n" s.name s.depth s.doc)
  | name :: dir :: rest ->
    let s = List.find_exn Scen.all ~f:(fun (s : Scen.t) -> String.equal s.name name) in
    let rec opts mut simn seed = function
      | "-mutant" :: r -> opts true simn seed r
      | "-sim" :: k :: r -> opts mut (Int.of_string k) seed r
      | "-seed" :: k :: r -> opts mut simn (Int.of_string k) r
      | [] -> mut, simn, seed
      | x :: _ -> failwith ("gen: " ^ x)
    in
    let mut, simn, seed = opts false s.depth 1 rest in
    let img = image s in
    let rec_ = record s img in
    Env.mutant := mut;
    (* first build: every word of the pages, rings and data runs tracked;
       its simulations find the words the threads use *)
    let b0 = s.build img in
    List.iter [ 1; 2; 3; 4 ] ~f:(fun sd -> ignore (smoke ~stop:false b0 (replay b0 rec_) (simn + 400) sd));
    Scen.tracked_only := Some (Hash_set.to_list accessed);
    let b = s.build img in
    (try Unix.mkdir dir 0o755 with _ -> ());
    let f n = dir ^ "/" ^ n in
    let buf = Buffer.create (1 lsl 20) in
    Rtl.output ~output_mode:(To_buffer buf) Verilog b.circuit;
    let v = Buffer.contents buf in
    let ((sim, _) as rs) = replay b rec_ in
    let k = String.substr_index_all v ~may_overlap:false ~pattern:"endmodule" |> List.last_exn in
    write (f "e2e.v") (String.prefix v k ^ initial_block sim b ^ "\n" ^ String.drop_prefix v k);
    write (f "harness.sv") (Env.harness ~name:s.name b);
    write (f "strip.txt") (String.concat ~sep:"\n" (Env.strip_regs b) ^ "\n");
    write (f "regs.txt") (String.concat ~sep:"\n" (List.map b.regs ~f:(fun (n, own) -> n ^ " " ^ String.concat ~sep:" " own)) ^ "\n");
    write
      (f "info")
      (Printf.sprintf
         "name %s\nboard %s\ndepth %d\ncovers %s\nsetup_cycles %d\nmutant %b\ndoc %s\n"
         s.name
         s.board
         s.depth
         s.covers
         (List.length rec_)
         mut
         s.doc);
    let fail, cov = smoke b rs simn seed in
    Stdio.printf
      "%s%s: setup %d cycles; sim %d cycles: %s; covers %s\n"
      s.name
      (if mut then " (mutant)" else "")
      (List.length rec_)
      simn
      (Option.value fail ~default:"all assertions hold")
      (String.concat ~sep:" " cov);
    if Option.is_some fail && not mut then Stdlib.exit 3
  | _ ->
    Stdio.eprintf "usage: gen.exe -list | gen.exe SCENARIO DIR [-mutant] [-sim N] [-seed K]\n";
    Stdlib.exit 2
;;
