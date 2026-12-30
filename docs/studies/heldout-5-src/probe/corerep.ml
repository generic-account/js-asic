(* The core compile of a held-out probe's programs (corec's lines for
   programs outside All_boards): per instance with a core version
   (Jscore_boards.Registry), core stmts, words, slots (checked, or
   UNCHECKED with the schedule check's reason), the image's fit at the
   package (CHIP_PKG), and the ISA op histogram of the core code
   ("ops <board> <instance>: OP=n ..."), with the AREA2 retirement
   candidates tagged: INC, POP? (nowait), SAR, TST, ADDC/SUBC/CMPC, SEL,
   INS, BREV, CIN cnt, WAIT/ON on a pin_low source, WAIT with two events. *)
open Jscompile
module CB = Jscore_compile.Core_barrel
module B = Js_asic.Bisa

let sl = function Some k -> string_of_int k | None -> ">8"

let mnemonic (o : B.op) =
  let ev s = match B.decode_src s with B.S_pin_low _ -> true | _ -> false in
  match o with
  | B.Alu { f; _ } -> [ B.alu_name f ]
  | B.Pop { nowait; pair; _ } -> [ (if pair then "POP2" else "POP") ^ if nowait then "?" else "" ]
  | B.Cin { cnt; _ } -> [ (if cnt then "CIN_cnt" else "CIN") ]
  | B.Wait { src0; src1; _ } ->
      let two = src1 <> B.src_none && src1 <> B.src_t && src0 <> B.src_t in
      [ (if src1 = B.src_none then "WAIT" else if two then "WAIT_two_events" else "WAIT_deadline") ] @ if ev src0 || ev src1 then [ "pin_low_src" ] else []
  | B.On { src; _ } -> "ON" :: (if ev src then [ "pin_low_src" ] else [])
  | o -> [ List.hd (String.split_on_char ' ' (B.show o)) ]

let candidates = [ "INC"; "POP?"; "POP2?"; "SAR"; "TST"; "ADDC"; "SUBC"; "CMPC"; "SEL"; "INS"; "BREV"; "CIN_cnt"; "pin_low_src"; "WAIT_two_events" ]

let report_ir programs =
  let lookup (ii : Protodsl.Ir.instance) = Option.map (fun (pr, (r : Jscore_boards.Registry.entry)) -> (pr, r.min_period)) (Jscore_boards.Registry.lookup ii) in
  List.iter
    (fun (name, ir) ->
      let old = Barrel.compile_program name ir in
      List.iter (fun (ii : Protodsl.Ir.instance) -> if lookup ii = None then Printf.printf "%-14s %-16s NO CORE VERSION (process %s)\n" name ii.i_name ii.process.p_name) ir.instances;
      match CB.compile_program ~lookup ~board:name ir old with
      | exception e -> Printf.printf "%-14s CORE COMPILE EXCEPTION %s\n" name (Printexc.to_string e)
      | l, bank, rows ->
          List.iter2
            (fun (ii : Protodsl.Ir.instance) ((ci : Barrel.inst), c) ->
              match (c : CB.compiled option) with
              | None -> (match ci.error with Some m when lookup ii <> None -> Printf.printf "%-14s %-16s ERROR %s\n" name ii.i_name m | _ -> ())
              | Some c ->
                  let pr = fst (Option.get (lookup ii)) in
                  Printf.printf "%-14s %-16s core stmts %4d words %4d slots %-3s %s%s\n" name ii.i_name (Jscore_compile.Core_lower.count_stmts pr) c.inst.a_words (sl c.slots)
                    (match c.inst.unchecked with Some w -> "UNCHECKED (run at " ^ sl c.inst.alone_a ^ "; " ^ w ^ ")" | None -> "checked")
                    (match c.inst.error with Some m -> "  ERROR " ^ m | None -> "");
                  match c.prog with
                  | Some pg ->
                      let h = Hashtbl.create 32 in
                      Array.iter (fun o -> List.iter (fun m -> Hashtbl.replace h m (1 + Option.value ~default:0 (Hashtbl.find_opt h m))) (mnemonic o)) pg.ops;
                      let l = List.sort compare (Hashtbl.fold (fun k v a -> (k, v) :: a) h []) in
                      Printf.printf "ops %s %s: %s\n" name ii.i_name (String.concat " " (List.map (fun (k, v) -> Printf.sprintf "%s=%d" k v) l));
                      let c = List.filter (fun (k, _) -> List.mem k candidates) l in
                      if c <> [] then Printf.printf "candidates %s %s: %s\n" name ii.i_name (String.concat " " (List.map (fun (k, v) -> Printf.sprintf "%s=%d" k v) c));
                      if Sys.getenv_opt "LIST" <> None then Array.iteri (fun i o -> Printf.printf "   %3d  %s\n" i (B.show o)) pg.ops
                  | None -> ())
            ir.instances l;
          if bank <> [] then Printf.printf "%-14s bank: %d rows of %d\n" name rows (List.length bank);
          let core = List.map fst l in
          (match Barrel_image.of_program ~bank ~board:name ir core with
          | b -> Printf.printf "%-14s image %s: %s\n" name Chip_pkg.Pkg.current.name (if b.problems = [] then Printf.sprintf "fits (%d words, %d slots)" b.words b.slots_used else "REFUSED: " ^ String.concat "; " b.problems)
          | exception e -> Printf.printf "%-14s image EXCEPTION %s\n" name (Printexc.to_string e)))
    programs

(* programs as the old DSL declares them ([report_ir]: as IR, the
   dsl/heldout benches' [program] gives) *)
let report programs = report_ir (List.map (fun (n, p) -> (n, Protodsl.Proto.ir p)) programs)
