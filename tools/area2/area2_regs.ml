(* area2_regs [OPS]: each registry process lowered by Core_lower with
   pin k (in the process's pin list) on port k, every host name local.
   Prints name, words, slots (Core_time) per process, and with OPS the
   op-class counts over all of them (class, uses, processes). *)
module B = Js_asic.Bisa
module Co = Jscore.Core
module L = Jscore_compile.Core_lower

let cls (o : B.op) =
  let rb = function B.R _ -> "r" | B.I _ -> "i" in
  match o with
  | B.Nop -> "NOP"
  | Alu { f; b; _ } -> B.alu_name f ^ " " ^ rb b
  | Ldi _ -> "LDI"
  | Crc { wide; n; _ } -> if wide then "CRC wide" else if n > 4 then "CRC n>4" else "CRC n<=4"
  | Ld _ -> "LD" | St _ -> "ST" | Ldx _ -> "LDX" | Stx _ -> "STX"
  | Push { pair; _ } -> if pair then "PUSH pair" else "PUSH"
  | Pop { pair; nowait; _ } -> "POP" ^ (if pair then " pair" else "") ^ if nowait then " nowait" else ""
  | Out { n; f; _ } -> "OUT" ^ (match n with B.Nr _ -> " n=r" | _ -> "") ^ (if f.raw then " raw" else "") ^ (if f.tx then " tx" else " rx") ^ if f.seg then " seg" else ""
  | At _ -> "AT"
  | In { n; al; _ } -> "IN" ^ (match n with B.Nr _ -> " n=r" | _ -> "") ^ (match al with B.Raw -> " raw" | B.Msb -> " msb" | B.Lsb -> "")
  | Drv _ -> "DRV"
  | Pcfg { p; reg; b; _ } -> if B.is_cond_port p then "PCFG cond " ^ rb b else Printf.sprintf "PCFG %s %s" (match reg with 0 -> "mode" | 1 -> "a" | 2 -> "b" | _ -> "x") (rb b)
  | Pstat { p; _ } -> if B.is_cond_port p then "PSTAT cond" else "PSTAT"
  | Pabort { p } -> if B.is_cond_port p then "PABORT cond" else "PABORT"
  | Cin { cnt; _ } -> if cnt then "CIN cnt" else "CIN"
  | Inc _ -> "INC" | Time _ -> "TIME" | Sett _ -> "SETT"
  | Addt { b; base } -> Printf.sprintf "ADDT %s %s" (if base = 0 then "T" else "now") (rb b)
  | Rdp _ -> "RDP" | Evt _ -> "EVT"
  | B { cc; _ } -> if cc = B.Always then "B always" else "B cc"
  | Bi { kind; _ } -> (match kind with B.Beq -> "BEQI" | B.Bne -> "BNEI" | B.Bltu -> "BLTUI")
  | Dbnz _ -> "DBNZ" | Jmp _ -> "JMP" | Call _ -> "CALL" | Ret -> "RET" | Done -> "DONE" | Fail _ -> "FAIL"
  | Wait { src0; src1; _ } ->
      let g s = s <> B.src_t && s <> B.src_always && s <> B.src_none in
      "WAIT" ^ (if g src0 && g src1 then " 2 events" else if g src1 then " src1 event" else "")
  | On _ -> "ON" | Off _ -> "OFF"

let () =
  let ops = Array.length Sys.argv > 1 && Sys.argv.(1) = "OPS" in
  let h = Hashtbl.create 64 in
  let tw = ref 0 and ts = ref 0 and nok = ref 0 in
  let seen = Hashtbl.create 64 in
  List.iter
    (fun (name, (r : Jscore_boards.Registry.entry)) ->
      match r.make () with
      | exception e -> Printf.printf "%-22s MAKE-ERROR %s\n" name (Printexc.to_string e)
      | pr ->
          let key = pr.Co.pr_name ^ "/" ^ name in
          if not (Hashtbl.mem seen key) then begin
            Hashtbl.replace seen key ();
            let place first : L.place =
              let ps = List.map fst pr.pins in
              let ps = match first with None -> ps | Some n -> List.filter (fun (p : Co.pin) -> p.p_name = n) ps @ List.filter (fun (p : Co.pin) -> p.p_name <> n) ps in
              let pins = List.mapi (fun k (p : Co.pin) -> (p.p_id, k)) ps in
              { port = (fun p -> try List.assoc p.p_id pins with Not_found -> 0);
                reg_id = (fun _ -> None); chan_id = (fun _ -> Some 0);
                min_period = (fun n -> List.assoc_opt n r.min_period) }
            in
            let packed = match L.bank (List.map (fun (p, c) -> (pr.pr_name ^ "." ^ p, c)) (L.codes pr)) with Ok (_, _, f) -> Some f | Error _ -> None in
            let low first = L.lower ?packed (place first) pr in
            let lanes_pin m = try Scanf.sscanf (String.sub m (String.index m '(') (String.length m - String.index m '(')) "(Config %s@)" (fun n -> Some n) with _ -> None in
            match (try low None with L.Unsupported m when (try ignore (Str.search_forward (Str.regexp_string "lanes on") m 0); true with Not_found -> false) -> low (lanes_pin m)) with
            | exception L.Unsupported m -> Printf.printf "%-22s %-18s UNSUPPORTED %s\n" name pr.pr_name m
            | exception e -> Printf.printf "%-22s %-18s ERROR %s\n" name pr.pr_name (Printexc.to_string e)
            | pg ->
                let slots, _ = (try Jscore_compile.Core_time.slots pg with _ -> (None, Obj.magic 0)) in
                let n = Array.length pg.ops in
                incr nok; tw := !tw + n; ts := !ts + (match slots with Some k -> k | None -> 9);
                Printf.printf "%-22s %-18s words %4d slots %s\n%!" name pr.pr_name n (match slots with Some k -> string_of_int k | None -> ">8");
                let srck s = match B.decode_src s with
                  | B.S_txr _ -> "txr" | S_rxv _ -> "rxv" | S_event _ -> "event" | S_data _ -> "data" | S_room _ -> "room"
                  | S_pin_low _ -> "pin_low" | S_level _ -> "level" | S_fired _ -> "fired" | S_t -> "T" | S_always -> "always" | S_never -> "never" | S_free -> "free" in
                let extra = Array.to_list pg.ops |> List.concat_map (function
                  | B.Wait { src0; src1; _ } -> [ "SRC wait0 " ^ srck src0; "SRC wait1 " ^ srck src1 ]
                  | B.On { src; entry; _ } -> [ "SRC on " ^ srck src; Printf.sprintf "ON entry %d" entry ]
                  | B.Evt { src; _ } -> [ "SRC evt " ^ srck src ]
                  | _ -> []) in
                let local = Hashtbl.create 16 in
                List.iter (fun c -> Hashtbl.replace local c ();
                  let u, ps, who = try Hashtbl.find h c with Not_found -> (0, 0, []) in
                  Hashtbl.replace h c (u + 1, ps, who)) extra;
                Array.iter (fun o -> let c = cls o in
                  Hashtbl.replace local c ();
                  let u, ps, who = try Hashtbl.find h c with Not_found -> (0, 0, []) in
                  Hashtbl.replace h c (u + 1, ps, who)) pg.ops;
                Hashtbl.iter (fun c () -> let u, ps, who = Hashtbl.find h c in Hashtbl.replace h c (u, ps + 1, pr.pr_name :: who)) local
          end)
    Jscore_boards.Registry.all;
  Printf.printf "TOTAL processes %d words %d slots(>8=9) %d\n" !nok !tw !ts;
  if ops then
    List.iter (fun (c, (u, ps, who)) -> Printf.printf "OP %-18s %5d uses %3d procs %s\n" c u ps (if ps <= 4 then String.concat "," who else ""))
      (List.sort compare (Hashtbl.fold (fun c v a -> (c, v) :: a) h []))
