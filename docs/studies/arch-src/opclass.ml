(* Usage: opclass.exe IMG... -- static ISA A op-class counts (area-c.md
   item 6): column "jsc" over the images given (their prog words), column
   "core" over the dsl-core prototype's lowering of its examples
   (docs/studies/dsl-core-src). Every class of Bisa.op is listed, used or
   not. *)
open Js_asic.Bisa

let alus = [ ADD; ADDC; SUB; SUBC; AND; OR; XOR; ANDN; SHL; SHR; SAR; CMP; CMPC; TST; MOV; SEL; SET; EXT; INS; BREV; PAR ]
let alu_name f = List.hd (String.split_on_char ' ' (show (Alu { f; rd = 0; ra = 0; b = R 0; aux = 0 })))

(* the format (bisa.ml's word builders) and the class *)
let cls = function
  | Nop -> "-", "NOP"
  | Alu { f; _ } when takes_aux f -> "R", "ALU " ^ alu_name f (* aux in both forms: one op *)
  | Alu { f; b = R _; _ } -> "R", "ALU " ^ alu_name f ^ " r"
  | Alu { f; b = I _; _ } -> "I", "ALU " ^ alu_name f ^ " imm"
  | Ldi _ -> "I", "LDI"
  | Crc { wide; _ } -> "R", if wide then "CRC wide" else "CRC"
  | Ld _ -> "M", "LD"
  | St _ -> "M", "ST"
  | Ldx _ -> "M", "LDX"
  | Stx _ -> "M", "STX"
  | Push { pair; _ } -> "M", if pair then "PUSH pair" else "PUSH"
  | Pop { pair; nowait; _ } -> "M", "POP" ^ (if pair then " pair" else "") ^ if nowait then " nowait" else ""
  | Chk _ -> "M", "CHK"
  | Out { n = Nr _; _ } -> "P", "OUT n=reg"
  | Out { f; _ } -> "P", if f.seg then "OUT seg" else if f.tx then "OUT tx" else "OUT rx"
  | At _ -> "P", "AT"
  | In { n = Nr _; _ } -> "P", "IN n=reg"
  | In { al; _ } -> "P", "IN" ^ (match al with Lsb -> "" | Msb -> " msb" | Raw -> " raw")
  | Drv { level; _ } -> "P", Printf.sprintf "DRV %s" (match level with 0 -> "low" | 1 -> "high" | _ -> "rel")
  | Pcfg { p; b; _ } when is_cond_port p -> "P", "PCFG cond" ^ (match b with I _ -> " imm" | R _ -> " r")
  | Pcfg { reg; b; _ } -> "P", Printf.sprintf "PCFG %s%s" (match reg with 0 -> "mode" | 1 -> "a" | 2 -> "b" | _ -> "ext") (match b with I _ -> " imm" | R _ -> " r")
  | Pstat { p; _ } -> "P", if is_cond_port p then "PSTAT cond" else "PSTAT"
  | Pabort _ -> "P", "PABORT"
  | Cin { cnt; _ } -> "P", if cnt then "CIN cnt" else "CIN"
  | Outc _ -> "P", "OUTC"
  | Inc _ -> "P", "INC"
  | Time _ -> "R", "TIME"
  | Sett _ -> "R", "SETT"
  | Addt { b; base } -> (match b with R _ -> "R" | I _ -> "I"), Printf.sprintf "ADDT %s%s" (if base = 0 then "T" else "now") (match b with I _ -> " imm" | R _ -> " r")
  | Rdp _ -> "P", "RDP"
  | Evt _ -> "R", "EVT"
  | B { cc = Always; _ } -> "B", "B always"
  | B _ -> "B", "B cc"
  | Bi { kind; _ } -> "B", (match kind with Beq -> "BEQI" | Bne -> "BNEI" | Bltu -> "BLTUI")
  | Dbnz _ -> "B", "DBNZ"
  | Jmp _ -> "B", "JMP"
  | Call _ -> "B", "CALL"
  | Ret -> "B", "RET"
  | Done -> "B", "DONE"
  | Fail _ -> "B", "FAIL"
  | Wait { src1; _ } -> "W", if src1 = src_none then "WAIT 1src" else "WAIT 2src"
  | On _ -> "W", "ON"
  | Off _ -> "W", "OFF"

(* every class, in order: one representative op each *)
let all =
  let pf = { tx = false; keep = false; last = false; rep = false; seg = false; mon = false; arb = false } in
  [ Nop ]
  @ List.concat_map (fun f -> [ Alu { f; rd = 0; ra = 0; b = R 0; aux = 0 }; Alu { f; rd = 0; ra = 0; b = I 0; aux = 0 } ]) alus
  @ [ Ldi { rd = 0; imm = 0 }; Crc { rd = 0; rb = 0; n = 1; lsb = true; hi = false; poly = 0; wide = false }; Crc { rd = 0; rb = 0; n = 1; lsb = true; hi = false; poly = 0; wide = true }
    ; Ld { rd = 0; off = 0 }; St { rd = 0; off = 0 }; Ldx { rd = 0; ra = 0; off = 0 }; Stx { rd = 0; ra = 0; off = 0 }
    ; Push { ch = 0; rd = 0; pair = false }; Push { ch = 0; rd = 0; pair = true } ]
  @ List.concat_map (fun (pair, nowait) -> [ Pop { rd = 0; ch = 0; pair; nowait } ]) [ false, false; true, false; false, true; true, true ]
  @ [ Chk { ch = 0 }; Out { p = 0; r = 0; n = N 1; f = { pf with tx = true }; msb = false }; Out { p = 0; r = 0; n = N 1; f = pf; msb = false }
    ; Out { p = 0; r = 0; n = N 1; f = { pf with seg = true }; msb = false }; Out { p = 0; r = 0; n = Nr 0; f = pf; msb = false }; At { p = 0 }
    ; In { r = 0; p = 0; n = N 1; al = Lsb }; In { r = 0; p = 0; n = N 1; al = Msb }; In { r = 0; p = 0; n = N 1; al = Raw }; In { r = 0; p = 0; n = Nr 0; al = Lsb } ]
  @ List.map (fun level -> Drv { p = 0; level }) [ 0; 1; 2 ]
  @ List.concat_map (fun reg -> [ Pcfg { p = 0; reg; sub = 0; b = R 0 }; Pcfg { p = 0; reg; sub = 0; b = I 0 } ]) [ 0; 1; 2; 3 ]
  @ [ Pcfg { p = 24; reg = 0; sub = 0; b = R 0 }; Pcfg { p = 24; reg = 0; sub = 0; b = I 0 }; Pstat { r = 0; p = 0 }; Pstat { r = 0; p = 24 }; Pabort { p = 0 }
    ; Cin { r = 0; k = 0; cnt = false }; Cin { r = 0; k = 0; cnt = true }; Outc { p = 0; ch = 0; n = 1; f = pf; msb = false }; Inc { ch = 0; p = 0; n = 1; al = Lsb }
    ; Time { rd = 0 }; Sett { ra = 0 }; Addt { b = R 0; base = 0 }; Addt { b = I 0; base = 0 }; Addt { b = R 0; base = 1 }; Addt { b = I 0; base = 1 }
    ; Rdp { rd = 0; p = 0 }; Evt { rd = 0; src = 0 }; B { cc = Always; target = 0 }; B { cc = Z; target = 0 }
    ; Bi { kind = Beq; ra = 0; imm = 0; target = 0 }; Bi { kind = Bne; ra = 0; imm = 0; target = 0 }; Bi { kind = Bltu; ra = 0; imm = 0; target = 0 }
    ; Dbnz { ra = 0; target = 0 }; Jmp { target = 0 }; Call { target = 0 }; Ret; Done; Fail { e = 1 }
    ; Wait { src0 = 0; src1 = src_none; target = 0 }; Wait { src0 = 0; src1 = 0; target = 0 }; On { entry = 0; src = 0; target = 0 }; Off { mask = 0 } ]

let count tbl ops = Array.iter (fun o -> let k = cls o in Hashtbl.replace tbl k (1 + Option.value ~default:0 (Hashtbl.find_opt tbl k))) ops

let image_ops file =
  let ic = open_in file in
  let ws = ref [] in
  (try
     while true do
       match String.split_on_char ' ' (input_line ic) with
       | "prog" :: _ :: l -> List.iter (fun w -> if w <> "" then ws := int_of_string ("0x" ^ w) :: !ws) l
       | _ -> ()
     done
   with End_of_file -> close_in ic);
  Array.of_list (List.rev_map (fun w -> try decode_a w with _ -> Nop) !ws)

let () =
  let files = List.tl (Array.to_list Sys.argv) in
  let jsc = Hashtbl.create 64 and core = Hashtbl.create 64 in
  let jw = ref 0 and jimg = Hashtbl.create 64 in
  List.iter
    (fun f ->
      let ops = image_ops f in
      jw := !jw + Array.length ops;
      count jsc ops;
      Array.iter (fun o -> Hashtbl.replace jimg (cls o, f) ()) ops)
    files;
  let cw = ref 0 in
  let core_procs = [ P_uart.transmitter (); P_uart.receiver (); P_spi.target (); P_spi.controller (); P_i2c.node (); P_usb.device () ] in
  List.iter
    (fun p ->
      match Dslcore.Lower.lower p with
      | exception Dslcore.Lower.Unsupported s -> Printf.eprintf "core %s: unsupported (%s)\n" p.Dslcore.Core.pr_name s
      | pg -> cw := !cw + Array.length pg.ops; count core pg.ops)
    core_procs;
  let imgs k = Hashtbl.fold (fun (c, _) () n -> if c = k then n + 1 else n) jimg 0 in
  Printf.printf "images %d (%d words), core programs %d words\n" (List.length files) !jw !cw;
  Printf.printf "%-3s %-22s %7s %6s %6s  %s\n" "fmt" "class" "jsc" "images" "core" "flag";
  let seen = Hashtbl.create 64 in
  List.iter
    (fun o ->
      let k = cls o in
      if not (Hashtbl.mem seen k) then (
        Hashtbl.add seen k ();
        let g t = Option.value ~default:0 (Hashtbl.find_opt t k) in
        let j = g jsc and c = g core in
        Printf.printf "%-3s %-22s %7d %6d %6d  %s\n" (fst k) (snd k) j (imgs k) c
          (if j = 0 && c = 0 then "NEITHER" else if c = 0 then "jsc only" else if j = 0 then "core only" else "")))
    all;
  Hashtbl.iter (fun k _ -> if not (Hashtbl.mem seen k) then Printf.printf "unlisted class %s %s\n" (fst k) (snd k)) jsc
