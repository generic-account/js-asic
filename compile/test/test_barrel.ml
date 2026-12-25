(* The barrel targets: every instance of every board compiles on ISA A and
   ISA B, every word encodes and decodes to itself, and the size and fit
   report holds together (B packs A's ops two a word; a few slot counts
   and fits the study relies on). *)
open Jscompile

let fails = ref 0

let check what ok =
  if not ok then (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let () =
  let insts = List.concat_map (fun (name, p) -> Barrel.compile_program name (Protodsl.Proto.ir p)) All_boards.all in
  check (Printf.sprintf "49 instances (%d)" (List.length insts)) (List.length insts = 49);
  List.iter
    (fun (i : Barrel.inst) ->
      let n = i.board ^ "/" ^ i.name in
      (match i.error with Some m -> check (n ^ ": " ^ m) false | None -> ());
      List.iter (fun w -> check (n ^ ": round trip " ^ w) false) i.roundtrip;
      (* the code transforms (Barrel_opt, Barrel_outline) against the code as lowered *)
      (match i.lowered with
      | Some r -> (
          let crc_wide = Barrel.crc_wide_of r in
          match Barrel_check.compare ~persist:r.persist ~crc_wide ~entries:(List.map snd r.entries) r.unopt r.code with
          | Some d -> check (n ^ ": emitted code differs from the lowered code: " ^ d) false
          | None -> ())
      | None -> ());
      if i.error = None then (
        check (n ^ ": words") (i.a_words > 0 && i.b_words > 0);
        (* B: at most A's words, at least half *)
        check (Printf.sprintf "%s: B words %d of A %d" n i.b_words i.a_words) (i.b_words <= i.a_words && 2 * i.b_words >= i.a_words);
        check (n ^ ": bits") (Barrel.bits A i.a_words = 32 * i.a_words && Barrel.bits B i.b_words = 64 * i.b_words);
        (* two ops a word never needs more slots *)
        let k = function None -> 9 | Some s -> s in
        check (n ^ ": B slots <= A slots") (k i.slots_b <= k i.slots_a)))
    insts;
  let find b n = List.find (fun (i : Barrel.inst) -> i.board = b && i.name = n) insts in
  let slots_are b n isa s = check (Printf.sprintf "%s/%s slots (ISA %s)" b n (Barrel.isa_name isa)) (Barrel.slots (find b n) isa = s) in
  List.iter
    (fun isa ->
      slots_are "uart" "transmitter" isa (Some 1);
      slots_are "uart" "receiver" isa (Some 1);
      slots_are "dshot" "esc_driver#1" isa (Some 1);
      slots_are "usb_ls" "usb_device" isa (Some 2);
      (* the decision point after spi's command byte: the receive split
         decides after the first bit *)
      slots_are "spi_pair" "spi_target#1" isa (Some 1);
      (* boards and combos *)
      let boards = Barrel.board_groups insts |> List.filter (fun (g : Barrel.group) -> List.length g.members > 1) in
      check "15 multi-process boards" (List.length boards = 15);
      let combos = Barrel.combo_groups insts in
      check "13 combos" (List.length combos = 13);
      let fits name = let _, _, _, _, p = Barrel.group_fit isa (List.find (fun (g : Barrel.group) -> g.g_name = name) (boards @ combos)) in p = [] in
      List.iter (fun g -> check (g ^ " fits") (fits g)) [ "uart"; "dshot"; "ethernet"; "8 uart tx"; "8 dshot"; "4 dshot_bidir"; "i2s_slave + can_fd + usb + ws2812 x2" ];
      List.iter (fun g -> check (g ^ " does not fit") (not (fits g))) [ "8 x usb"; "qspi + 8 slow"; "eth + 8 others" ];
      (* one program copy per process *)
      let g8 = List.find (fun (g : Barrel.group) -> g.g_name = "8 uart tx") combos in
      check "8 uart tx: one copy" (Barrel.program_bits isa g8 = Barrel.bits isa (Barrel.words (find "uart" "transmitter") isa)))
    [ Barrel.A; Barrel.B ];
  (* the first start (Barrel_image's pre-run and ready copy, Bhost
     "first"): on every board's image, the pre-run then the ready path to
     the entry's segment end gives, symbolically, the registers, flags,
     port configuration and channel ops the entry's own order gives; and
     the uart's line setup is done before go (its first item within a few
     slots of cycle 0) *)
  let module B = Js_asic.Bisa in
  let module H = Js_asic.Bhost in
  let sym ops =
    let regs = Array.init 9 (fun r -> Printf.sprintf "in%d" r) and log = ref [] in
    List.iter
      (fun (o : B.op) ->
        let e = B.effects o in
        let ins = List.map (fun r -> regs.(r)) e.r @ if e.rf then [ regs.(8) ] else [] in
        let v = Printf.sprintf "%s(%s)" (B.show o) (String.concat "," ins) in
        (* per port its configuration, per channel its ops, in order *)
        (match o with
        | Pcfg { p; _ } -> log := (Printf.sprintf "p%d" p, v) :: !log
        | Push { ch; _ } | Pop { ch; _ } | Chk { ch } -> log := (Printf.sprintf "ch%d" ch, v) :: !log
        | _ -> ());
        List.iter (fun r -> regs.(r) <- v) e.w;
        if e.wf then regs.(8) <- v)
      ops;
    (Array.to_list regs, List.stable_sort (fun (a, _) (b, _) -> compare a b) (List.rev !log))
  in
  let firsts = ref 0 in
  List.iter
    (fun (name, p) ->
      let ir = Protodsl.Proto.ir p in
      let b = Barrel_image.of_program ~board:name ir (Barrel.compile_program name ir) in
      let prog = Array.map B.decode_a b.image.prog in
      List.iter
        (fun (th : H.thread) ->
          List.iter
            (fun (tr, (f : H.first)) ->
              let pc = List.assoc tr th.entries in
              let n = Printf.sprintf "%s/%s %s: first" name th.inst tr in
              let seg, _ = Barrel_image.setup_segment prog pc in
              let e = pc + Array.length seg in
              (match f.pre with
              | None -> check (n ^ ": no pre-run, ready at the entry") (f.ready_pc = pc)
              | Some pre ->
                  incr firsts;
                  let rec upto pc stop = if pc >= Array.length prog || stop prog.(pc) then [] else prog.(pc) :: upto (pc + 1) stop in
                  let pre_ops = upto pre (function B.Done -> true | _ -> false) in
                  let ready_ops =
                    if f.ready_pc >= pc && f.ready_pc <= e then Array.to_list (Array.sub prog f.ready_pc (e - f.ready_pc))
                    else (
                      let ops = upto f.ready_pc (function B.Jmp _ -> true | _ -> false) in
                      check (n ^ ": the ready copy jumps to the segment's end") (prog.(f.ready_pc + List.length ops) = B.Jmp { target = e });
                      ops)
                  in
                  check (n ^ ": pre-run ops are line setup") (List.for_all Barrel_image.movable pre_ops);
                  check (n ^ ": pre-run + ready = the entry's order") (sym (pre_ops @ ready_ops) = sym (Array.to_list seg)));
              let first = match List.find_opt (fun i -> b.image.slot_table.(i) = th.tid) (List.init 8 Fun.id) with Some i -> i | None -> 0 (* not in the table: the image does not fit *) in
              check (n ^ ": ready cycle") (f.ready = Barrel_image.ready_cycles ~first prog f.ready_pc th.t_slots && f.ready >= first + 1 + 4))
            th.firsts)
        b.image.threads;
      if name = "uart" then
        List.iter
          (fun (th : H.thread) ->
            let f = List.assoc (List.hd th.entries |> fst) th.firsts in
            let bound = if th.inst = "receiver" then 8 else 64 in
            check (Printf.sprintf "uart/%s: a pre-run, ready %d <= %d at %d slot" th.inst f.ready bound th.t_slots) (f.pre <> None && f.ready <= bound))
          b.image.threads)
    All_boards.all;
  check (Printf.sprintf "pre-runs on most boards (%d)" !firsts) (!firsts >= 20);
  if !fails > 0 then (
    Printf.printf "%d failures\n" !fails;
    exit 1)
  else Printf.printf "barrel: %d instances on A and B: ok\n" (List.length insts)
