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
  (* round 2 bugs (translation validation, docs/verification.md): a
     checked region's OFF waits for its last readback (an IN of the port
     between a mon/arb word and the OFF, in straight-line code), and a
     one-word stream of a byte channel moves one word (no paired POP or
     PUSH on such a channel) *)
  List.iter
    (fun (i : Barrel.inst) ->
      match i.lowered with
      | None -> ()
      | Some r ->
          let n = i.board ^ "/" ^ i.name in
          let pending = ref [] in
          List.iter
            (function
              | Barrel_code.Lab _ -> pending := []
              | Barrel_code.Op (o : Js_asic.Bisa.op) -> (
                  match o with
                  | Out { p; f; _ } when f.mon || f.arb -> if not (List.mem p !pending) then pending := p :: !pending
                  | In { p; _ } -> pending := List.filter (( <> ) p) !pending
                  | Off _ ->
                      if !pending <> [] then check (n ^ ": an OFF before the readback of a monitored or arbitration word") false;
                      pending := []
                  | o when Js_asic.Bisa.jumps o -> pending := []
                  | _ -> ()))
            r.unopt)
    insts;
  let find b n = List.find (fun (i : Barrel.inst) -> i.board = b && i.name = n) insts in
  let ops b n = match (find b n).lowered with Some r -> Barrel_code.ops_of r.unopt | None -> [] in
  check "ethernet/eth_tx: no paired POP (its first stream is one word)"
    (not (List.exists (function Js_asic.Bisa.Pop { pair = true; _ } -> true | _ -> false) (ops "ethernet" "eth_tx")));
  (* a run-time count's read-back (jtag's final byte, ~bits ~into): the IN
     takes the OUT's count register, not the field's width *)
  let rec rt_ok = function
    | Js_asic.Bisa.Out { p; n = Nr c; f; _ } :: In { p = q; n; _ } :: rest when f.keep && p = q -> n = Nr c && rt_ok rest
    | _ :: rest -> rt_ok rest
    | [] -> true
  in
  check "jtag/jtag_host: a run-time count's read-back IN has the OUT's count" (rt_ok (ops "jtag" "jtag_host"));
  check "jtag/jtag_host: a run-time count read back"
    (List.exists (function Js_asic.Bisa.In { n = Nr _; _ } -> true | _ -> false) (ops "jtag" "jtag_host"));
  check "dali/controller: the forward frame reads its rx pin (a chip net)" (Barrel.nets (find "dali" "controller") = 1);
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
  (* shared clock pins (bchip pin drivers 1 + j, 3): jtag's TCK (uo0, chip
     port 8) clocked by the tap (TMS, port 9) and scan (TDI, port 10)
     ports, a pair; qspi's SCK by spi tx (io0), spi rx (io1) and quad
     (lanes) ports, all four nets (the last repeated) *)
  List.iter
    (fun (b, want_ck, want_drv) ->
      let p = List.assoc b All_boards.all in
      let ir = Protodsl.Proto.ir p in
      let members = List.filter (fun (i : Barrel.inst) -> i.board = b) insts in
      let bi = Barrel_image.of_program ~board:b ir members in
      check (Printf.sprintf "%s image fits (%s)" b (String.concat "; " bi.problems)) (bi.problems = []);
      check (Printf.sprintf "%s clock nets" b) (bi.image.cknets = want_ck);
      check (Printf.sprintf "%s pin drivers" b) (bi.image.pindrv = want_drv))
    [ ("jtag", [ 9; 10 ], [ (8, 1) ]); ("qspi", [ 1; 4; 2; 2 ], [ (8, 3) ]) ];
  (* the hand-over: the code waits for the peers (PCFG p, x127) of a shared
     clock pin, and only there *)
  List.iter
    (fun (b, n, want) ->
      match (find b n).lowered with
      | Some r ->
          let waits =
            Array.to_list (Barrel_code.layout_a r.code).a_ops
            |> List.filter_map (function Js_asic.Bisa.Pcfg { p; reg = 3; sub; _ } when sub = Js_asic.Tport.x_none -> Some p | _ -> None)
            |> List.sort_uniq compare
          in
          check (Printf.sprintf "%s/%s: waits on ports [%s]" b n (String.concat "; " (List.map string_of_int waits))) (waits = want)
      | None -> ())
    [ ("jtag", "jtag_host", [ 9; 10 ]); ("qspi", "flash_reader", [ 1; 2; 4 ]); ("uart", "transmitter", []); ("spi_pair", "spi_target#1", []) ];
  if !fails > 0 then (
    Printf.printf "%d failures\n" !fails;
    exit 1)
  else Printf.printf "barrel: %d instances on A and B: ok\n" (List.length insts)
