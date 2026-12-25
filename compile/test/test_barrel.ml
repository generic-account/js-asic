(* The barrel targets: every instance of every board compiles on ISA A and
   ISA B (but those with a [stable] longer than the condition unit's 4
   chained held entries, 16k cycles: [long_stable]), every word encodes and decodes to itself, and the size and fit
   report holds together (B packs A's ops two a word; a few slot counts
   and fits the study relies on). *)
open Jscompile

let fails = ref 0

let check what ok =
  if not ok then (
    incr fails;
    Printf.printf "FAIL %s\n" what)

(* rejected by the condition unit's size: ms-long [stable]s *)
let long_stable =
  [ "cec/cec_device"; "dali/controller"; "dali/monitor"; "dmx512/transmitter"; "dmx512/receiver"; "ir_nec/ir_tx"; "ir_nec/ir_rx"; "lin/lin_node"; "usb_ls/usb_device"; "wiegand/wiegand_reader" ]

let contains s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let () =
  let insts = List.concat_map (fun (name, p) -> Barrel.compile_program name (Protodsl.Proto.ir p)) All_boards.all in
  check (Printf.sprintf "49 instances (%d)" (List.length insts)) (List.length insts = 49);
  List.iter
    (fun (i : Barrel.inst) ->
      let n = i.board ^ "/" ^ i.name in
      (match i.error with
      | Some m when List.mem n long_stable -> check (n ^ ": rejected for a long stable: " ^ m) (contains m "held entries chained")
      | Some m -> check (n ^ ": " ^ m) false
      | None -> check (n ^ ": compiles, expected a long-stable reject") (not (List.mem n long_stable)));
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
      (* the decision point after spi's command byte: the receive split
         decides after the first bit *)
      slots_are "spi_pair" "spi_target#1" isa (Some 1);
      (* boards and combos *)
      let boards = Barrel.board_groups insts |> List.filter (fun (g : Barrel.group) -> List.length g.members > 1) in
      check "15 multi-process boards" (List.length boards = 15);
      let combos = Barrel.combo_groups insts in
      check "13 combos" (List.length combos = 13);
      let fits name = let _, _, _, _, p = Barrel.group_fit isa (List.find (fun (g : Barrel.group) -> g.g_name = name) (boards @ combos)) in p = [] in
      List.iter (fun g -> check (g ^ " fits") (fits g)) [ "uart"; "dshot"; "ethernet"; "8 uart tx"; "8 dshot"; "4 dshot_bidir" ];
      List.iter (fun g -> check (g ^ " does not fit") (not (fits g))) [ "i2s_slave + can_fd + usb + ws2812 x2"; "8 x usb"; "qspi + 8 slow"; "eth + 8 others" ];
      (* one program copy per process *)
      let g8 = List.find (fun (g : Barrel.group) -> g.g_name = "8 uart tx") combos in
      check "8 uart tx: one copy" (Barrel.program_bits isa g8 = Barrel.bits isa (Barrel.words (find "uart" "transmitter") isa)))
    [ Barrel.A; Barrel.B ];
  (* the condition unit: ethernet's entries, the held ones in 0-3:
     carrier_lost (rd unchanged for 12 samples: one held entry over a =
     a', LUT 9999, thr 10), quiet and busy on it (thr 575, 26), clear on
     busy (383); plain: ~busy & a soft flag, ~carrier_lost *)
  let image b names =
    let ir = Protodsl.Proto.ir (List.assoc b All_boards.all) in
    let insts = List.filter (fun (i : Barrel.inst) -> i.board = b) insts in
    List.filter (fun ((ii : Protodsl.Ir.instance), _) -> names = [] || List.mem ii.i_name names) (List.combine ir.instances insts)
  in
  let eth = Barrel_image.build ~board:"ethernet" (image "ethernet" []) ~copies:[] in
  check "ethernet image loads" (eth.problems = []);
  let show (a, l, c, t) = Printf.sprintf "%x %x %x %d" a l c t in
  let want = [ "a0f 9999 1 10"; "a18 aaaa 1 575"; "a18 5555 1 26"; "a1a 5555 1 383"; "81a a0a 0 0"; "a18 5555 0 0" ] in
  check
    (Printf.sprintf "ethernet cond records: %s" (String.concat "; " (List.map show eth.image.conds)))
    (List.map show eth.image.conds = want);
  (* more than 8 entries chip-wide: the image says so (ethernet's 8 and an i2c node's) *)
  let both = Barrel_image.build ~board:"x" (image "ethernet" [] @ image "i2c_pair" [ "i2c_node#1" ]) ~copies:[] in
  check
    (Printf.sprintf "ethernet + i2c: too many entries (%s)" (String.concat "; " both.problems))
    (List.exists (fun m -> contains m "condition entries") both.problems);
  if !fails > 0 then (
    Printf.printf "%d failures\n" !fails;
    exit 1)
  else Printf.printf "barrel: %d instances on A and B: ok\n" (List.length insts)
