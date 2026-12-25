(* The barrel targets: every instance of every board compiles on ISA A and
   ISA B (but those with a [stable] longer than the condition unit's 4
   chained held entries at tick 256, 4.2M cycles: [long_stable]), every word encodes and decodes to itself, and the size and fit
   report holds together (B packs A's ops two a word; a few slot counts
   and fits the study relies on). Then the timing model between
   transfers (Barrel_time's junction) on three small programs. *)
open Jscompile

(* ---------------- Junctions: three small programs ---------------- *)

(* ws2812-like: one pulse send per pass of a machine state, nothing
   waits between. Its port is configured at each pass (a pulse line is
   not pinned), and tport takes a CFG only while idle: the next pixel's
   first item comes after the line went idle, at any slot count. *)
module Ws_like = struct
  open Protodsl.Proto

  let%pin dout = output
  let ws = line ~tx:dout ~idle:low (Timing.pulses ~zero:[ (high, cycles 24); (low, cycles 51) ] ~one:[ (high, cycles 48); (low, cycles 27) ] ())
  let%from_host pixels = bits 24 ~depth:16

  type state = Pixel
  type error = Underrun

  let%transaction show = [ machine Pixel (function Pixel -> [ send ws [ stream pixels ~else_:[ fail Underrun ] ]; goto Pixel ]) ]
  let%process strip = [ show ]
  let%program board = chip [ place strip [ dout => uo 0 ] ]
end

(* The same with a hold between: the DSL times it from the end of the
   send, the lowering from its ADDT (after the send's held level, which
   waits for the last item), so it covers the work before it, not the
   work after it (the setup's wait for idle and the rest) *)
module Ws_held = struct
  open Protodsl.Proto

  let%pin dout = output
  let ws = line ~tx:dout ~idle:low (Timing.pulses ~zero:[ (high, cycles 24); (low, cycles 51) ] ~one:[ (high, cycles 48); (low, cycles 27) ] ())
  let%from_host pixels = bits 24 ~depth:16

  type state = Pixel
  type error = Underrun

  let%transaction show = [ machine Pixel (function Pixel -> [ send ws [ stream pixels ~else_:[ fail Underrun ] ]; hold (cycles 2000); goto Pixel ]) ]
  let%process strip = [ show ]
  let%program board = chip [ place strip [ dout => uo 0 ] ]
end

(* A fixed-period line, pinned (configured once, at the machine's start):
   back-to-back 1-bit words with a count's work between. The work fits
   one bit time only with more slots. *)
module Counter = struct
  open Protodsl.Proto

  let%pin tx = output
  let l = line ~tx ~idle:high (Timing.period (cycles 40))
  let%var v = bits 16 and a = bits 16 and b = bits 16

  type state = S

  let%transaction run =
    [ machine S (function S -> [ send l [ field v.:[0, 0] ]; v := v +:. 1; a := a +: v; b := b ^: a; a := a +: b; goto S ]) ]

  let%process counter = [ run ]
  let%program board = chip [ place counter [ tx => uo 0 ] ]
end

let one_inst name p = match Barrel.compile_program name (Protodsl.Proto.ir p) with [ i ] -> i | _ -> failwith name

let fails = ref 0

let check what ok =
  if not ok then (
    incr fails;
    Printf.printf "FAIL %s\n" what)

(* r3-b2: receives and their ends. A hunt within n bits whose else_ goes
   on to the steps after the receive (proto.mli); a state machine that
   receives and loops; a pulse-line receive that answers (by_receiver). *)
module Hunter = struct
  open Protodsl.Proto

  let%pin rx = input
  let plain_rx = line ~rx ~bit_order:Msb_first (Timing.period (cycles 20))
  let%param within = bits 8
  let%var r = bits 8
  let%to_host got = bits 8

  let%transaction hunt = [ receive plain_rx ~hunt:(of_int ~width:8 0x7E) ~within ~else_:[ r := ones 8 ] [ field r ]; push got r ]
  let%process hunter = [ hunt ]
  let%program board = chip [ place hunter [ rx => ui 0 ] ]
end

module Poller = struct
  open Protodsl.Proto

  let%pin rx = input
  let l = line ~rx (Timing.period (cycles 20))
  let%var r = bits 8
  let%to_host got = bits 8

  type state = Poll

  let%transaction poll = [ machine Poll (function Poll -> [ receive l [ field r ]; push got r; hold (cycles 100); goto Poll ]) ]
  let%process poller = [ poll ]
  let%program board = chip [ place poller [ rx => ui 0 ] ]
end

module Answer = struct
  open Protodsl.Proto

  let%pin dq = open_drain
  let slots = line ~tx:dq ~rx:dq ~bit_order:Lsb_first (Timing.pulses ~zero:[ (low, cycles 3600); (released, cycles 600) ] ~one:[ (low, cycles 360); (released, cycles 3840) ] ~read:(cycles 1800) ())
  let%var cmd = bits 8
  let%param d0 = bits 8

  let%transaction serve = [ receive slots [ field cmd ]; receive slots [ by_receiver [ field d0 ] ] ]
  let%process device = [ serve ]
  let%program board = chip [ place device [ dq => uio 0 ] ]
end

(* wait (falls rx); receive (Manchester, 20 cycles a bit): the receive's
   item must be in the port before bit 0's middle, 10 cycles after the
   fall *)
module Mrx = struct
  open Protodsl.Proto

  let%pin rx = input
  let mrx = line ~rx ~coding:Manchester (Timing.period (cycles 20))
  let%var r = bits 8
  let%to_host got = bits 8

  let%transaction m_receive = [ wait (falls rx); receive mrx [ field r ]; push got r ]
  let%process m_receiver = [ m_receive ]
  let%program board = chip [ place m_receiver [ rx => ui 0 ] ]
end

(* Every path of the code from each entry (CALLs followed): the ports
   with a repeating RX item armed (OUT keep rep, until PABORT); [at_end]
   sees them at each DONE / FAIL, and whether the path pushed, [on_op]
   each op with them *)
let paths ?(on_op = fun _ _ -> ()) (r : Barrel_lower.result) at_end =
  let code = Array.of_list r.code in
  let pc_of = Hashtbl.create 16 in
  Array.iteri (fun i -> function Barrel_code.Lab l -> Hashtbl.replace pc_of l i | Barrel_code.Op _ -> ()) code;
  let seen = Hashtbl.create 64 in
  let rec go pc armed stack pushed =
    let go pc armed stack = go pc armed stack (pushed || (pc < Array.length code && match code.(pc) with Barrel_code.Op (Push _) -> true | _ -> false)) in
    if pc < Array.length code && not (Hashtbl.mem seen (pc, armed, stack, pushed)) then (
      Hashtbl.replace seen (pc, armed, stack, pushed) ();
      match code.(pc) with
      | Barrel_code.Lab _ -> go (pc + 1) armed stack
      | Barrel_code.Op o -> (
          on_op o armed;
          let tgt l = Hashtbl.find pc_of l in
          let armed' =
            match o with
            | Out { p; f = { keep = true; rep = true; tx = false; _ }; _ } -> List.sort_uniq compare (p :: armed)
            | Pabort { p } -> List.filter (( <> ) p) armed
            | _ -> armed
          in
          match o with
          | Done | Fail _ -> at_end o armed' pushed
          | Ret -> (match stack with k :: rest -> go k armed' rest | [] -> ())
          | Call { target } -> if List.length stack < 8 then go (tgt target) armed' ((pc + 1) :: stack)
          | Jmp { target } | B { cc = Always; target } -> go (tgt target) armed' stack
          | _ ->
              (match Barrel_code.target o with Some l -> go (tgt l) armed' stack | None -> ());
              go (pc + 1) armed' stack))
  in
  List.iter (fun (_, l) -> go (Hashtbl.find pc_of l) [] [] false) r.entries

let r3_b2 () =
  let lowered name p = match (one_inst name p).lowered with Some r -> r | None -> failwith name in
  (* the hunt: its item reads the pattern's register (kept), no RX item
     armed at DONE, and the else path pushes too *)
  let h = lowered "hunter" Hunter.board in
  let pat = ref false in
  List.iter (function Barrel_code.Op (Ldi { imm = 0x7E; _ }) -> pat := true | _ -> ()) h.code;
  check "hunter: the hunt item's pattern is loaded" !pat;
  paths h (fun _ armed pushed ->
      check "hunter: every end pushes (the else goes on to the push)" pushed;
      check (Printf.sprintf "hunter: no RX item armed at the end (%s)" (String.concat "," (List.map string_of_int armed))) (armed = []));
  (* the poller: its receive stops before the goto (no second item
     queued behind a running one) *)
  let pl = lowered "poller" Poller.board in
  paths pl
    ~on_op:(fun o armed ->
      match o with
      | Out { p; f = { keep = true; rep = true; _ }; _ } -> check (Printf.sprintf "poller: port %d armed twice" p) (not (List.mem p armed))
      | _ -> ())
    (fun _ _ _ -> ());
  (* the answer: the RX item stops before our segment *)
  let a = lowered "answer" Answer.board in
  paths a
    ~on_op:(fun o armed ->
      match o with Out { p; f = { seg = true; _ }; _ } -> check (Printf.sprintf "answer: RX item armed under the answer on %d" p) (not (List.mem p armed)) | _ -> ())
    (fun _ armed _ -> check "answer: no RX item armed at the end" (armed = []));
  (* each answer symbol's last segment is marked last (the port idles after it: no underrun) *)
  let ac = List.filter_map (function Barrel_code.Op o -> Some o | Lab _ -> None) a.code in
  let rec lasts = function
    | Js_asic.Bisa.Out { f = { seg = true; last; _ }; _ } :: (o :: _ as r) ->
        (match o with Js_asic.Bisa.Ldi _ -> () | _ -> check "answer: a symbol's last segment is marked last" last);
        lasts r
    | _ :: r -> lasts r
    | [] -> ()
  in
  lasts ac;
  (* and its released tail ends early by the wake (the next WAIT is in
     place before the master's next fall): 3600 + 600 - 56, 360 + 3840 - 56 *)
  let rec tails cur acc = function
    | Js_asic.Bisa.Ldi { imm; _ } :: r -> tails imm acc r
    | Js_asic.Bisa.Out { f = { seg = true; last; _ }; _ } :: r -> if last then List.rev (cur :: acc) :: tails 0 [] r else tails cur (cur :: acc) r
    | _ :: r -> tails cur acc r
    | [] -> []
  in
  let syms = List.filter (fun l -> List.length l = 2) (tails 0 [] ac) in
  check (Printf.sprintf "answer: symbols end 56 early (%s)" (String.concat "; " (List.map (fun l -> String.concat "+" (List.map string_of_int l)) syms)))
    (syms <> [] && List.for_all (fun l -> List.fold_left ( + ) 0 l = 4200 - 56) syms);
  (* the Manchester receive after its edge: configured before the wait
     (the OUT is the op after it), and timed from the edge: 2 slots (1
     slot: the item 13 cycles after the fall is seen, 9 at 2) *)
  let m = one_inst "mrx" Mrx.board in
  let mc = match m.lowered with Some r -> List.filter_map (function Barrel_code.Op o -> Some o | Lab _ -> None) r.code | None -> [] in
  let rec after_wait = function Js_asic.Bisa.Wait _ :: o :: _ -> Some o | _ :: r -> after_wait r | [] -> None in
  check "mrx: the RX item is the op after the wait" (match after_wait mc with Some (Out { f = { keep = true; _ }; _ }) -> true | _ -> false);
  check "mrx: no PCFG of the port after the wait" (not (List.exists (function Js_asic.Bisa.Pcfg { p = 15; _ } -> true | _ -> false) (match List.find_index (function Js_asic.Bisa.Wait _ -> true | _ -> false) mc with Some i -> List.filteri (fun j _ -> j > i) mc | None -> [])));
  check (Printf.sprintf "mrx: 2 slots (%s)" (match m.slots_a with Some k -> string_of_int k | None -> ">8")) (m.slots_a = Some 2);
  (* it sends d0 (a param: read, never stored) *)
  check "answer: d0 is sent, not stored" (not (List.exists (function Barrel_code.Op (St _) -> true | _ -> false) a.code))
(* /r3-b2 *)

let junctions () =
  let xfer0 (i : Barrel.inst) = match i.lowered with Some { xfers = x :: _; _ } -> x | _ -> failwith i.name in
  (* ws-like: a junction from its own send, missing at any slot count; alone it needs 1 *)
  let w = one_inst "ws_like" Ws_like.board in
  let x = xfer0 w in
  check "ws_like: the send follows itself" (List.exists (fun ((y : Barrel_lower.xfer), _) -> y == x) x.x_from);
  let r = Barrel_time.analyse Barrel_time.A x in
  check "ws_like: alone 1 slot" (r.slots_alone = Some 1);
  check "ws_like: between pixels late at any slot count" (r.slots = None);
  check "ws_like: the instance does not meet timing; its image runs with 1" (w.slots_a = None && w.alone_a = Some 1);
  (* how late at 1 slot: the PCFGs wait for idle, then the rest of the
     setup and the first bit's ops to its first OUT (8 cycles each on A),
     the pipe and the accept, all after the line's end *)
  let lateness_of (x : Barrel_lower.xfer) k =
    List.filter_map
      (fun ((y : Barrel_lower.xfer), gap) ->
        let _, fin = Barrel_time.simulate y (Barrel_time.events Barrel_time.A y) k in
        Barrel_time.junction Barrel_time.A y fin gap x k)
      x.x_from
  in
  let lateness = lateness_of x in
  check "ws_like: a junction is timed" (lateness 1 <> []);
  List.iter (fun l -> check (Printf.sprintf "ws_like: late %d at 1 slot (at least 8 cycles an op after the idle)" l) (l >= 8 * 6)) (lateness 1);
  List.iter (fun l -> check (Printf.sprintf "ws_like: still late at 8 slots (%d)" l) (l > 0)) (lateness 8);
  (* with a hold between: in time at 1 slot *)
  let h = one_inst "ws_held" Ws_held.board in
  let xh = xfer0 h in
  check "ws_held: a junction through the hold" (xh.x_from <> [] && List.for_all (fun (_, g) -> List.exists (function Barrel_lower.Ghold 2000 -> true | _ -> false) g) xh.x_from);
  (match (lateness 1, lateness_of xh 1) with
  | [ l ], [ lh ] -> check (Printf.sprintf "ws_held: the hold covers the work before it (late %d, without it %d)" lh l) (lh > 0 && lh < l)
  | _ -> check "ws_held: one junction each" false);
  (* the pinned counter: alone 1 slot, more for the work between words *)
  let c = one_inst "counter" Counter.board in
  let xc = xfer0 c in
  let rc = Barrel_time.analyse Barrel_time.A xc in
  check "counter: the send follows itself" (xc.x_from <> []);
  check (Printf.sprintf "counter: alone %s" (match rc.slots_alone with Some k -> string_of_int k | None -> ">8")) (rc.slots_alone = Some 1);
  check (Printf.sprintf "counter: more slots for the work between words (%s)" (match rc.slots with Some k -> string_of_int k | None -> ">8"))
    (match rc.slots with Some k -> k > 1 | None -> false)
(* rejected by the condition unit's size: [stable]s past 4 chained held
   entries at the slowest tick (4 x 4095 x 256 cycles, 70 ms at 60 MHz):
   dali's 0.5 s, dmx512's 1 s, ir_nec's 108 ms, lin's 4 s *)
let long_stable = [ "dali/controller"; "dmx512/receiver"; "ir_nec/ir_tx"; "lin/lin_node" ]

let contains s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let () =
  junctions ();
  r3_b2 () (* r3-b2 *);
  let insts = List.concat_map (fun (name, p) -> Barrel.compile_program name (Protodsl.Proto.ir p)) All_boards.all in
  check (Printf.sprintf "49 instances (%d)" (List.length insts)) (List.length insts = 49);
  List.iter
    (fun (i : Barrel.inst) ->
      let n = i.board ^ "/" ^ i.name in
      (match i.error with
      | Some m when List.mem n long_stable -> check (n ^ ": rejected for a long stable: " ^ m) (contains m "held entries chained")
      | Some m when contains m "held entries chained" -> check (n ^ ": " ^ m) false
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
  if (find "dali" "controller").lowered <> None || not (List.mem "dali/controller" long_stable) then
    check "dali/controller: the forward frame reads its rx pin (a chip net)" (Barrel.nets (find "dali" "controller") = 1);
  let slots_are b n isa s = check (Printf.sprintf "%s/%s slots (ISA %s)" b n (Barrel.isa_name isa)) (Barrel.slots (find b n) isa = s) in
  (* each transfer alone (ISA A) *)
  let so = function Some k -> string_of_int k | None -> ">8" in
  let alone_is b n s = check (Printf.sprintf "%s/%s slots alone %s" b n (so (find b n).alone_a)) ((find b n).alone_a = s) in
  alone_is "uart" "transmitter" (Some 1);
  alone_is "uart" "receiver" (Some 1);
  alone_is "dshot" "esc_driver#1" (Some 1);
  (* the bit subroutine's call and the work between two calls (a byte's
     store, the next call): an overrun of the 1-bit reads at any count *)
  alone_is "usb_ls" "usb_device" None;
  (* the decision point after spi's command byte: the receive split
     decides after the first bit *)
  alone_is "spi_pair" "spi_target#1" (Some 1);
  List.iter
    (fun isa ->
      (* between transfers: each of these reconfigures its port (a PCFG,
         which waits for idle) or re-arms its receive before the next
         transfer on it, with nothing waiting between: late at any slot
         count *)
      slots_are "uart" "transmitter" isa None;
      slots_are "uart" "receiver" isa None;
      slots_are "dshot" "esc_driver#1" isa None;
      slots_are "spi_pair" "spi_target#1" isa None;
      (* boards and combos *)
      let boards = Barrel.board_groups insts |> List.filter (fun (g : Barrel.group) -> List.length g.members > 1) in
      check "15 multi-process boards" (List.length boards = 15);
      let combos = Barrel.combo_groups insts in
      check "13 combos" (List.length combos = 13);
      let fits name = let _, _, _, _, p = Barrel.group_fit isa (List.find (fun (g : Barrel.group) -> g.g_name = name) (boards @ combos)) in p = [] in
      List.iter (fun g -> check (g ^ " fits") (fits g)) [ "ethernet" ];
      List.iter (fun g -> check (g ^ " does not fit") (not (fits g))) [ "uart"; "dshot"; "i2s_slave + can_fd + usb + ws2812 x2"; "8 x usb"; "qspi + 8 slow"; "eth + 8 others" ];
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
  (* the data SRAM aside: eth_tx's 1514-byte ring is unpacked since its
     first stream moves one word (round 2 item 2), 1586 words > 1024 *)
  check (Printf.sprintf "ethernet image loads but for its rings (%s)" (String.concat "; " eth.problems)) (List.for_all (fun m -> contains m "data SRAM") eth.problems);
  let show (a, l, c, t) = Printf.sprintf "%x %x %x %d" a l c t in
  let want = [ "a0f 9999 1 10"; "a18 aaaa 1 575"; "a18 5555 1 26"; "a1a 5555 1 383"; "81a a0a 0 0"; "a18 5555 0 0" ] in
  check
    (Printf.sprintf "ethernet cond records: %s" (String.concat "; " (List.map show eth.image.conds)))
    (List.map show eth.image.conds = want);
  (* long held times (Cond_net.pieces): the smallest tick whose thr fits,
     a remainder chained, exact (thr x u summed); the ticks are the
     chip's (Cond.tick_unit at Cond.chip.tick) *)
  let module CN = Protodsl.Cond_net in
  check "cond ticks = Cond.tick_unit" (List.for_all (fun (ts, u) -> Js_asic.Cond.tick_unit ~tick:Js_asic.Cond.chip.tick ts = u) CN.ticks);
  List.iter
    (fun (h, want) ->
      let got = CN.pieces h in
      check
        (Printf.sprintf "held %d: %s" h (String.concat " + " (List.map (fun (t, ts) -> Printf.sprintf "%dx%d" t (List.assoc ts CN.ticks)) got)))
        (got = want && List.fold_left (fun a (t, ts) -> a + (t * List.assoc ts CN.ticks)) 0 got = h))
    [ (4095, [ (4095, 0) ]); (4096, [ (256, 1) ]); (50000, [ (3125, 1) ]); (50001, [ (3125, 1); (1, 0) ]); (1048320, [ (4095, 2) ]); (1048575, [ (4095, 2); (255, 0) ]); (2000000, [ (4095, 2); (3717, 2); (128, 0) ]) ];
  (* more than 8 entries chip-wide: the image says so (ethernet's 8 and an i2c node's) *)
  let both = Barrel_image.build ~board:"x" (image "ethernet" [] @ image "i2c_pair" [ "i2c_node#1" ]) ~copies:[] in
  check
    (Printf.sprintf "ethernet + i2c: too many entries (%s)" (String.concat "; " both.problems))
    (List.exists (fun m -> contains m "condition entries") both.problems);
  if !fails > 0 then (
    Printf.printf "%d failures\n" !fails;
    exit 1)
  else Printf.printf "barrel: %d instances on A and B: ok\n" (List.length insts)
