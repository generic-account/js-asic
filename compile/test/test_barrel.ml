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

(* r3-b1: two edge waits with ~elapsed: the second's CLR comes right
   after the first's WAIT, before the elapsed work (TIME, SUB, ST) *)
module Edges = struct
  open Protodsl.Proto

  let%pin a = input
  let%var e1 = bits 16 and e2 = bits 16

  let%transaction t = [ wait (rises a) ~elapsed:e1; wait (falls a) ~elapsed:e2 ]
  let%process p = [ t ]
  let%program board = chip [ place p [ a => ui 0 ] ]
end

(* r3-b1: two ~ons: a cut drops every pending one (the reference's
   after_cut), so each handler clears both fired bits *)
module Two_ons = struct
  open Protodsl.Proto

  let%pin a = input and b = input and o = output

  type state = Idle | A | B

  let%transaction t =
    [ machine Idle ~on:[ (is a high, A); (is b high, B) ] (function
        | Idle -> [ hold (cycles 100); goto Idle ]
        | A -> [ drive o high; goto Idle ]
        | B -> [ drive o low; goto Idle ]) ]

  let%process p = [ t ]
  let%program board = chip [ place p [ a => ui 0; b => ui 1; o => uo 0 ] ]
end

(* r3-b1: 2 lanes on uo pins: the chip's lanes are 4, on uio0..3 only *)
module Lanes2 = struct
  open Protodsl.Proto

  let%pin k = output and d1 = output and d0 = output
  let ltx = line ~tx:(lanes [ d1; d0 ]) (Timing.clocked ~sample:Rise k ~t_low:(cycles 6) ~t_high:(cycles 6))
  let%param b = bits 8
  let%transaction t = [ send ltx [ field b ] ]
  let%process p = [ t ]
  let%program board = chip [ place p [ k => uo 0; d1 => uo 1; d0 => uo 2 ] ]
end

(* r3-b1: a receive on our clock with its data on a ui pin (no clock-out
   there): the clock port sends a word per data word *)
module Ck_rx = struct
  open Protodsl.Proto

  let%pin c = output and d = input
  let l = line ~rx:d (Timing.clocked ~sample:Fall ~idle:low c ~t_low:(cycles 6) ~t_high:(cycles 6))
  let%result r = bits 8
  let%transaction t = [ receive l [ field r ] ]
  let%process p = [ t ]
  let%program board = chip [ place p [ c => uo 0; d => ui 0 ] ]
end

(* r3-b1: our clock (no clock-out), SPI mode 1 (Fall, idle low): a bit
   is high (t_high), then low (t_low); the clock port's word is zeros
   (Manchester: high for a, low for b), a = t_high *)
module Ck_m1 = struct
  open Protodsl.Proto

  let%pin c = output and d = input
  let l = line ~rx:d (Timing.clocked ~sample:Fall ~idle:low c ~t_low:(cycles 4) ~t_high:(cycles 7))
  let%result r = bits 8
  let%transaction t = [ receive l [ field r ] ]
  let%process p = [ t ]
  let%program board = chip [ place p [ c => uo 0; d => ui 0 ] ]
end

(* r3-b1: a long hold (over t_max) is exact: the remainder from now, each
   chunk from the last T *)
module Long_hold = struct
  open Protodsl.Proto

  let%pin o = output
  let%transaction t = [ drive o high; hold (cycles 100_001); drive o low ]
  let%process p = [ t ]
  let%program board = chip [ place p [ o => uo 0 ] ]
end

(* r3-b1: pins rest when a transaction ends: a driven inout is released,
   a driven output low (proto.mli, Pins) *)
module Rest = struct
  open Protodsl.Proto

  let%pin io = inout and o = output
  let%transaction t = [ drive io low; drive o high; hold (cycles 10) ]
  let%process p = [ t ]
  let%program board = chip [ place p [ io => uio 0; o => uo 0 ] ]
end

(* r3-b1: a send right after a wait: its setup (PCFGs, the LD of its
   word) goes before the WAIT, only the OUT after it *)
module Wait_send = struct
  open Protodsl.Proto

  let%pin sck = input and cs_n = input and miso = output
  let l = line ~tx:miso (Timing.clocked_by ~min_period:(cycles 12) ~sample:Fall sck)
  let%param tb = bits 8
  let%transaction t = [ wait (falls cs_n); send l [ field tb ] ]
  let%process p = [ t ]
  let%program board = chip [ place p [ sck => ui 0; cs_n => ui 1; miso => uo 0 ] ]
end

let one_inst name p = match Barrel.compile_program name (Protodsl.Proto.ir p) with [ i ] -> i | _ -> failwith name

let fails = ref 0

let check what ok =
  if not ok then (
    incr fails;
    Printf.printf "FAIL %s\n" what)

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
  (* r3-b1: a machine's pinned port setup comes before its ~on entries: an
     ~on taken at once (its level holds as the machine starts) jumps to
     its state, past anything after the check (spi_pair skipped its
     PCFGs). No port PCFG between an ON and the next label or jump
     (a conditional branch goes on). *)
  List.iter
    (fun (i : Barrel.inst) ->
      match i.lowered with
      | None -> ()
      | Some r ->
          let armed = ref false in
          List.iter
            (function
              | Barrel_code.Lab _ -> armed := false
              | Barrel_code.Op (o : Js_asic.Bisa.op) -> (
                  match o with
                  | On _ -> armed := true
                  | Pcfg { p; _ } when !armed && not (Js_asic.Bisa.is_cond_port p) ->
                      check (i.board ^ "/" ^ i.name ^ ": a port PCFG after an ~on's check") false;
                      armed := false
                  | B _ | Bi _ -> () (* the level check's branch: the run goes on *)
                  | o when Js_asic.Bisa.jumps o -> armed := false
                  | _ -> ()))
            r.unopt)
    insts;
  (match (one_inst "edges" Edges.board).lowered with
  | Some r ->
      let rec after_wait = function
        | Barrel_code.Op (Js_asic.Bisa.Wait _) :: Barrel_code.Lab _ :: Barrel_code.Op (Js_asic.Bisa.Pcfg { p; reg; _ }) :: _
        | Barrel_code.Op (Js_asic.Bisa.Wait _) :: Barrel_code.Op (Js_asic.Bisa.Pcfg { p; reg; _ }) :: _ ->
            Js_asic.Bisa.is_cond_port p && reg = Js_asic.Bisa.ca_clr
        | _ :: r -> after_wait r
        | [] -> false
      in
      check "edges: the falls wait's CLR right after the rises WAIT" (after_wait r.unopt)
  | None -> check "edges: compiles" false);
  (match (one_inst "two_ons" Two_ons.board).lowered with
  | Some r ->
      (* the handlers' CLRs: a mask of more than one entry each *)
      let clrs = List.filter_map (function Barrel_code.Op (Js_asic.Bisa.Pcfg { p; reg; b = I m; _ }) when Js_asic.Bisa.is_cond_port p && reg = Js_asic.Bisa.ca_clr -> Some m | _ -> None) r.unopt in
      let pops = List.filter (fun m -> m land (m - 1) <> 0) clrs in
      check (Printf.sprintf "two_ons: both handlers clear both fired bits (CLRs %s)" (String.concat " " (List.map string_of_int clrs))) (List.length pops = 2)
  | None -> check "two_ons: compiles" false);
  (match (one_inst "lanes2" Lanes2.board).error with
  | Some m -> check ("lanes2: rejected: " ^ m) (contains m "lanes")
  | None -> check "lanes2: 2 lanes on uo pins rejected" false);
  (match (one_inst "ck_rx" Ck_rx.board).lowered with
  | Some r ->
      check "ck_rx: the clock port (uo0, port 8) gets a word"
        (List.exists (function Js_asic.Bisa.Out { p = 8; f; _ } -> f.tx | _ -> false) (Barrel_code.ops_of r.unopt))
  | None -> check "ck_rx: compiles" false);
  (match (one_inst "ck_m1" Ck_m1.board).lowered with
  | Some r ->
      let ops = Barrel_code.ops_of r.unopt in
      let pc reg = List.find_map (function Js_asic.Bisa.Pcfg { p = 8; reg = g; b = I v; _ } when g = reg -> Some v | _ -> None) ops in
      let word = List.find_map (function Js_asic.Bisa.Out { p = 8; r; _ } -> Some r | _ -> None) ops in
      let ldi = match word with Some w -> List.find_map (function Js_asic.Bisa.Ldi { rd; imm } when rd = w -> Some imm | _ -> None) ops | None -> None in
      check "ck_m1: clock port a = t_high (7), b = t_low (4), word zeros" (pc 1 = Some 7 && pc 2 = Some 4 && ldi = Some 0)
  | None -> check "ck_m1: compiles" false);
  (match (one_inst "long_hold" Long_hold.board).lowered with
  | Some r ->
      let ops = Barrel_code.ops_of r.unopt in
      let k = (100_001 + Protodsl.Barrel_model.t_max - 1) / Protodsl.Barrel_model.t_max in
      let has o = List.mem o ops in
      check "long_hold: ADDT now+(n mod k), then ADDT T+n/k per chunk"
        (has (Js_asic.Bisa.Addt { b = I (100_001 mod k); base = 1 }) && has (Addt { b = I (100_001 / k); base = 0 })
        && not (has (Addt { b = I (100_001 / k); base = 1 })))
  | None -> check "long_hold: compiles" false);
  (match (one_inst "rest" Rest.board).lowered with
  | Some r ->
      let rec before_done = function
        | Js_asic.Bisa.Drv { p = 0; level = 2 } :: Drv { p = 8; level = 0 } :: Done :: _
        | Drv { p = 8; level = 0 } :: Drv { p = 0; level = 2 } :: Done :: _ -> true
        | _ :: r -> before_done r
        | [] -> false
      in
      check "rest: uio0 released, uo0 low before DONE" (before_done (Barrel_code.ops_of r.unopt))
  | None -> check "rest: compiles" false);
  (match (one_inst "wait_send" Wait_send.board).lowered with
  | Some r ->
      let rec after_wait = function
        | Barrel_code.Op (Js_asic.Bisa.Wait _) :: (Barrel_code.Op (Js_asic.Bisa.Out _) | Barrel_code.Lab _) :: _ -> true
        | _ :: r -> after_wait r
        | [] -> false
      in
      check "wait_send: only the OUT after the WAIT" (after_wait r.unopt)
  | None -> check "wait_send: compiles" false);
  (* r3-b1: a promoted var word's host home is a page word (its shadow,
     stored before each DONE), and a fired bit's CLR comes before the
     plain work after the op it waits behind (no ALU, LD, ST, TIME op
     right before a CLR) *)
  List.iter
    (fun (i : Barrel.inst) ->
      match i.lowered with
      | None -> ()
      | Some r ->
          let n = i.board ^ "/" ^ i.name in
          if List.exists (fun (_, h) -> match h with Barrel_layout.Reg _ -> true | Page _ -> false) r.layout.homes then
            check (n ^ ": a var word with no page home") false;
          let rec scan prev = function
            | Barrel_code.Op (Js_asic.Bisa.Pcfg { p; reg; _ } as o) :: rest when Js_asic.Bisa.is_cond_port p && reg = Js_asic.Bisa.ca_clr ->
                (match prev with
                | Some (Js_asic.Bisa.Alu _ | Ldi _ | Ld _ | St _ | Time _) -> check (n ^ ": a CLR after plain work") false
                | _ -> ());
                scan (Some o) rest
            | Barrel_code.Op o :: rest -> scan (Some o) rest
            | Barrel_code.Lab _ :: rest -> scan None rest
            | [] -> ()
          in
          scan None r.unopt)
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
     decides after the first 3 bits (r3-b1: a 1-bit keep word blocks the
     item behind it, tport) *)
  alone_is "spi_pair" "spi_target#1" (Some 1);
  (match (find "spi_pair" "spi_target#1").lowered with
  | Some r ->
      let rec two = function
        | Js_asic.Bisa.Out { p; n = N 3; f; _ } :: Out _ :: Out { p = q; n = N 5; _ } :: In { p = p'; n = N 3; _ } :: _ when p = q && p = p' && f.keep && not f.rep -> true
        | _ :: r -> two r
        | [] -> false
      in
      check "spi_target: the split's 3-bit word, the tx port's word, the rest's item, then the IN" (two (Barrel_code.ops_of r.unopt))
  | None -> ());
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
  (* r3-b1: the spare slot entries go to the threads (each to the next
     even count while they fit); the fit report keeps the count needed *)
  let ub = Barrel_image.build ~board:"uart" (image "uart" []) ~copies:[] in
  let need = List.fold_left (fun s (i : Barrel.inst) -> s + match i.alone_a with Some k -> k | None -> 0) 0 (List.filter (fun (i : Barrel.inst) -> i.board = "uart") insts) in
  check
    (Printf.sprintf "uart: spare slots to its threads (table %s, used %d of %d)"
       (String.concat " " (Array.to_list (Array.map string_of_int ub.image.slot_table))) ub.slots_used need)
    (Array.for_all (fun t -> t >= 0) ub.image.slot_table && ub.slots_used = need);
  (* more than 8 entries chip-wide: the image says so (ethernet's 8 and an i2c node's) *)
  let both = Barrel_image.build ~board:"x" (image "ethernet" [] @ image "i2c_pair" [ "i2c_node#1" ]) ~copies:[] in
  check
    (Printf.sprintf "ethernet + i2c: too many entries (%s)" (String.concat "; " both.problems))
    (List.exists (fun m -> contains m "condition entries") both.problems);
  if !fails > 0 then (
    Printf.printf "%d failures\n" !fails;
    exit 1)
  else Printf.printf "barrel: %d instances on A and B: ok\n" (List.length insts)
