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

(* r3-c: how a receive ends. A stream until a condition into a byte
   channel (one byte a word: an odd count may come before the condition),
   its port stopped at the transaction's end; a send under an armed ~on
   (its end is the frame's: the code after it waits for the port's idle);
   a receive on our clock (its last RX item does not repeat: a late next
   item pauses the clock); a two-word stream of a byte channel through
   INC (one 16-bit word: the image packs the channel). *)
module Until_rx = struct
  open Protodsl.Proto

  let%pin rx = input and stop = input
  let l = line ~rx ~bit_order:Lsb_first (Timing.period (cycles 20))
  let%to_host got = bits 8
  let%var n = bits 4
  let%transaction read = [ receive l [ stream got ~until:(is stop high) ~count:n ] ]
  let%process reader = [ read ]
  let%program board = chip [ place reader [ rx => ui 0; stop => ui 1 ] ]
end

module Pair_rx = struct
  open Protodsl.Proto

  let%pin rx = input
  let l = line ~rx ~bit_order:Lsb_first (Timing.period (cycles 20))
  let%to_host got = bits 8
  let%transaction read = [ receive l [ stream got ~words:(of_int ~width:4 2) ] ]
  let%process reader = [ read ]
  let%program board = chip [ place reader [ rx => ui 0 ] ]
end

module On_send = struct
  open Protodsl.Proto

  let%pin tx = output and cut = input
  let l = line ~tx ~idle:high (Timing.period (cycles 40))
  let%var v = bits 8 and sent = bits 1

  type state = S

  let%transaction run = [ machine S ~on:[ (is cut high, S) ] (function S -> [ send l [ field v ]; sent := vdd; wait (is cut low); goto S ]) ]
  let%process sender = [ run ]
  let%program board = chip [ place sender [ tx => uo 0; cut => ui 0 ] ]
end

module Ours_rx = struct
  open Protodsl.Proto

  let%pin sck = output and miso = input
  let l = line ~rx:miso ~bit_order:Msb_first (Timing.clocked ~sample:Rise sck ~t_low:(cycles 8) ~t_high:(cycles 8))
  let%to_host got = bits 8

  type state = B

  let%transaction read = [ machine B (function B -> [ wait (has_room got); receive l [ stream got ]; goto B ]) ]
  let%process reader = [ read ]
  let%program board = chip [ place reader [ sck => uo 0; miso => uio 0 ] ]
end

(* our clock, 1-bit reads, then a bit the receiver drives (ps2's parity,
   stop and ACK) *)
module Ours_bits = struct
  open Protodsl.Proto

  let%pin sck = output and dat = open_drain
  let l = line ~tx:dat ~rx:dat ~bit_order:Lsb_first (Timing.clocked ~sample:Rise ~idle:high sck ~t_low:(cycles 40) ~t_high:(cycles 40))
  let%var a = bits 1 and b = bits 1

  let%transaction read = [ receive l [ field a; field b; by_receiver [ reserved gnd ] ] ]
  let%process reader = [ read ]
  let%program board = chip [ place reader [ sck => uo 0; dat => uio 0 ] ]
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

let receive_ends () =
  let module B = Js_asic.Bisa in
  let ops (i : Barrel.inst) = match i.lowered with Some r -> Barrel_code.ops_of r.unopt | None -> failwith (i.name ^ ": no code") in
  let u = one_inst "until_rx" Until_rx.board in
  let uo = ops u in
  check "until_rx: one byte a word (INC 8)" (List.exists (function B.Inc { n = 8; _ } -> true | _ -> false) uo);
  check "until_rx: no 16-bit INC" (not (List.exists (function B.Inc { n; _ } -> n > 8 | _ -> false) uo));
  let rec before_done = function B.Pabort _ :: B.Done :: _ -> true | _ :: r -> before_done r | [] -> false in
  check "until_rx: the receive left running stops before DONE" (before_done uo);
  let ir = Protodsl.Proto.ir Until_rx.board in
  let b = Barrel_image.of_program ~board:"until_rx" ir (Barrel.compile_program "until_rx" ir) in
  check "until_rx: its FIFO is plain" (List.for_all (fun (t : Js_asic.Bhost.thread) -> List.for_all (fun (f : Js_asic.Bhost.fifo) -> not f.f_packed) t.fifos) b.image.threads);
  check "until_rx: the count is host-visible (not promoted)"
    (List.for_all (fun (t : Js_asic.Bhost.thread) -> List.for_all (fun (r : Js_asic.Bhost.reg) -> List.for_all (fun o -> o >= 0) r.r_offs) t.regs) b.image.threads);
  let ir = Protodsl.Proto.ir Pair_rx.board in
  let pi = Barrel.compile_program "pair_rx" ir in
  check "pair_rx: the two bytes one 16-bit INC" (List.exists (function B.Inc { n = 16; _ } -> true | _ -> false) (ops (List.hd pi)));
  let b = Barrel_image.of_program ~board:"pair_rx" ir pi in
  check "pair_rx: its FIFO is packed" (List.exists (fun (t : Js_asic.Bhost.thread) -> List.exists (fun (f : Js_asic.Bhost.fifo) -> f.f_packed) t.fifos) b.image.threads);
  let so = ops (one_inst "on_send" On_send.board) in
  let rec waits = function
    | B.Out { f; _ } :: rest when f.last -> (
        match List.filter (function B.Alu _ | B.Ldi _ -> false | _ -> true) rest with B.Pcfg { sub; _ } :: _ -> sub = Js_asic.Tport.x_none | _ -> false)
    | _ :: r -> waits r
    | [] -> false
  in
  check "on_send: under an armed ~on the send waits for its port's idle" (waits so);
  let oo = ops (one_inst "ours_rx" Ours_rx.board) in
  check "ours_rx: an RX item" (List.exists (function B.Out { f; _ } -> f.keep && not f.tx | _ -> false) oo);
  check "ours_rx: on our clock no RX item repeats" (not (List.exists (function B.Out { f; _ } -> f.keep && f.rep && not f.tx | _ -> false) oo));
  let po = ops (one_inst "ours_bits" Ours_bits.board) in
  let rec own = function
    | B.In { n = N 1; _ } :: rest -> (match rest with B.Out { n = N 1; f; _ } :: _ -> f.keep && not f.rep | _ -> true) && own rest
    | B.Out { f; n = N 1; _ } :: _ when f.keep && f.rep -> false
    | _ :: rest -> own rest
    | [] -> true
  in
  check "ours_bits: each 1-bit read its own item, after the IN before it" (own po && List.length (List.filter (function B.In _ -> true | _ -> false) po) >= 2);
  check "bhost: the board's go restarts the conditions first"
    (match Js_asic.Bhost.board_go_ops [| 0; -1; -1; -1; -1; -1; -1; -1 |] with Js_asic.Bhost.Write (a, _) :: _ -> a = Js_asic.Bhost.cond_clr_addr | _ -> false)

let () =
  junctions ();
  receive_ends ();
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
  (* r3-c: a lost-arbitration handler (an ~on on a port's event) reads the
     lost word, already a repeating RX word, with no new item first *)
  let lost_ok l =
    let code = match (find "i2c_pair" "i2c_node#1").lowered with Some r -> r.unopt | None -> [] in
    let rec after = function
      | Barrel_code.Lab x :: rest when x = l -> (
          match List.find_opt (function Barrel_code.Op (Js_asic.Bisa.Out _ | In _) -> true | _ -> false) rest with
          | Some (Barrel_code.Op (In _)) -> true
          | _ -> false)
      | _ :: rest -> after rest
      | [] -> false
    in
    after code
  in
  let lost_targets =
    List.filter_map (function Js_asic.Bisa.On { src; target; _ } when src >= 64 && src < 84 -> Some target | _ -> None) (ops "i2c_pair" "i2c_node#1")
  in
  check "i2c_pair/i2c_node#1: lost-arbitration handlers" (lost_targets <> []);
  List.iter (fun l -> check (Printf.sprintf "i2c_pair/i2c_node#1: the handler at L%d reads the lost word first" l) (lost_ok l)) lost_targets;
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
