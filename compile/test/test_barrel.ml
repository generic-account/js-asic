(* The barrel target: every instance of every board compiles on ISA A
   (but those with a [stable] longer than the condition unit's 4
   chained held entries at tick 256, 4.2M cycles: [long_stable]), every word encodes and decodes to itself, and the size and fit
   report holds together (a few slot counts
   and fits the study relies on). Then the timing model between
   transfers (Barrel_time's junction) on three small programs. *)
open Jscompile

(* ---------------- Junctions: three small programs ---------------- *)

(* ws2812-like: one pulse send per pass of a machine state, nothing
   waits between. The pulse line is pinned (configured once, at the
   machine's start) and the send's last item is marked last (no held
   level taking the item ahead): the next pixel's first item only waits
   for the one ahead; late at 1 slot (the stream's pop and the bit's
   ops), in time from 2. *)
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
   send, the lowering from its ADDT; the work after it (the pop, the
   bit's ops) comes after the resume *)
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

(* An NRZI send of two 8-bit words with the line code's work between: a
   start delay (ADDT, AT) is not needed, the second word is queued one
   item ahead in time at 1 slot; and the uart-like receive loop of a
   machine, its RX item kept armed across passes (no re-arm before each
   IN) *)
module Nrzi_like = struct
  open Protodsl.Proto

  let%pin tx = output
  let l = line ~tx ~coding:Nrzi ~bit_order:Lsb_first (Timing.period (cycles 20))
  let%param b = bits 8
  let%transaction send_it = [ send l [ reserved (of_int ~width:8 0x80); field b ] ]
  let%process sender = [ send_it ]
  let%program board = chip [ place sender [ tx => uo 0 ] ]
end

(* r3-f: a lanes line off the chip's lane group (uio 0..3, the leader
   on uio 0): the old qspi placement, io0..io3 on uio 1..4 *)
module Lanes_off = struct
  open Protodsl.Proto

  let%pin sck = output
  let%pin io0 = inout and io1 = inout and io2 = inout and io3 = inout
  let quad = line ~rx:(lanes [ io3; io2; io1; io0 ]) (Timing.clocked ~sample:Rise sck ~t_low:(cycles 4) ~t_high:(cycles 4) ~t_hold:(cycles 1))
  let%to_host got = bits 8 ~depth:4
  let%var v = bits 8
  let%transaction read = [ receive quad [ field v ]; push got v ]
  let%process reader = [ read ]
  let%program off = chip [ place reader [ sck => uo 0; io0 => uio 1; io1 => uio 2; io2 => uio 3; io3 => uio 4 ] ]
  let%program on = chip [ place reader [ sck => uo 0; io0 => uio 0; io1 => uio 1; io2 => uio 2; io3 => uio 3 ] ]

end

(* r4-h3fix: a receive on our clock (its clock on its own port) after a
   send on another pin (SNES's latch then its clock): the receive's first
   item waits for the send's end; a drive of a third pin after a send too. *)
module After_send = struct
  open Protodsl.Proto

  let%pin latch = output and clk = output and data = input and led = output
  let pulse = line ~tx:latch ~idle:low (Timing.period ~sample:(cycles 719) (cycles 720))
  let rx = line ~rx:data ~bit_order:Lsb_first (Timing.clocked ~sample:Fall ~idle:high clk ~t_low:(cycles 360) ~t_high:(cycles 360))
  let%to_host got = bits 16
  let%var v = bits 16
  let%transaction poll = [ send pulse [ reserved vdd ]; receive rx [ field v ]; push got v; send pulse [ reserved vdd ]; drive led high ]
  let%process reader = [ poll ]
  let%program board = chip [ place reader [ latch => uo 0; clk => uo 1; data => ui 0; led => uo 2 ] ]
end
(* /r4-h3fix *)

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
  (* (round3 merge: cmd, a var, now lives in the page since r3-c's "no
     gainless promotion": its ST is cmd's; d0's word is read, never written) *)
  let lds = List.filter_map (function Js_asic.Bisa.Ld { off; _ } -> Some off | _ -> None) ac in
  check "answer: d0 is sent, not stored" (lds <> [] && not (List.exists (function Js_asic.Bisa.St { off; _ } -> List.mem off lds | _ -> false) ac))
(* /r3-b2 *)

let junctions () =
  let xfer0 (i : Barrel.inst) = match i.lowered with Some { xfers = x :: _; _ } -> x | _ -> failwith i.name in
  (* ws-like: a junction from its own send, missing at any slot count; alone it needs 1 *)
  let w = one_inst "ws_like" Ws_like.board in
  let x = xfer0 w in
  check "ws_like: the send follows itself" (List.exists (fun ((y : Barrel_lower.xfer), _) -> y == x) x.x_from);
  let r = Barrel_time.analyse x in
  check "ws_like: alone 1 slot" (r.slots_alone = Some 1);
  check (Printf.sprintf "ws_like: between pixels in time at 2 slots (%s)" (match r.slots with Some k -> string_of_int k | None -> ">8")) (r.slots = Some 2);
  check "ws_like: the instance meets timing at 2" (w.slots_a = Some 2 && w.alone_a = Some 1);
  (* the lowering: the port configured once (no PCFG in the loop: all
     before the first OUT), no held level (DRV) *)
  (match w.lowered with
  | Some lr ->
      let ops = Array.to_list (Barrel_code.layout_a lr.code).a_ops in
      let rec before_out = function [] -> [] | (Js_asic.Bisa.Out _ | Outc _) :: _ -> [] | o :: r -> o :: before_out r in
      let pcfg l = List.length (List.filter (function Js_asic.Bisa.Pcfg _ -> true | _ -> false) l) in
      check "ws_like: PCFGs only at the machine's start" (pcfg ops > 0 && pcfg ops = pcfg (before_out ops));
      check "ws_like: no DRV" (not (List.exists (function Js_asic.Bisa.Drv _ -> true | _ -> false) ops))
  | None -> check "ws_like: lowered" false);
  (* how late at 1 slot: from the last segment's OUT (once the last bit
     started) the stream's pop and the first bit's ops to its first OUT
     (8 cycles each on A), the pipe and the accept *)
  let lateness_of (x : Barrel_lower.xfer) k =
    List.filter_map
      (fun ((y : Barrel_lower.xfer), gap) ->
        let _, fin = Barrel_time.simulate y (Barrel_time.events y) k in
        Barrel_time.junction y fin gap x k)
      x.x_from
  in
  let lateness = lateness_of x in
  check "ws_like: a junction is timed" (lateness 1 <> []);
  List.iter (fun l -> check (Printf.sprintf "ws_like: late %d at 1 slot" l) (l > 0)) (lateness 1);
  List.iter (fun l -> check (Printf.sprintf "ws_like: in time at 8 slots (%d)" l) (l <= 0)) (lateness 8);
  (* with a hold between: in time at 1 slot *)
  let h = one_inst "ws_held" Ws_held.board in
  let xh = xfer0 h in
  check "ws_held: a junction through the hold" (xh.x_from <> [] && List.for_all (fun (_, g) -> List.exists (function Barrel_lower.Ghold 2000 -> true | _ -> false) g) xh.x_from);
  (match (lateness 1, lateness_of xh 1, lateness_of xh 8) with
  | [ l ], [ lh ], [ lh8 ] -> check (Printf.sprintf "ws_held: the work after the hold is timed (late %d at 1, %d at 8, without it %d)" lh lh8 l) (lh > 0 && lh8 <= 0)
  | _ -> check "ws_held: one junction each" false);
  (* the pinned counter: alone 1 slot, more for the work between words *)
  let c = one_inst "counter" Counter.board in
  let xc = xfer0 c in
  let rc = Barrel_time.analyse xc in
  check "counter: the send follows itself" (xc.x_from <> []);
  check (Printf.sprintf "counter: alone %s" (match rc.slots_alone with Some k -> string_of_int k | None -> ">8")) (rc.slots_alone = Some 1);
  check (Printf.sprintf "counter: more slots for the work between words (%s)" (match rc.slots with Some k -> string_of_int k | None -> ">8"))
    (match rc.slots with Some k -> k > 1 | None -> false);
  (* nrzi-like: no start delay, 1 slot *)
  let n = one_inst "nrzi_like" Nrzi_like.board in
  (match n.lowered with
  | Some lr ->
      let ops = Array.to_list (Barrel_code.layout_a lr.code).a_ops in
      check "nrzi_like: no start delay (AT)" (not (List.exists (function Js_asic.Bisa.At _ -> true | _ -> false) ops));
      check "nrzi_like: 1 slot" (n.slots_a = Some 1)
  | None -> check "nrzi_like: lowered" false)
(* rejected by the condition unit's size: [stable]s past 4 chained held
   entries at the slowest tick (4 x 4095 x 256 cycles, 70 ms at 60 MHz)
   that an ~on watches: dali's 0.5 s, dmx512's 1 s. A wait's alone is
   counted in software (r3-g: ir_nec's 108 ms over a var, lin's 4 s over a
   pin; [soft_stable] below) *)
(* r4-casc: with the package's cascade they compile (a cascade pair) *)
let long_stable = if Protodsl.Cond_net.cascade then [] else [ "dali/controller"; "dmx512/receiver" ]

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

(* r4-lowerfix: rev-lower 4 (a 24-bit ~elapsed saturates: its clamp was
   skipped at 24 bits, 2^24 cycles is too long for the e2e) and rev-lower
   6 (the first start's pre-run must not reorder a kept op's write after
   a moved one: POP r2; LDI r2, #7 ended with the POP's word) *)
module El24 = struct
  open Protodsl.Proto

  let%pin a = input
  let%var e = bits 24
  let%to_host log = bits 24
  let%transaction t = [ wait (rises a) ~elapsed:e; push log e ]
  let%process p = [ t ]
  let%program board = chip [ place p [ a => ui 0 ] ]
end

let lowerfix () =
  (match Barrel.compile_program "el24" (Protodsl.Proto.ir El24.board) with
  | [ { lowered = Some r; _ } ] ->
      let ops = List.filter_map (function Barrel_code.Op o -> Some o | Lab _ -> None) r.code in
      check "el24: elapsed clamps its high word to 0xFF" (List.exists (function Js_asic.Bisa.Ldi { imm = 0xFF; _ } -> true | _ -> false) ops)
  | _ -> check "el24: compiles" false);
  let module B = Js_asic.Bisa in
  let seg = [| B.Pop { rd = 2; ch = 0; pair = false; nowait = false }; B.Ldi { rd = 2; imm = 7 } |] in
  check "first start: LDI r2 after a kept POP r2 stays after it" (not (List.mem 1 (Barrel_image.split_setup seg)));
  let seg = [| B.Ldi { rd = 2; imm = 7 }; B.Pop { rd = 3; ch = 0; pair = false; nowait = false } |] in
  check "first start: an independent LDI moves" (List.mem 0 (Barrel_image.split_setup seg))

(* r4-h3fix *)
let after_send () =
  let i = one_inst "after_send" After_send.board in
  let ops = match i.lowered with Some r -> Barrel_code.ops_of r.code | None -> [] in
  let module B = Js_asic.Bisa in
  (* the latch's port is uo 0 (p8); its wait (PCFG to no register) comes before the clock's word, and before the drive *)
  let rec before_first pred = function o :: r -> if pred o then [] else o :: before_first pred r | [] -> [] in
  let waits l = List.length (List.filter (function B.Pcfg { p = 8; reg = 3; sub; _ } -> sub = Js_asic.Tport.x_none | _ -> false) l) in
  check (Printf.sprintf "after_send: compiles (%s)" (Option.value i.error ~default:"ok")) (i.error = None);
  check "after_send: the latch's end waited for before the clock's word" (waits (before_first (function B.Out { p = 9; _ } -> true | _ -> false) ops) = 1);
  check "after_send: and before the drive" (waits (before_first (function B.Drv { p = 10; _ } -> true | _ -> false) ops) = 2);
  (* the checker: not refused on its words estimate when the compiled count fits *)
  let ir = Protodsl.Proto.ir Ws_like.board in
  let inst = List.hd ir.instances in
  let est = (Protodsl.Proto.Barrel.of_ir inst.process).words and w = (one_inst "ws_like" Ws_like.board).a_words in
  check (Printf.sprintf "words: the estimate (%d) bounds the compiled count (%d)" est w) (est > w);
  let rep n = Protodsl.Proto.Barrel.report ~sram_words:n Ws_like.board in
  check "words: the chip fits at the compiled count" (contains (rep w) "fits the barrel chip");
  check "words: and not one below" (contains (rep (w - 1)) "compiled,");
  check "words: no process problem over the estimate" ((Protodsl.Proto.Barrel.of_ir ~sram_words:w inst.process).problems = [])
(* /r4-h3fix *)

(* r4-h3e1: (1) a CRC inside chars is fed once per character (it was fed
   by the field and again by the character: x^8 + 1 came out as its
   init); (2) a hold right after a send on a period line waits for the
   send's port to idle, then holds the rest (it was timed from the last
   OUT, up to two words before the wire is through). *)
module Chars_crc = struct
  open Protodsl.Proto

  let%pin tx = output and rx = input
  let l = line ~tx ~rx ~bit_order:Lsb_first (Timing.period (cycles 24))
  let%param a = bits 8 and b = bits 8
  let%var x = bits 8 and y = bits 8 and ok = bits 1 and cok = bits 1

  let%transaction t =
    [ send l [ chars ~stop:1 [ crc ~width:8 ~poly:0x07 [ field a; field b ] ] ];
      receive l [ chars ~stop:1 ~ok:cok [ crc ~ok ~width:8 ~poly:0x07 [ field x; field y ] ] ] ]

  let%process p = [ t ]
  let%program board = chip [ place p [ tx => uo 0; rx => ui 0 ] ]
end

module Hold_send = struct
  open Protodsl.Proto

  let%pin tx = output and de = output
  let l = line ~tx ~bit_order:Lsb_first (Timing.period ~sample:(cycles 10) (cycles 24))
  let%param a = bits 8

  let%transaction t = [ drive de high; send l [ chars ~stop:1 [ field a ] ]; hold (cycles 20); drive de low ]
  let%process p = [ t ]
  let%program board = chip [ place p [ tx => uo 0; de => uo 1 ] ]
end

let r4_h3e1 () =
  let module B = Js_asic.Bisa in
  let ops (i : Barrel.inst) = match i.lowered with Some r -> Barrel_code.ops_of r.unopt | None -> failwith (i.name ^ ": no code") in
  let co = ops (one_inst "chars_crc" Chars_crc.board) in
  let ncrc = List.length (List.filter (function B.Crc _ -> true | _ -> false) co) in
  check (Printf.sprintf "chars_crc: one CRC op per data byte (4, got %d)" ncrc) (ncrc = 4);
  let ho = ops (one_inst "hold_send" Hold_send.board) in
  let tx_port = List.find_map (function B.Out { p; f; _ } when f.tx -> Some p | _ -> None) ho in
  let rec after_send = function
    | B.Pcfg { p; sub; _ } :: B.Addt { b = I n; _ } :: _ when sub = Js_asic.Tport.x_none -> Some (Some p = tx_port, n)
    | _ :: r -> after_send r
    | [] -> None
  in
  check
    (* r4-fuzzfix (fuzz D1): timed from the send's release (the port's
       idle), less the lag from the idle to the timer *)
    (Printf.sprintf "hold_send: the hold waits for the send's port, then 20 - %d (%s)" Barrel_lower.hold_release_lag
       (match after_send ho with Some (w, n) -> Printf.sprintf "wait %b, %d" w n | None -> "none"))
    (after_send ho = Some (true, 20 - Barrel_lower.hold_release_lag))
(* /r4-h3e1 *)

let () =
  after_send () (* r4-h3fix *);
  junctions ();
  lowerfix ();

  r4_h3e1 () (* r4-h3e1 *);
  (* r3-f: a lane leader without its lanes is a build error *)
  (match Barrel.compile_program "lanes_off" (Protodsl.Proto.ir Lanes_off.off) with
  | [ i ] -> check (Printf.sprintf "lanes off the group: an error (%s)" (Option.value i.error ~default:"none")) (match i.error with Some m -> contains m "lane group" | None -> false)
  | _ -> check "lanes_off: one instance" false);
  (match Barrel.compile_program "lanes_on" (Protodsl.Proto.ir Lanes_off.on) with
  | [ i ] -> check (Printf.sprintf "lanes on the group: compiles (%s)" (Option.value i.error ~default:"ok")) (i.error = None)
  | _ -> check "lanes_on: one instance" false);
  receive_ends ();
  r3_b2 () (* r3-b2 *);
  let insts = List.concat_map (fun (name, p) -> Barrel.compile_program name (Protodsl.Proto.ir p)) All_boards.all in
  check (Printf.sprintf "49 instances (%d)" (List.length insts)) (List.length insts = 49);
  (* r4-tvfix bug N: a monitored / arbitration pulse bit's readback (RDP,
     then CMP; BNZ, which the peephole folds to BNEI) compares the pin
     with the bit sent (0 or 1), not with a register (it was src, the
     word left after the bit's SHR) *)
  (match List.find_opt (fun (i : Barrel.inst) -> i.board = "cec" && i.name = "cec_device") insts with
  | Some { lowered = Some r; _ } ->
      let module B = Js_asic.Bisa in
      let rec rb = function
        | B.Rdp { rd; _ } :: (B.Alu { ra; b = R _; _ } as o) :: rest when ra = rd -> `Reg o :: rb rest
        | B.Rdp { rd; _ } :: B.Bi { ra; imm; _ } :: rest when ra = rd -> `Bit imm :: rb rest
        | _ :: rest -> rb rest
        | [] -> []
      in
      let bs = rb (Barrel_code.ops_of r.code) in
      check
        (Printf.sprintf "cec: the pulse readbacks compare with the bit sent (%s)"
           (String.concat ", " (List.map (function `Reg o -> B.show o | `Bit i -> Printf.sprintf "#%d" i) bs)))
        (List.mem (`Bit 0) bs && List.mem (`Bit 1) bs && not (List.exists (function `Reg _ -> true | `Bit _ -> false) bs))
  | _ -> check "cec: cec_device lowered" false);
  (* r4-tvfix bug O: a receive's by_receiver bits (CAN's ACK) are TX
     items, which end the repeating RX item: the read after them (the ACK
     delimiter) queues its own RX item (it was an IN with none: blocked) *)
  List.iter
    (fun (b, n) ->
      match List.find_opt (fun (i : Barrel.inst) -> i.board = b && i.name = n) insts with
      | Some { lowered = Some r; _ } ->
          let module B = Js_asic.Bisa in
          let rec bare = function
            | B.Out { p; f = { tx = true; keep = false; seg = false; _ }; _ } :: B.In { p = p'; _ } :: rest when p = p' -> 1 + bare rest
            | _ :: rest -> bare rest
            | [] -> 0
          in
          let k = bare (Barrel_code.ops_of r.code) in
          check (Printf.sprintf "%s/%s: no IN right after a TX item with no RX item between (%d)" b n k) (k = 0)
      | _ -> check (Printf.sprintf "%s/%s lowered" b n) false)
    [ ("probe_and_can", "can_node"); ("can_fd", "can_fd_node") ];
  (* no send that may follow a transfer on its port starts on a delay
     (an AT on a busy port is late); the uart receiver's receive armed *)
  List.iter
    (fun (i : Barrel.inst) ->
      match i.lowered with
      | Some lr ->
          let rec has_at = function Barrel_lower.Ev { kind = Ev_at; _ } -> true | Ev _ -> false | Loop { body; _ } -> List.exists has_at body in
          List.iter
            (fun (x : Barrel_lower.xfer) ->
              if x.x_from <> [] && not x.x_recv then check (Printf.sprintf "%s/%s: no AT on a send after a transfer" i.board i.name) (not (List.exists has_at x.x_trace)))
            lr.xfers;
          if i.board = "uart" && i.name = "receiver" then
            check "uart/receiver: its receive armed (11 bits)" (List.exists (fun (x : Barrel_lower.xfer) -> x.x_armed = Some 11) lr.xfers)
      | None -> ())
    insts;
  List.iter
    (fun (i : Barrel.inst) ->
      let n = i.board ^ "/" ^ i.name in
      (match i.error with
      | Some m when List.mem n long_stable -> check (n ^ ": rejected for a long stable: " ^ m) (contains m "held entries chained")
      | Some m when contains m "held entries chained" -> check (n ^ ": " ^ m) false
      | Some m -> check (n ^ ": " ^ m) false
      | None -> check (n ^ ": compiles, expected a long-stable reject") (not (List.mem n long_stable)));
      (* r4-casc: past 8 entries (dali with the cascade, reported as a fit
         issue) a source number does not encode *)
      if not (i.board = "dali" && Protodsl.Cond_net.cascade) then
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
        check (n ^ ": words") (i.a_words > 0);
        check (n ^ ": bits") (Barrel.bits i.a_words = 32 * i.a_words)))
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
                  (* (round3 merge: lin_node lowers since r3-g) a send's ~on
                     bracket closed: its entry is off *)
                  | Off _ -> armed := false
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
  (* r3-f, TV bug C: no send streams by OUTC (it waits for its word; the
     DSL's underrun sends 0s, as POP? does). TV bug D: a word over 16
     bits takes its rest only past a test of the first POP?'s P (no POP?
     right after a POP? of the same channel, LDIs aside) *)
  List.iter
    (fun (i : Barrel.inst) ->
      let n = i.board ^ "/" ^ i.name in
      match i.lowered with
      | None -> ()
      | Some r ->
          let os = Barrel_code.ops_of r.unopt in
          check (n ^ ": no OUTC (bug C)") (not (List.exists (function Js_asic.Bisa.Outc _ -> true | _ -> false) os));
          let rec d = function
            | Js_asic.Bisa.Pop { ch; nowait = true; _ } :: rest -> (
                match List.filter (function Js_asic.Bisa.Ldi _ -> false | _ -> true) rest with
                | Js_asic.Bisa.Pop { ch = c2; _ } :: _ when c2 = ch -> false
                | _ -> d rest)
            | _ :: rest -> d rest
            | [] -> true
          in
          check (n ^ ": the rest of a wide word only past the first POP?'s P (bug D)") (d os))
    insts;
  check "i2s_slave/audio_tx: its 24-bit samples are tested (bug D)"
    (let os = ops "i2s_slave" "audio_tx" in
     let rec f = function Js_asic.Bisa.Pop { nowait = true; _ } :: Ldi _ :: B { cc = P; _ } :: Pop _ :: _ -> true | _ :: r -> f r | [] -> false in
     f os);
  (* r3-f: a send on a line its peer clocks (i2s's transmitter) has no
     start delay: an AT there lands on the port still busy with the send
     before (the reserved bit), tport's guard sets late *)
  List.iter
    (fun b ->
      check (b ^ "/audio_tx: no AT (their clock)")
        (not (List.exists (function Js_asic.Bisa.At _ -> true | _ -> false) (ops b "audio_tx"))))
    [ "i2s_slave"; "i2s_master" ];
  (* r3-f: the checker shares condition entries between threads as the
     image does: ethernet's eth_tx and eth_rx both watch carrier_lost's
     filtered copy (6 and 4 in 0-3 after sharing, not 6 + 2) *)
  (let r = Protodsl.Proto.Barrel.report (List.assoc "ethernet" All_boards.all) in
   check ("ethernet: the checker's condition entries fit: " ^ r) (not (contains r "condition entries")));
  (* r3-g: a wait's long stable in software. ir_tx's over a var: P (held,
     reading itself, a pulse every 4096) and Y (count-to of P), the code
     takes P's stamp and Y's count, then chunks of 16384 on T; a store into
     the var clears P's fired too. lin_node's over a pin: H (held 128 x
     256), its stamp and counter *)
  let conds b n = match (find b n).lowered with Some r -> r.layout.conds | None -> [] in
  let has b n f = List.exists f (ops b n) in
  check "ir_nec/ir_tx: compiles (108 ms stable)" ((find "ir_nec" "ir_tx").error = None);
  check "ir_nec/ir_tx: P reads itself, held 4094; Y counts to"
    (List.exists (fun (c : Barrel_layout.cond) -> c.held && c.thr = 4094 && c.ts = 0 && c.b = Cent 0) (conds "ir_nec" "ir_tx")
    && List.exists (fun (c : Barrel_layout.cond) -> c.count_to && c.a = Cent 0) (conds "ir_nec" "ir_tx"));
  check "ir_nec/ir_tx: P's stamp, Y's count, the chunks"
    (has "ir_nec" "ir_tx" (function Js_asic.Bisa.Cin { cnt = false; _ } -> true | _ -> false)
    && has "ir_nec" "ir_tx" (function Js_asic.Bisa.Cin { cnt = true; _ } -> true | _ -> false)
    && has "ir_nec" "ir_tx" (function Js_asic.Bisa.Addt { b = I 16384; base = 0 } -> true | _ -> false));
  check "ir_nec/ir_tx: the store clears P's fired (and its counter, Y's)"
    (has "ir_nec" "ir_tx" (function Js_asic.Bisa.Pcfg { p = 24; reg = 9; b = I 0x301; _ } -> true | _ -> false));
  check "lin/lin_node: lowered (its 4 s stable)" ((find "lin" "lin_node").lowered <> None);
  check "lin/lin_node: H, held 128 x 256"
    (List.exists (fun (c : Barrel_layout.cond) -> c.held && c.thr = 128 && c.ts = 2) (conds "lin" "lin_node")
    && has "lin" "lin_node" (function Js_asic.Bisa.Cin { cnt = true; _ } -> true | _ -> false));
  (* /r3-g *)
  if (find "dali" "controller").lowered <> None || not (List.mem "dali/controller" long_stable) then
    check "dali/controller: the forward frame reads its rx pin (a chip net)" (Barrel.nets (find "dali" "controller") = 1);
  let slots_are b n s = check (Printf.sprintf "%s/%s slots" b n) (Barrel.slots (find b n) = s) in
  (* each transfer alone (ISA A) *)
  let so = function Some k -> string_of_int k | None -> ">8" in
  let alone_is b n s = check (Printf.sprintf "%s/%s slots alone %s" b n (so (find b n).alone_a)) ((find b n).alone_a = s) in
  alone_is "uart" "transmitter" (Some 1);
  alone_is "uart" "receiver" (Some 1);
  alone_is "dshot" "esc_driver#1" (Some 1);
  (* the bit subroutine's call and the work between two calls (a byte's
     store, the next call): an overrun of the 1-bit reads at any count
     until r4-size (Barrel_opt: the CALL's result read in place of its MOV,
     liveness through the callee): 4 *)
  (* F2: with the port's line coding (package tokens +stuff +nrzi +lend
     +pair, port 1 of the mux packages) the port stuffs, decodes NRZI and
     hunts: 1 slot *)
  alone_is "usb_ls" "usb_device" (if (Js_asic.Bchip.pin_feat 0).stuff then Some 1 else Some 4);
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
  (
    (* r4-arm: spi_target's Write keeps its RX item armed across its
       passes (a state's own armed shape): no re-arm between its
       receives, so it fits at a slot count (was: late between
       transfers at any) *)
    check "spi_pair/spi_target#1 slots: fits"
      (Barrel.slots (find "spi_pair" "spi_target#1") <> None || not !Barrel_lower.use_self_arm);
    (* the uart's: the transmitter's line configured once, at its
       machine's start (its run-time bit time from a param); the
       receiver's RX item armed across passes *)
    slots_are "uart" "transmitter" (Some 1);
    slots_are "uart" "receiver" (Some 1);
    (* boards and combos *)
    let boards = Barrel.board_groups insts |> List.filter (fun (g : Barrel.group) -> List.length g.members > 1) in
    check "15 multi-process boards" (List.length boards = 15);
    let combos = Barrel.combo_groups insts in
    check "13 combos" (List.length combos = 13);
    let fits name = let _, _, _, _, p = Barrel.group_fit (List.find (fun (g : Barrel.group) -> g.g_name = name) (boards @ combos)) in p = [] in
    List.iter (fun g -> check (g ^ " fits") (fits g)) [ "ethernet"; "uart" ];
    List.iter (fun g -> check (g ^ " does not fit") (not (fits g))) [ "i2s_slave + can_fd + usb + ws2812 x2"; "8 x usb"; "qspi + 8 slow"; "eth + 8 others" ];
    (* program copies by the image's rule (Barrel.code_key): the uart
       transmitter has a host channel (its number is in the code), so 8
       instances are 8 copies; equal code with none of those is one *)
    let g8 = List.find (fun (g : Barrel.group) -> g.g_name = "8 uart tx") combos in
    let tx = find "uart" "transmitter" in
    check "8 uart tx: a copy each (a host channel)" (Barrel.code_key tx = None && Barrel.program_bits g8 = 8 * Barrel.bits (Barrel.words tx));
    (match List.find_opt (fun i -> Barrel.code_key i <> None) insts with
    | Some i -> check ("twice " ^ i.name ^ ": one copy (no channels, entries or flags)") (Barrel.program_bits { Barrel.g_name = "x"; members = [ i; i ] } = Barrel.bits (Barrel.words i))
    | None -> ()));
  (* shared clock pins (bchip pin drivers 1 + j, 3): jtag's TCK (uo0, chip
     port 8) clocked by the tap (TMS, port 9) and scan (TDI, port 10)
     ports, a pair; qspi's SCK by spi tx (io0) and quad (lanes: its
     leader io0, the same port 0) and spi rx (io1, port 1), a pair *)
  List.iter
    (fun (b, want_ck, want_drv) ->
      let p = List.assoc b All_boards.all in
      let ir = Protodsl.Proto.ir p in
      let members = List.filter (fun (i : Barrel.inst) -> i.board = b) insts in
      let bi = Barrel_image.of_program ~board:b ir members in
      check (Printf.sprintf "%s image fits (%s)" b (String.concat "; " bi.problems)) (bi.problems = []);
      check (Printf.sprintf "%s clock nets [%s]" b (String.concat "; " (List.map string_of_int bi.image.cknets))) (bi.image.cknets = want_ck);
      check (Printf.sprintf "%s pin drivers [%s]" b (String.concat "; " (List.map (fun (p, d) -> Printf.sprintf "%d,%d" p d) bi.image.pindrv))) (bi.image.pindrv = want_drv))
    [ ("jtag", [ 9; 10 ], [ (8, 1) ]); ("qspi", [ 0; 1 ], [ (8, 1) ]) ];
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
    [ ("jtag", "jtag_host", [ 9; 10 ]); ("qspi", "flash_reader", [ 0; 1 ]); ("uart", "transmitter", []); ("spi_pair", "spi_target#1", []) ];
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
        | Push { ch; _ } | Pop { ch; _ } | Chk { ch; _ } -> log := (Printf.sprintf "ch%d" ch, v) :: !log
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
      let cinsts = Barrel.compile_program name ir in
      let b = Barrel_image.of_program ~board:name ir cinsts in
      let prog = Array.map B.decode_a b.image.prog in
      (* r3-de: the held entries' counters (CLR cnt mask), and each thread's
         run-time tick selects at the head of its pre-runs *)
      let held = List.fold_left (fun m (j, (_, _, c, _)) -> if c land 3 = Js_asic.Cond.m_held then m lor (1 lsl (8 + j)) else m) 0 (List.mapi (fun j c -> (j, c)) b.image.conds) in
      let is_clr (o : B.op) = match o with Pcfg { p; reg; b = I m; _ } -> B.is_cond_port p && reg = B.ca_clr && m land 0xFF00 = held (* r4-t: with their fired bits *) | _ -> false in
      let ci_len tid = match (List.nth cinsts tid).Barrel.lowered with Some r -> List.length r.layout.cond_init | None -> 0 in
      (* /r3-de *)
      (* r4-casc: an image over the condition unit (dali's 10 entries with
         the cascade) is not loadable: nothing to check *)
      if not (List.exists (fun m -> contains m "condition entries") b.problems) then
      List.iter
        (fun (th : H.thread) ->
          List.iter
            (fun (tr, (f : H.first)) ->
              let pc = List.assoc tr th.entries in
              let n = Printf.sprintf "%s/%s %s: first" name th.inst tr in
              let seg, _ = Barrel_image.setup_segment prog pc in
              let e = pc + Array.length seg in
              (* r3-de: with held entries the ready copy always has their CLR *)
              (* (unless the code leaves no room for it: then the image says so) *)
              if held <> 0 && not (List.exists (fun m -> contains m "first starts") b.problems) && Array.length prog <= 1022 then (
                let near = Array.to_list (Array.sub prog f.ready_pc (min 80 (Array.length prog - f.ready_pc))) in
                check (n ^ ": the ready copy zeroes the held counters") (List.exists is_clr near));
              (match f.pre with
              | None -> check (n ^ ": no pre-run, ready at the entry or a ready copy") (f.ready_pc = pc || held <> 0)
              | Some pre ->
                  incr firsts;
                  let rec upto pc stop = if pc >= Array.length prog || stop prog.(pc) then [] else prog.(pc) :: upto (pc + 1) stop in
                  let all_pre = upto pre (function B.Done -> true | _ -> false) in
                  let ci = List.filteri (fun i _ -> i < ci_len th.tid) all_pre in
                  let pre_ops = List.filteri (fun i _ -> i >= ci_len th.tid) all_pre in
                  check (n ^ ": the tick selects' ctl writes") (ci_len th.tid = 0 || List.exists (function B.Pcfg { p; reg; _ } -> B.is_cond_port p && reg = B.ca_ctl | _ -> false) ci);
                  let kept = Array.length seg - List.length pre_ops in
                  let ready_ops =
                    if f.ready_pc >= pc && f.ready_pc <= e then Array.to_list (Array.sub prog f.ready_pc (e - f.ready_pc))
                    else (
                      (* the kept ops (a CLR among them aside), then a JMP to the segment's end or the copied path *)
                      let rec take pc k = if k = 0 || pc >= Array.length prog then [] else if is_clr prog.(pc) then take (pc + 1) k else prog.(pc) :: take (pc + 1) (k - 1) in
                      take f.ready_pc kept)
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
  (* r3-de: the CRC table MSB-aligned in 32 bits (the CRC op's form);
     modbus's run-time t3_5 (121,879 cycles: u = 256) has its tick select
     in the pre-run *)
  List.iter
    (fun (bd, want) ->
      let ir = Protodsl.Proto.ir (List.assoc bd All_boards.all) in
      let b = Barrel_image.of_program ~board:bd ir (Barrel.compile_program bd ir) in
      check (Printf.sprintf "%s polys %s" bd (String.concat "," (List.map (fun (w, p) -> Printf.sprintf "%d:%x" w p) b.image.polys))) (b.image.polys = want))
    [ ("modbus", [ (16, 0x80050000) ]); ("dshot", [ (4, 0x10000000) ]) ];
  let image_ops bd =
    let ir = Protodsl.Proto.ir (List.assoc bd All_boards.all) in
    let b = Barrel_image.of_program ~board:bd ir (Barrel.compile_program bd ir) in
    Array.to_list (Array.map B.decode_a b.image.prog)
  in
  (* r3-de: dshot_bidir's reply (Nrzi, resync): the fresh receive reads its
     level (RDP) and starts at once (a release segment before its
     first RX word, not the port's hard sync to a later edge) *)
  (* F2: with the port's nrzi (x9 rel / inv) the port decodes: no RDP *)
  if not (Js_asic.Bchip.pin_feat 0).nrzi then
  (let ops = image_ops "dshot_bidir" in
   let rec after_rdp = function
     | B.Rdp _ :: r -> r
     | _ :: r -> after_rdp r
     | [] -> []
   in
   let rest = after_rdp ops in
   let rec seg_then_rx = function
     | B.Out { f; _ } :: r when f.seg && not f.tx -> (match List.find_opt (function B.Out { f; _ } -> true && f.keep && f.rep | _ -> false) r with Some _ -> true | None -> false)
     | B.Out { f; _ } :: _ when f.keep && f.rep -> false
     | _ :: r -> seg_then_rx r
     | [] -> false
   in
   check "dshot_bidir: RDP, then a release segment before the first RX word" (rest <> [] && seg_then_rx rest));
  (* r3-de: such a segment is as long as an op's distance (8 cycles at 1
     slot, tick 1 on these ports) and right before its RX item: the item
     must be written by the segment's end, or the port underruns (can_fd's
     receiver did, with 5 LDIs between) *)
  List.iter
    (fun bd ->
      let ops = Array.of_list (image_ops bd) in
      let port_of = function
        | B.Out { p; _ } | B.In { p; _ } | B.Outc { p; _ } | B.Inc { p; _ } | B.Drv { p; _ } | B.At { p } | B.Pcfg { p; _ } | B.Pabort { p } -> Some p
        | _ -> None
      in
      (* r4-fuzzfix (D2): a 1-bit RX item a wider read follows is one word (no rep) *)
      let rx_item = function B.Out { f; _ } -> f.keep && (not f.tx) && not f.seg | _ -> false in
      let n = ref 0 and bad = ref [] in
      Array.iteri
        (fun i o ->
          match o with
          | B.Out { p; r; f; _ } when f.seg && (not f.tx) && not f.keep ->
              let rec next j = if j >= Array.length ops then None else if port_of ops.(j) = Some p then Some j else next (j + 1) in
              (match next (i + 1) with
              | Some j when rx_item ops.(j) ->
                  incr n;
                  let k = match ops.(i - 1) with B.Ldi { rd; imm } when rd = r -> imm | _ -> 0 in
                  if j <> i + 1 || k < 8 then bad := i :: !bad
              | _ -> ())
          | _ -> ())
        ops;
      check (Printf.sprintf "%s: %d release segments before an RX item, >= 8 and adjacent (bad at %s)" bd !n (String.concat "," (List.map string_of_int !bad))) (!n > 0 && !bad = []))
    [ "dshot_bidir"; "can_fd" ];
  (* r3-de: i2c's open-drain SCL: its high phase t_high + 3 (72 + 3) *)
  (* r4-tvfix (TV bug K): dali's monitor, [stream heard ~until ~count:size]
     with a 2-bit size: the count saturates at 3 and the words past it are
     read, not pushed (proto.mli stream): a BEQI on the count's top (3)
     right before the INC, and an 8-bit IN for the dropped words.
     r4-fuzz2 (dali_long): after the monitor's software hunt the stream
     reads bit by bit (no INC behind the hunt's repeating 1-bit word), so
     the guarded op is the PUSH of the word read *)
  (let mon = List.find (fun (i : Barrel.inst) -> i.name = "monitor") (Barrel.compile_program "dali" (Protodsl.Proto.ir (List.assoc "dali" All_boards.all))) in
   let ops = match mon.lowered with Some r -> Array.of_list (Barrel_code.ops_of r.code) | None -> [||] in
   let guarded = ref 0 and bare = ref 0 in
   Array.iteri
     (fun i o ->
       match o with
       | B.Inc _ -> (match if i > 0 then Some ops.(i - 1) else None with Some (B.Bi { kind = Beq; imm = 3; _ }) when Array.exists (function B.In { n = N 8; _ } -> true | _ -> false) ops -> incr guarded | _ -> incr bare)
       | B.Push _ -> (match if i > 0 then Some ops.(i - 1) else None with Some (B.Bi { kind = Beq; imm = 3; _ }) -> incr guarded | _ -> ())
       | _ -> ())
     ops;
   check (Printf.sprintf "dali monitor: the stream's INC behind the saturated count's test (%d guarded, %d not)" !guarded !bare) (!guarded = 1 && !bare = 0));
  check "i2c_pair: SCL high 75" (List.exists (function B.Pcfg { reg = 2; b = I 75; _ } -> true | _ -> false) (image_ops "i2c_pair"));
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
  (* r4 item 9: the capabilities the chip lacks (Barrel_caps; off: the
     image above). Byte rings: ethernet's data fits (tx_bytes 757 words);
     the copy path: uart_proxy's copy an entry, no gap; rewind: eth_tx's
     tx_bytes stream, cut by its collision ~on *)
  let module Caps = Barrel_caps in
  let ethb = Barrel_image.build ~caps:{ Caps.none with bytes = true } ~board:"ethernet" (image "ethernet" []) ~copies:[] in
  check (Printf.sprintf "ethernet with byte rings: data %d words, problems [%s], asks [%s]" ethb.data_words (String.concat "; " ethb.problems) (String.concat "; " ethb.asks))
    (ethb.problems = [] && ethb.data_words <= 1024 && List.exists (fun a -> contains a "tx_bytes, 1514 bytes in 757 words") ethb.asks);
  check "ethernet: no asks with the chip's capabilities" (eth.asks = []);
  let pir = Protodsl.Proto.ir (List.assoc "uart_proxy" All_boards.all) in
  let tbl, errs = Caps.copy_table pir in
  check (Printf.sprintf "uart_proxy copy table: %s" (String.concat ", " (List.map Caps.show_copy tbl))) (List.map Caps.show_copy tbl = [ "uo0 <- ui0" ] && errs = []);
  let pb caps = Barrel_image.build ~caps ~board:"uart_proxy" (image "uart_proxy" []) ~copies:pir.copies in
  check "uart_proxy: a copy gap without the copy path, none with it" (List.exists (fun g -> contains g "copies") (pb Caps.none).image.gaps && not (List.exists (fun g -> contains g "copies") (pb { Caps.none with copy = true }).image.gaps));
  let sites = Caps.rewind_sites (Protodsl.Proto.ir (List.assoc "ethernet" All_boards.all)) in
  check (Printf.sprintf "ethernet rewind sites: %s" (String.concat ", " (List.map (fun (i, c, w) -> i ^ "." ^ c ^ " (" ^ w ^ ")") sites))) (List.exists (fun (i, c, _) -> i = "eth_tx" && c = "tx_bytes") sites);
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
  (* Bhost 9: an image records the chip ID it is for (its text form too);
     the host refuses another chip's *)
  let ui = ub.image in
  check "image: chip ID" (ui.chip_id = Js_asic.Bhost.chip_id && (Js_asic.Bhost.of_string (Js_asic.Bhost.to_string ui)).chip_id = ui.chip_id);
  check "check_id: the image's ID loads" (match Js_asic.Bhost.check_id ui Js_asic.Bhost.chip_id with () -> true | exception Failure _ -> false);
  List.iteri
    (fun k _ ->
      let other = List.mapi (fun j b -> if j = k then b + 1 else b) Js_asic.Bhost.chip_id in
      check (Printf.sprintf "check_id: ID byte %d differs, refused" k) (match Js_asic.Bhost.check_id ui other with () -> false | exception Failure _ -> true))
    Js_asic.Bhost.chip_id;
  (* no spare slots for a thread with port items and a delay from an op's
     issue (dshot's frame gap, ADDT now+: sized for its own count). r4
     (owner decision): the counts that also fit the work between transfers
     (4 x 4) add up past the table, so each thread falls back to its
     transfers' own count (4 x 1), late between transfers *)
  let db = Barrel_image.build ~board:"dshot" (image "dshot" []) ~copies:[] in
  let dinsts = List.filter (fun (i : Barrel.inst) -> i.board = "dshot") insts in
  let full = List.filter_map (fun (i : Barrel.inst) -> match i.slots_a with Some s -> Some s | None -> i.alone_a) dinsts in
  check
    (Printf.sprintf "dshot: falls back to its transfers' own slot counts (%s)" (String.concat "," (List.map string_of_int full)))
    (List.fold_left ( + ) 0 full > Barrel_image.max_slots
    && List.exists (fun g -> contains g "late between transfers") db.image.gaps);
  let dins = dinsts in
  let dgot = List.map (fun (t : Js_asic.Bhost.thread) -> t.t_slots) db.image.threads in
  (* r4-size: each at its count with the work between (slots_a) or, where
     the table cannot give that, its transfers' own (alone_a); never more *)
  check
    (Printf.sprintf "dshot: no spare slots (got %s)" (String.concat "," (List.map string_of_int dgot)))
    (db.problems = [] && List.length dgot = List.length dins
    && List.for_all
         (fun (t : Js_asic.Bhost.thread) ->
           List.exists (fun (i : Barrel.inst) -> i.name = t.inst && (Some t.t_slots = i.slots_a || Some t.t_slots = i.alone_a)) dins)
         db.image.threads);
  (* more than 8 entries chip-wide: the image says so (ethernet's 8 and an i2c node's) *)
  let both = Barrel_image.build ~board:"x" (image "ethernet" [] @ image "i2c_pair" [ "i2c_node#1" ]) ~copies:[] in
  check
    (Printf.sprintf "ethernet + i2c: too many entries (%s)" (String.concat "; " both.problems))
    (List.exists (fun m -> contains m "condition entries") both.problems);
  if !fails > 0 then (
    Printf.printf "%d failures\n" !fails;
    exit 1)
  else Printf.printf "barrel: %d instances: ok\n" (List.length insts)
