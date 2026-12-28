(* lang-ext (timing): each F1 construct against a partner or a bench
   driver (docs/studies/lang-ext.md, F1). Cycles: what an engine issues in
   n is on the wire in n + 1. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uo = Proto.uo and ui = Proto.ui and ( => ) = Proto.( => )

let show_bool = string_of_bool
let rises_of l = List.filter_map (fun (c, v) -> if v then Some c else None) l
let falls_of l = List.filter_map (fun (c, v) -> if v then None else Some c) l
let diffs = function [] -> [] | x :: rest -> List.rev (fst (List.fold_left (fun (acc, p) y -> ((y - p) :: acc, y)) ([], x) rest))

(* A chip on its own with jittered run costs, in place of the bench's. *)
let jittered b i seed extra p = b.chips.(i) <- I.create ~jitter:(seed, extra) p

let raises_violation f = match f () with _ -> None | exception I.Timing_violation m -> Some m

module P = struct
  open Proto

  (* hold ~from: p rises, then run steps and a hold; q rises exactly 40
     after the mark, however long the steps between take. (Outputs rest
     low.) *)
  module Hold_from = struct
    let%pin p = output and q = output
    let%var n = bits 8
    let%anchor a = anchor

    let%transaction go =
      [ hold ~mark:a (cycles 2);
        drive p high;
        n := n +: of_int ~width:8 1;
        n := n +: of_int ~width:8 1;
        hold (cycles 3);
        hold ~from:a (cycles 40);
        drive q high;
        hold (cycles 2) ]

    let%process hold_from = [ go ]

    (* r4: the same with 100 cycles: the run between (about 13 ops, 4
       cycles each at the most slots on ISA A, + the holds) fits on the
       barrel; 40 does not (Barrel_model: lx_need) *)
    let%transaction go100 =
      [ hold ~mark:a (cycles 2);
        drive p high;
        n := n +: of_int ~width:8 1;
        n := n +: of_int ~width:8 1;
        hold (cycles 3);
        hold ~from:a (cycles 100);
        drive q high;
        hold (cycles 2) ]

    let%process hold_from100 = [ go100 ]
  end

  (* wait ~from: the timeout counts from the mark. [w] never rises. *)
  module Wait_from = struct
    let%pin p = output and q = output and w = input
    let%anchor a = anchor

    let%transaction go =
      [ hold ~mark:a (cycles 2);
        drive p high;
        hold (cycles 10);
        wait ~from:a ~timeout:(cycles 50) ~else_:[ drive q high ] (is w high);
        hold (cycles 2) ]

    let%transaction plain =
      [ hold (cycles 2);
        drive p high;
        hold (cycles 10);
        wait ~timeout:(cycles 50) ~else_:[ drive q high ] (is w high);
        hold (cycles 2) ]

    let%process wait_from = [ go; plain ]

    (* r4: 100 cycles, as Hold_from.go100 *)
    let%transaction go100 =
      [ hold ~mark:a (cycles 2);
        drive p high;
        hold (cycles 10);
        wait ~from:a ~timeout:(cycles 100) ~else_:[ drive q high ] (is w high);
        hold (cycles 2) ]

    let%process wait_from100 = [ go100 ]
  end

  (* A request and its answer: the answer's start bit 400 to 450 cycles
     after the request's start bit (as seen), whatever the run between. *)
  module Answer = struct
    let%pin tx = output and rx = input
    let%var x = bits 8 and ok = bits 1
    let%result got = bits 8
    let%param req = bits 8
    let%anchor r = anchor

    (* rx and tx apart: on one line the send would continue the
       receive's grid (only a run between), so take no ~at. *)
    let uart = line ~tx ~rx ~bit_order:Lsb_first (Timing.period (cycles 20))
    let uart_in = line ~rx ~bit_order:Lsb_first (Timing.period (cycles 20))
    let ch v = chars ~stop:1 [ field v ]

    let%transaction answer =
      [ receive ~mark:r uart_in [ chars ~stop:1 ~ok [ field x ] ];
        x := x +: of_int ~width:8 1;
        x := x +: of_int ~width:8 1;
        send ~from:r ~at:(window (cycles 400) (cycles 450)) uart [ ch x ] ]

    let%transaction ask = [ send uart [ ch req ]; hold (cycles 1); receive uart [ chars ~stop:1 ~ok [ field got ] ] ]

    let%process answerer = [ answer ]
    let%process asker = [ ask ]
  end

  (* receive ~at, theirs (a chars start bit): taken only from 100 to 300
     after the mark; none by then runs ~else_ (q falls). *)
  module Window_rx = struct
    let%pin rx = input and q = output
    let%var ok = bits 1
    let%result got = bits 8
    let%anchor a = anchor

    let uart = line ~rx ~bit_order:Lsb_first (Timing.period (cycles 20))

    let%transaction listen =
      [ hold ~mark:a (cycles 4);
        receive ~from:a ~at:(window (cycles 100) (cycles 300)) ~else_:[ drive q high ] uart
          [ chars ~stop:1 ~ok [ field got ] ];
        hold (cycles 2) ]

    let%process window_rx = [ listen ]
  end

  (* ~on_edge: a raw 8-bit frame (no start bit) whose grid starts at the
     first fall; [plain]'s grid starts as its run ends. *)
  module Edge = struct
    let%pin tx = output and rx = input
    let%param b = bits 8
    let%result got = bits 8

    let raw = line ~tx ~rx (Timing.period (cycles 20))

    let%transaction tx_frame = [ send raw [ field b ] ]
    let%transaction edge = [ receive ~on_edge:(falls rx) raw [ field got ] ]
    let%transaction plain = [ receive raw [ field got ] ]

    let%process edge_tx = [ tx_frame ]
    let%process edge_rx = [ edge; plain ]
  end

  (* Slots: a character every 300 cycles. [fixed] counts the gap with a
     hold sized for engine costs; [anchored] starts each 300 after the
     last one's start. *)
  module Slots = struct
    let%pin tx = output and rx = input
    let%var x = bits 8 and y = bits 8 (* 0: a character's one fall is its start bit *)
    let%anchor s = anchor

    let uart = line ~tx ~rx ~bit_order:Lsb_first (Timing.period (cycles 20))
    let ch = chars ~stop:1 [ field y ]

    let%transaction fixed =
      [ forever [ send uart [ ch ]; x := x +: of_int ~width:8 1; x := x +: of_int ~width:8 1; hold (cycles 90) ] ]

    let%transaction anchored =
      [ hold ~mark:s (cycles 1);
        forever
          [ send ~from:s ~mark:s ~at:(exactly (cycles 300)) uart [ ch ]; x := x +: of_int ~width:8 1;
            x := x +: of_int ~width:8 1; hold (cycles 1) (* a fresh grid each *) ] ]

    let%process slots = [ fixed; anchored ]
  end

  (* min_gap: the other side promises 50 cycles between edges. *)
  module Gap = struct
    let%pin e = min_gap (cycles 50) input
    let%var n = bits 8

    let%transaction count = [ forever [ wait (falls e); n := n +: of_int ~width:8 1 ] ]
    let%process gap = [ count ]
  end

  (* min_gap with a pin to show it (r4): q toggles at each fall of e *)
  module Gap_q = struct
    let%pin e = min_gap (cycles 50) input and q = output

    let%transaction toggle = [ forever [ wait (falls e); drive q high; wait (falls e); drive q low ] ]
    let%process gap_q = [ toggle ]
  end
end

(* ---------------- hold ~from ---------------- *)

let hold_from () =
  print_endline "hold ~from: q rises 40 after the mark (hold ~mark:a's first cycle)";
  let bn = bench [ program "hf" [ Proto.place P.Hold_from.hold_from P.Hold_from.[ p => uo 0; q => uo 1 ] ] ] [ ("p", [ (0, uo 0) ]); ("q", [ (0, uo 1) ]) ] in
  let c = chip bn 0 in
  I.start c "hold_from" "go";
  run bn 100;
  (* S = 1: the hold ~mark:a is 1..2, the mark 1; the run after it acts in
     its last cycle (p issued at 7, on the wire at 8); the hold ~from ends
     at 40, the drive q issued at 41 (wire 42), the plain holds' sum
     notwithstanding. *)
  check_eq "p rises" show_ints [ 8 ] (rises_of (edges bn "p"));
  check_eq "q rises at mark + 40 + 1" show_ints [ 42 ] (rises_of (edges bn "q"));
  check_eq "done" show_status I.Done (I.status c "hold_from");
  (* Under jitter the steps between take longer; the rise does not move. *)
  let bn = bench [ program "hf" [ Proto.place P.Hold_from.hold_from P.Hold_from.[ p => uo 0; q => uo 1 ] ] ] [ ("p", [ (0, uo 0) ]); ("q", [ (0, uo 1) ]) ] in
  jittered bn 0 7 4 (program "hf" [ Proto.place P.Hold_from.hold_from P.Hold_from.[ p => uo 0; q => uo 1 ] ]);
  let c = chip bn 0 in
  I.start c "hold_from" "go";
  run bn 100;
  check_eq "jitter 7:4: q at mark + 40 + 1, + the drive's own 0..4" show_bool true
    (let r = List.hd (rises_of (edges bn "q")) in r >= 42 && r <= 46);
  (* Jitter past the mark + 40: a violation. *)
  let bn = bench [ program "hf" [ Proto.place P.Hold_from.hold_from P.Hold_from.[ p => uo 0; q => uo 1 ] ] ] [ ("p", [ (0, uo 0) ]); ("q", [ (0, uo 1) ]) ] in
  jittered bn 0 1 40 (program "hf" [ Proto.place P.Hold_from.hold_from P.Hold_from.[ p => uo 0; q => uo 1 ] ]);
  I.start (chip bn 0) "hold_from" "go";
  check "jitter 1:40: Timing_violation (the run passes mark + 40)" (raises_violation (fun () -> run bn 300) <> None)

let hold_from100 () =
  print_endline "hold ~from 100 (r4: within the barrel's costs): q rises 100 after the mark";
  let bn = bench [ program "hf100" [ Proto.place P.Hold_from.hold_from100 P.Hold_from.[ p => uo 0; q => uo 1 ] ] ] [ ("p", [ (0, uo 0) ]); ("q", [ (0, uo 1) ]) ] in
  I.start (chip bn 0) "hold_from100" "go100";
  run bn 200;
  check_eq "p rises" show_ints [ 8 ] (rises_of (edges bn "p"));
  check_eq "q rises at mark + 100 + 1" show_ints [ 102 ] (rises_of (edges bn "q"))

(* ---------------- wait ~from ---------------- *)

let wait_from () =
  print_endline "wait ~from ~timeout: the timeout counts from the mark, not the wait's start";
  let mk () = bench [ program "wf" [ Proto.place P.Wait_from.wait_from P.Wait_from.[ p => uo 0; q => uo 1; w => ui 0 ] ] ] [ ("p", [ (0, uo 0) ]); ("q", [ (0, uo 1) ]); ("w", [ (0, ui 0) ]) ] in
  let at tr =
    let bn = mk () in
    drive bn "w" (fun _ -> Some { I.enable = true; value = false });
    I.start (chip bn 0) "wait_from" tr;
    run bn 200;
    (List.hd (rises_of (edges bn "p")), List.hd (rises_of (edges bn "q")))
  in
  let p1, q1 = at "go" and p2, q2 = at "plain" in
  check_eq "anchored: q - p = 50 - 2 (the mark is 2 before p's hold ends)" show_int 48 (q1 - p1);
  (* plain: p at 4, the hold 10 and the wait's setup, the timeout 50 *)
  check_eq "plain: q - p" show_int 61 (q2 - p2)

let wait_from100 () =
  print_endline "wait ~from ~timeout 100 (r4: within the barrel's costs)";
  let bn = bench [ program "wf100" [ Proto.place P.Wait_from.wait_from100 P.Wait_from.[ p => uo 0; q => uo 1; w => ui 0 ] ] ] [ ("p", [ (0, uo 0) ]); ("q", [ (0, uo 1) ]); ("w", [ (0, ui 0) ]) ] in
  drive bn "w" (fun _ -> Some { I.enable = true; value = false });
  I.start (chip bn 0) "wait_from100" "go100";
  run bn 300;
  check_eq "q - p = 100 - 2" show_int 98 (List.hd (rises_of (edges bn "q")) - List.hd (rises_of (edges bn "p")))

(* ---------------- send ~from ~at (mark on a receive) ---------------- *)

let answer () =
  print_endline "send ~from:r ~at:(window 400 450): an answer 400 after the request's start bit";
  let a = program "asker" [ Proto.place P.Answer.asker P.Answer.[ tx => uo 0; rx => ui 0 ] ] in
  let b = program "answerer" [ Proto.place P.Answer.answerer P.Answer.[ tx => uo 0; rx => ui 0 ] ] in
  let nets = [ ("req", [ (0, uo 0); (1, ui 0) ]); ("ans", [ (1, uo 0); (0, ui 0) ]) ] in
  let go ?jit () =
    let bn = bench [ a; b ] nets in
    Option.iter (fun (s, x) -> jittered bn 1 s x b) jit;
    I.write (chip bn 0) "asker" "req" (bits 8 0x41);
    I.start (chip bn 1) "answerer" "answer";
    run bn 5;
    I.start (chip bn 0) "asker" "ask";
    run bn 1200;
    (bn, List.hd (falls_of (edges bn "req")), List.hd (falls_of (edges bn "ans")))
  in
  let bn, r, s = go () in
  (* The mark is the start bit's fall as seen (wire + 2: the input
     synchroniser); the answer's fall issued at mark + 400, on the wire 1
     later. *)
  check_eq "answer start bit - request start bit" show_int 403 (s - r);
  check_eq "answered 0x41 + 2" show_hex 0x43 (int (I.read (chip bn 0) "asker" "got"));
  let _, r, s = go ~jit:(3, 6) () in
  check_eq "jitter 3:6 on the answerer: the same" show_int 403 (s - r)

(* ---------------- receive ~at (theirs) ---------------- *)

let window_rx () =
  print_endline "receive ~from ~at:(window 100 300) ~else_ (a chars start bit)";
  let p = program "wr" [ Proto.place P.Window_rx.window_rx P.Window_rx.[ rx => ui 0; q => uo 1 ] ] in
  let byte_at t0 v c =
    (* a 20-cycle 8N1 character from t0, else idle high *)
    let k = (c - t0) / 20 in
    if c < t0 || k > 9 then true else if k = 0 then false else if k = 9 then true else (v lsr (k - 1)) land 1 = 1
  in
  let run_with ?(v = 0x5A) t0 =
    let bn = bench [ p ] [ ("rx", [ (0, ui 0) ]); ("q", [ (0, uo 1) ]) ] in
    drive bn "rx" (fun c -> Some { I.enable = true; value = (match t0 with Some t -> byte_at t v c | None -> true) });
    I.start (chip bn 0) "window_rx" "listen";
    run bn 600;
    bn
  in
  let bn = run_with (Some 150) in
  check_eq "a start in the window: received" show_hex 0x5A (int (I.read (chip bn 0) "window_rx" "got"));
  check_eq "  no ~else_" show_ints [] (rises_of (edges bn "q"));
  let bn = run_with None in
  (* The mark at 0; none seen by 300: the ~else_ drive issued at 300. *)
  (* The mark at S = 1; none seen by 301: the ~else_ from 302, its drive
     issued at 303. *)
  check_eq "none by the window's end: ~else_" show_ints [ 304 ] (rises_of (edges bn "q"));
  check_eq "  the transaction goes on" show_status I.Done (I.status (chip bn 0) "window_rx");
  (* 0xFF: the start bit is the character's one fall *)
  let bn = run_with ~v:0xFF (Some 20) in
  check_eq "a start before the window: not taken" show_ints [ 304 ] (rises_of (edges bn "q"))

(* ---------------- receive ~on_edge ---------------- *)

let on_edge () =
  print_endline "receive ~on_edge:(falls rx): the grid from the first fall";
  let a = program "etx" [ Proto.place P.Edge.edge_tx P.Edge.[ tx => uo 0 ] ] in
  let b = program "erx" [ Proto.place P.Edge.edge_rx P.Edge.[ rx => ui 0 ] ] in
  let go tr =
    let bn = bench [ a; b ] [ ("d", [ (0, uo 0); (1, ui 0) ]) ] in
    I.write (chip bn 0) "edge_tx" "b" (bits 8 0x5A);
    I.start (chip bn 1) "edge_rx" tr;
    run bn 37;
    I.start (chip bn 0) "edge_tx" "tx_frame";
    run bn 400;
    int (I.read (chip bn 1) "edge_rx" "got")
  in
  check_eq "on_edge: 0x5A (MSB first: the first bit's 0 is the fall)" show_hex 0x5A (go "edge");
  check "plain: not 0x5A (its grid starts 37 cycles early)" (go "plain" <> 0x5A)

(* ---------------- jitter: fixed vs anchored slots ---------------- *)

let slots () =
  print_endline "jitter: slots by a hold sized for engine costs fail, by send ~from:s ~mark:s ~at pass";
  let p = program "sl" [ Proto.place P.Slots.slots P.Slots.[ tx => uo 0 ] ] in
  let gaps ?jit tr =
    let bn = bench [ p ] [ ("tx", [ (0, uo 0) ]) ] in
    Option.iter (fun (s, x) -> jittered bn 0 s x p) jit;
    I.start (chip bn 0) "slots" tr;
    (* r4: 3400, not 3000: past the last frame (due just after 3000);
       e2e runs the RTL to its end, so a frame the reference had not
       reached would be in the RTL's trace only *)
    run bn 3400;
    diffs (falls_of (edges bn "tx"))
  in
  let all_eq n l = l <> [] && List.for_all (( = ) n) l in
  let f = gaps "fixed" and a = gaps "anchored" in
  check_eq "engine costs: anchored a start every 300" show_bool true (all_eq 300 a);
  let f0 = List.hd f in
  check_eq "engine costs: fixed a start every frame + run + 90" show_bool true (all_eq f0 f);
  print_endline ("  (fixed " ^ show_ints f ^ ")");
  let f = gaps ~jit:(5, 3) "fixed" and a = gaps ~jit:(5, 3) "anchored" in
  check "jitter 5:3: fixed drifts" (not (all_eq f0 f));
  check_eq "jitter 5:3: anchored a start every 300" show_bool true (all_eq 300 a);
  print_endline ("  (fixed " ^ show_ints f ^ ")")

(* ---------------- min_gap ---------------- *)

let min_gap () =
  print_endline "min_gap 50: falls 60 apart counted; 20 apart a Timing_violation";
  let p = program "g" [ Proto.place P.Gap.gap P.Gap.[ e => ui 0 ] ] in
  let go period =
    let bn = bench [ p ] [ ("e", [ (0, ui 0) ]) ] in
    drive bn "e" (fun c -> Some { I.enable = true; value = c < 10 || (c - 10) / (period / 2) mod 2 = 1 });
    I.start (chip bn 0) "gap" "count";
    match run bn 400 with () -> Ok (int (I.read (chip bn 0) "gap" "n")) | exception I.Timing_violation m -> Error m
  in
  (match go 120 with
   | Ok n -> check_eq "edges 60 apart: falls (10, 130, 250, 370) counted" show_int 4 n
   | Error m -> check ("no violation: " ^ m) false);
  match go 40 with Ok _ -> check "edges 20 apart: violation" false | Error m -> check ("edges 20 apart: " ^ m) true

let min_gap_q () =
  print_endline "min_gap 50, a pin per fall: q toggles at falls 60 apart";
  let p = program "gq" [ Proto.place P.Gap_q.gap_q P.Gap_q.[ e => ui 0; q => uo 0 ] ] in
  let bn = bench [ p ] [ ("e", [ (0, ui 0) ]); ("q", [ (0, uo 0) ]) ] in
  drive bn "e" (fun c -> Some { I.enable = true; value = c < 10 || (c - 10) / 60 mod 2 = 1 });
  I.start (chip bn 0) "gap_q" "toggle";
  run bn 400;
  (* falls at 10, 130, 250, 370: seen 2 later, the drive issued 1 after, on the wire 1 later *)
  check_eq "q rises" show_ints [ 16; 256 ] (rises_of (edges bn "q"));
  check_eq "q falls" show_ints [ 137; 377 ] (falls_of (edges bn "q"))

(* ---------------- lint ---------------- *)

let lint () =
  print_endline "lint: a fresh unanchored period receive";
  let l = Proto.lint (Proto.Declare.program "erx" (Proto.chip [ Proto.place P.Edge.edge_rx P.Edge.[ rx => ui 0 ] ])) in
  check_eq "edge_rx: plain listed, edge not" show_int 1 (List.length l);
  List.iter (fun m -> print_endline ("  (" ^ m ^ ")")) l

let tests : (string * (unit -> unit)) list =
  [ ("hold_from", hold_from); ("hold_from100", hold_from100); ("wait_from", wait_from); ("wait_from100", wait_from100); ("answer", answer); ("window_rx", window_rx);
    ("on_edge", on_edge); ("slots", slots); ("min_gap", min_gap); ("min_gap_q", min_gap_q); ("lint", lint) ]
