(* The fixed interfaces' own checks: the trace comparator (dsl/trace/
   trace.ml) on hand-made traces, and the image text form (hw/src/
   bhost.ml) read back to itself for every image in the directories given.
   test_trace.exe [IMAGE_DIR ...]; exits 1 on a failure. *)
module Trace = Jstrace.Trace
module T = Trace

let fails = ref 0

let check name ok =
  Printf.printf "  %s %s\n" (if ok then "ok  " else "FAIL") name;
  if not ok then incr fails

let pin t pin level = T.Pin { t; pin; level; oe = true }
let host t op value = T.Host { t; op; inst = "x"; name = "f"; value }

let tr ?(timed = true) evs =
  let x = T.create ~timed () in
  List.iter (T.add x) evs;
  x

(* a UART-like line on uo0 (pin 8): bit time 20 *)
let tol _ = { T.edge = 2; gap = 60; start = 64 }
let frame at = [ pin at 8 false; pin (at + 20) 8 true; pin (at + 60) 8 false; pin (at + 80) 8 true ]
let same a b = T.compare ~tol (tr a) (tr b) = None

let () =
  print_endline "trace comparator";
  let a = frame 10 @ frame 300 in
  check "identical" (same a a);
  check "shifted start within tolerance" (same a (frame 40 @ frame 330));
  check "gap between frames stretched" (same a (frame 10 @ frame 500));
  check "edge inside a frame off by 1 (tolerance 2)" (same a ([ pin 10 8 false; pin 31 8 true; pin 70 8 false; pin 90 8 true ] @ frame 300));
  (match T.compare ~tol (tr a) (tr ([ pin 10 8 false; pin 35 8 true; pin 70 8 false; pin 90 8 true ] @ frame 300)) with
  | Some d -> check ("edge off by 5 named: " ^ T.show_div d) (d.where = "uo0" && d.index = 1)
  | None -> check "edge off by 5 found" false);
  (match T.compare ~tol (tr a) (tr (frame 10)) with Some d -> check ("missing frame: " ^ T.show_div d) (d.index = 4) | None -> check "missing frame found" false);
  check "start too late" (not (same a (frame 200 @ frame 500)));
  (* the RTL's cycle 0 is its ready cycle: what it did before is stamped
     negative; its idle level then is the initial state, and a change
     before 0 counts at 0 *)
  check "idle level before the ready cycle is the initial state" (same ([ pin 0 8 true ] @ a) ([ pin (-80) 8 true ] @ a));
  check "a first change before the ready cycle counts at 0" (same ([ pin 0 8 true ] @ a) ([ pin (-80) 8 true ] @ frame (-5) @ frame 285));
  check "after the ready cycle, a late start still fails" (not (same ([ pin 0 8 true ] @ a) ([ pin (-80) 8 true ] @ frame 200 @ frame 500)));
  (* r4-e2e-start: a later start (closed loop: both sides start in the
     same cycle): the first change after it within [-edge, bound] of the
     reference's, then the frame's intervals as before *)
  let st t = T.Host { t; op = "start"; inst = "x"; name = "go"; value = "-" } in
  let late _ _ = Some { T.l_pins = [ 8 ]; bound = 30 } in
  let ref_ = a @ [ st 280 ] in
  let got at = frame 10 @ [ st 280 ] @ frame at in
  let sl at = T.compare ~tol ~late (tr ref_) (tr (got at)) = None in
  check "later start: latency within the bound" (sl 325);
  check "later start: latency past the bound fails" (not (sl 340));
  check "later start: earlier than the reference fails" (not (sl 290));
  (match T.compare_report ~tol ~late (tr ref_) (tr (got 325)) with
  | None, [ l ] -> check "later start: latency reported" (l.ref_lat = 20 && l.rtl_lat = 45 && l.s_at = 280)
  | _ -> check "later start: latency reported" false);
  check "cut: the RTL's changes past it beyond the reference's are not compared" (T.compare ~tol ~cut:200 (tr (frame 10)) (tr (frame 10 @ [ pin 205 8 false ])) = None);
  check "cut: the reference's past it are not compared" (T.compare ~tol ~cut:200 (tr a) (tr (frame 10)) = None);
  (* r5 W8: a clock the chip drives (uo1, pin 9) and its data (uo0):
     the clock's intervals by Core.Window.interval, the data at its rising
     edges *)
  let interval = Jscore.Core.Window.interval in
  let ck ts = List.mapi (fun k t -> pin t 9 (k mod 2 = 0)) ts in
  let rule m p = if p = 9 then T.Clock { tol = tol 9; stretch = m } else T.Data { clock = 9; sample = `Rise } in
  let cmp ?(m = None) a b = let st = ref [] in let d, _ = T.compare_report ~rule:(rule m) ~interval ~stretch:st (tr a) (tr b) in (d, !st) in
  let base = ck [ 10; 20; 30; 40; 50; 60 ] @ [ pin 5 8 true; pin 25 8 false ] in
  check "clock: identical, stretch 0" (cmp base base = (None, [ (9, 0) ]));
  let paused = ck [ 10; 20; 30; 70; 80; 90 ] @ [ pin 5 8 true; pin 27 8 false ] in
  check "clock: a pause stretches (unbounded), data at the sample edges" (cmp base paused = (None, [ (9, 30) ]));
  check "clock: a pause past the bound fails" (fst (cmp ~m:(Some 10) base paused) <> None);
  check "clock: a shrunk interval fails" (fst (cmp base (ck [ 10; 20; 25; 35; 45; 55 ] @ [ pin 5 8 true; pin 22 8 false ])) <> None);
  check "data: a wrong level at a sample edge fails" (fst (cmp base (ck [ 10; 20; 30; 40; 50; 60 ] @ [ pin 5 8 true; pin 45 8 false ])) <> None);
  check "host pops equal" (same [ host 5 "pop" "5a" ] [ host 900 "pop" "5a" ]);
  check "host pop differs" (not (same [ host 5 "pop" "5a" ] [ host 900 "pop" "5b" ]));
  check "a fault fails" (not (same a (a @ [ T.Fault { t = 3; what = "port 8 underrun" } ])));
  check "untimed: order only" (T.compare (tr ~timed:false a) (tr ~timed:false (frame 1 @ frame 2)) = None);
  let x = tr (a @ [ host 7 "push" "3"; T.Fault { t = 9; what = "late port" } ]) in
  check "text form round trip" (T.to_string (T.of_string (T.to_string x)) = T.to_string x);
  let isa = Jscompile.Barrel_trace.of_log ~inst:"t" "out0/8=90/1;push1=3;done" in
  check "ISA log as an untimed trace" (List.length (T.events isa) = 3 && not isa.timed && T.compare isa isa = None);
  (* images *)
  let dirs = List.tl (Array.to_list Sys.argv) in
  List.iter
    (fun d ->
      let imgs = Sys.readdir d |> Array.to_list |> List.filter (fun f -> Filename.check_suffix f ".img") |> List.sort compare in
      let bad =
        List.filter
          (fun f ->
            let s = In_channel.with_open_text (Filename.concat d f) In_channel.input_all in
            match Js_asic.Bhost.to_string (Js_asic.Bhost.of_string s) = s with ok -> not ok | exception _ -> true)
          imgs
      in
      check (Printf.sprintf "%d images in %s read back to themselves%s" (List.length imgs) d (if bad = [] then "" else ": not " ^ String.concat " " bad)) (bad = []))
    dirs;
  if !fails > 0 then (Printf.printf "%d failure(s)\n" !fails; exit 1) else print_endline "all ok"
