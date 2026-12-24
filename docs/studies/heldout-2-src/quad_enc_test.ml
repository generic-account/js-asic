(* Quadrature bench: an encoder model (position p; (A,B) = 00,10,11,01 for
   p mod 4 = 0..3; Z high where p mod 400 = 0, a gated index) moves by a
   schedule; the decoders' last report must be the net count, and each
   index latch the count at the index position. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let ui = Proto.ui

let run_dec name prog inst ~fifo ~index ~edge_cycles ~moves =
  Printf.printf "quad: %s, %d cycles between edges (%.0f kHz edges)\n" name edge_cycles (60_000. /. float edge_cycles);
  let bn = bench [ Proto.ir prog ] [ ("a", [ (0, ui 0) ]); ("b", [ (0, ui 1) ]); ("z", [ (0, ui 2) ]) ] in
  let c = chip bn 0 in
  I.write c inst "report_cycles" (bits 16 6000);
  if index <> "" then I.write c inst "zero_at_index" (bits 1 0);
  let p0 = 3 in
  let p = ref p0 in
  let lvl f = Some { I.value = f (); enable = true } in
  let ab () = match ((!p mod 4) + 4) mod 4 with 0 -> (false, false) | 1 -> (true, false) | 2 -> (true, true) | _ -> (false, true) in
  drive bn "a" (fun _ -> lvl (fun () -> fst (ab ())));
  drive bn "b" (fun _ -> lvl (fun () -> snd (ab ())));
  drive bn "z" (fun _ -> lvl (fun () -> ((!p mod 400) + 400) mod 400 = 0));
  I.start c inst (match inst with "quad_decoder" -> "track" | "quad_fast" -> "track2" | "quad_fast_quiet" -> "track2_quiet" | _ -> "track_lean");
  run bn 200;
  let reports = ref [] and latches = ref [] and want_latch = ref [] in
  let drain_all () =
    reports := !reports @ drain c inst fifo;
    if index <> "" then latches := !latches @ drain c inst index
  in
  List.iter
    (fun d ->
      let s = if d > 0 then 1 else -1 in
      for _ = 1 to abs d do
        p := !p + s;
        if ((!p mod 400) + 400) mod 400 = 0 then want_latch := !want_latch @ [ (!p - p0) land 0xffff ];
        run bn edge_cycles;
        if bn.now mod 2000 < edge_cycles then drain_all ()
      done;
      run bn 500)
    moves;
  run bn 8000;
  drain_all ();
  let want = (!p - p0) land 0xffff in
  let last = match List.rev !reports with r :: _ -> r | [] -> -1 in
  Printf.printf "  net position %d; last report count %d, errors %d (%d reports)\n" (!p - p0) (last land 0xffff) ((last lsr 16) land 0xff) (List.length !reports);
  check_eq "count" show_int want (last land 0xffff);
  if index <> "" then check_eq "index latches" show_ints !want_latch !latches

let moves = [ 1000; -437; 250; -1200 ]

let () =
  List.iter
    (fun ec ->
      run_dec "v1 (one loop, pins vs vars)" Quad_enc.quad_board "quad_decoder" ~fifo:"position" ~index:"index_latch" ~edge_cycles:ec ~moves;
      run_dec "v2 fast (state machine)" Quad_enc.quad_fast_board "quad_fast" ~fifo:"position2" ~index:"index2" ~edge_cycles:ec ~moves;
      run_dec "v2 quiet (no motion reports)" Quad_enc.quad_quiet_board "quad_fast_quiet" ~fifo:"position2" ~index:"index2" ~edge_cycles:ec ~moves;
      run_dec "lean (no checks, no index)" Quad_enc.quad_lean_board "quad_lean" ~fifo:"lposition" ~index:"" ~edge_cycles:ec ~moves)
    [ 600; 60 ];
  exit (if !failures = 0 then 0 else 1)
