(* PDM bench: a model of two MEMS microphones (first-order sigma-delta of a
   sine each) on one DATA wire, clocked by the chip's CLK; the PCM out of
   the thread(s) is compared bit-exactly to the same filter run in OCaml
   over the bits the model sent. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uio = Proto.uio and ui = Proto.ui

(* sigma-delta: x in [-1,1] *)
let modulator freq amp =
  let integ = ref 0.0 and n = ref 0 in
  fun () ->
    let x = amp *. sin (2.0 *. Float.pi *. freq *. float !n /. 3.0e6) in
    incr n;
    let y = if !integ >= 0.0 then 1.0 else -1.0 in
    integ := !integ +. x -. y;
    y > 0.0

let popcount w = let c = ref 0 in for i = 0 to 15 do if (w lsr i) land 1 = 1 then incr c done; !c

(* reference: same arithmetic as pdm.ml (16-bit modular) *)
let reference bits =
  let m = 0xffff in
  let i1 = ref 0 and i2 = ref 0 and i3 = ref 0 and d1 = ref 0 and d2 = ref 0 and d3 = ref 0 and ph = ref 0 in
  let out = ref [] in
  let nw = Array.length bits / 16 in
  for j = 0 to nw - 1 do
    let w = ref 0 in
    for k = 0 to 15 do if bits.((16 * j) + k) then w := !w lor (1 lsl k) done;
    let a = popcount !w in
    i1 := (!i1 + a) land m; i2 := (!i2 + !i1) land m; i3 := (!i3 + !i2) land m;
    ph := (!ph + 1) land 3;
    if !ph = 0 then (
      let c1 = (!i3 - !d1) land m in d1 := !i3;
      let c2 = (c1 - !d2) land m in d2 := c1;
      let c3 = (c2 - !d3) land m in d3 := c2;
      out := (((c3 - 512) lsl 5) land m) :: !out)
  done;
  List.rev !out

let signed x = if x >= 0x8000 then x - 0x10000 else x

let run_board ?(hold = 1) name prog insts ~stereo =
  Printf.printf "pdm: %s (microphone hold %d cycles)\n" name hold;
  let bn = bench [ Proto.ir prog ] [ ("clk", [ (0, uio 0) ]); ("data", [ (0, ui 0) ]) ] in
  let c = chip bn 0 in
  let ml = modulator 1000.0 0.5 and mr = modulator 3000.0 0.25 in
  let nbits = 6000 in
  let lb = Array.init (nbits + 2) (fun _ -> ml ()) and rb = Array.init (nbits + 2) (fun _ -> mr ()) in
  let li = ref 0 and ri = ref 0 and prev = ref false in
  let rises = ref 0 in
  let ck = net bn "clk" in
  (* the microphones react [hold] cycles after the clock edge on the wire
     (1 = the next cycle): tDD/tHZ of a real one is 18..80 ns, 1..5 cycles *)
  let hist = Array.make 16 false and hp = ref 0 in
  drive bn "data" (fun _ ->
      let wire = match bn.last.(ck) with Some v -> v | None -> false in
      hist.(!hp land 15) <- wire;
      let now = hist.((!hp - (hold - 1)) land 15) in
      incr hp;
      if now && not !prev then (incr rises; if stereo then incr ri);
      if (not now) && !prev then incr li;
      prev := now;
      let v = if now then (if stereo then Some rb.(min !ri nbits) else None) else Some lb.(min !li nbits) in
      Option.map (fun value -> { I.value; enable = true }) v);
  List.iter (fun t -> I.start c t (if t = "pdm_left" then "listen_left" else if t = "pdm_right" then "listen_right" else "raw_words")) insts;
  (try run_until ~limit:400_000 bn (fun () -> !rises >= 16 * 16 * 5 + 4)
   with Failure m ->
     Printf.printf "  %s; rises %d, status %s\n" m !rises (String.concat "," (List.map (fun t -> show_status (I.status c t)) insts)));
  let e = edges bn "clk" in
  let rec widths = function (c1, _) :: ((c2, _) :: _ as r) -> (c2 - c1) :: widths r | _ -> [] in
  let w = widths e in
  let hist = List.sort_uniq compare w in
  Printf.printf "  clk half periods seen: %s (%d edges)\n" (show_ints (List.filteri (fun i _ -> i < 8) hist)) (List.length e);
  let pauses = List.length (List.filter (fun x -> x <> 10) w) in
  Printf.printf "  half periods != 10 cycles: %d\n" pauses;
  if List.mem "pdm_raw_proc" insts then (
    let ws = drain c "pdm_raw_proc" "pdm_words" in
    (* MSB first: word j bit 15 = rise 16j *)
    let want = List.init (List.length ws) (fun j -> let w = ref 0 in for k = 0 to 15 do if lb.((16 * j) + k) then w := !w lor (1 lsl (15 - k)) done; !w) in
    check_eq "raw words (first 8)" show_hexes (List.filteri (fun i _ -> i < 8) want) (List.filteri (fun i _ -> i < 8) ws);
    check "raw words all" (ws = want && List.length ws > 20));
  if List.mem "pdm_left" insts then (
    let got = drain c "pdm_left" "pcm_l" in
    let want = reference lb in
    let n = List.length got in
    let want = List.filteri (fun i _ -> i < n) want in
    Printf.printf "  left PCM (%d samples): %s\n" n (show_ints (List.map signed (List.filteri (fun i _ -> i < 12) got)));
    check "left PCM bit-exact" (n >= 4 && got = want));
  if List.mem "pdm_right" insts then (
    let got = drain c "pdm_right" "pcm_r" in
    let want = reference (Array.sub rb 1 (nbits + 1)) in
    let n = List.length got in
    let want = List.filteri (fun i _ -> i < n) want in
    Printf.printf "  right PCM (%d samples): %s\n" n (show_ints (List.map signed (List.filteri (fun i _ -> i < 12) got)));
    Printf.printf "  right ref           : %s\n" (show_ints (List.map signed (List.filteri (fun i _ -> i < 12) want)));
    check "right PCM bit-exact" (n >= 4 && got = want))

let () =
  run_board ~hold:2 "raw words to host" Pdm.pdm_raw [ "pdm_raw_proc" ] ~stereo:false;
  List.iter (fun hold -> run_board ~hold "mono, CIC in the thread" Pdm.pdm_mono [ "pdm_left" ] ~stereo:false) [ 2; 4 ];
  List.iter (fun hold -> run_board ~hold "stereo, two threads" Pdm.pdm_stereo [ "pdm_left"; "pdm_right" ] ~stereo:true) [ 2; 4 ];
  (* hold 1 (data changes the cycle after the clock edge on the wire): the
     read sees the next bit; expected to fail, shown as a limit *)
  let f = !failures in
  run_board ~hold:1 "stereo, hold 1 (expected to misread)" Pdm.pdm_stereo [ "pdm_left"; "pdm_right" ] ~stereo:true;
  Printf.printf "  hold 1: %s\n" (if !failures > f then "misreads, as expected (the read is 2 cycles after the edge on the wire)" else "reads right");
  failures := f;
  exit (if !failures = 0 then 0 else 1)
