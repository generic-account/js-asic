(* Held-out set 2: the PDM microphone receiver (docs/studies/heldout-2-src/
   pdm.ml, its spec notes) in the core, its three processes with the old
   host names: pdm_raw_proc (FIFO pdm_words, transaction raw_words),
   pdm_left (pcm_l, listen_left), pdm_right (pcm_r, listen_right); pins
   clk, pdm_data, clk_in; vars as the old.

   Left (and raw): one port on CLK (Clock_out, 10 + 10 cycles: 3.000 MHz,
   read at the rise from pdm_data: read_from), 16-bit words queued one
   ahead of their Get (no pause). Right: a port on pdm_data clocked by
   clk_in (Clock_in, sampled at the fall). The decimation (popcount, a
   3rd-order CIC of 4 at the word rate, 16-bit modular) is statements. *)
open Jscore
open Core
open Lib

let half = match Sys.getenv_opt "PDM_HALF" with Some s -> int_of_string s | None -> 10

(* the CIC over the word w into pcm (the old Cic) *)
let cic pcm (w, a, i1, i2, i3, d1, d2, d3, c, ph) =
  [ Set (a, Op (Sub, R w, Op (And, Op (Shr, R w, K 1), K 0x5555)));
    Set (a, Op (Add, Op (And, R a, K 0x3333), Op (And, Op (Shr, R a, K 2), K 0x3333)));
    Set (a, Op (And, Op (Add, R a, Op (Shr, R a, K 4)), K 0x0f0f));
    Set (a, Op (And, Op (Add, R a, Op (Shr, R a, K 8)), K 0x001f));
    Set (i1, Op (Add, R i1, R a)); Set (i2, Op (Add, R i2, R i1)); Set (i3, Op (Add, R i3, R i2)); Set (ph, Op (Add, R ph, K 1));
    If (Op (Eq, R ph, K 0),
        [ Set (c, Op (Sub, R i3, R d1)); Set (d1, R i3); Set (a, Op (Sub, R c, R d2)); Set (d2, R c); Set (c, Op (Sub, R a, R d3)); Set (d3, R a);
          Push (pcm, Op (Shl, Op (Sub, R c, K 512), K 5)) ], []) ]

let regs names = match List.map (fun n -> var n 16) names with [ w; a; i1; i2; i3; d1; d2; d3; c ] -> (w, a, i1, i2, i3, d1, d2, d3, c) | _ -> assert false

(* a word stream on port p: one queued ahead, each Get then [body] *)
let stream p w body = [ { name = "go"; body = [ Put (p, rx_word 16, None) ] }; { name = "Run"; body = [ Put (p, rx_word 16, None); Get (p, w, 16) ] @ body @ [ Goto "Run" ] } ]

let mic_l clk pdm_data = Lib_clocked.line ~data_idle:Low ~rx:pdm_data ~stretch:None ~sample:Rise ~idle:false ~t_low:(K half) ~t_high:(K half) clk

let pdm_raw_proc () =
  let clk = pin "clk" and pdm_data = pin "pdm_data" in
  proc "pdm_raw_proc" [ (clk, `Out); (pdm_data, `In) ] (fun () ->
      let w = var "w" 16 and pdm_words = chan ~to_host:true ~depth:64 "pdm_words" in
      match stream clk w [ Push (pdm_words, R w) ] with
      | go :: rest -> [ { tr_name = "raw_words"; blocks = { go with body = Config (clk, mic_l clk pdm_data) :: go.body } :: rest } ]
      | [] -> assert false)

let pdm_left () =
  let clk = pin "clk" and pdm_data = pin "pdm_data" in
  proc "pdm_left" [ (clk, `Out); (pdm_data, `In) ] (fun () ->
      let pcm_l = chan ~to_host:true ~depth:32 "pcm_l" in
      let w, a, i1, i2, i3, d1, d2, d3, c = regs [ "wl"; "al"; "l1"; "l2"; "l3"; "e1"; "e2"; "e3"; "cl" ] and ph = var "phl" 2 in
      match stream clk w (cic pcm_l (w, a, i1, i2, i3, d1, d2, d3, c, ph)) with
      | go :: rest -> [ { tr_name = "listen_left"; blocks = { go with body = Config (clk, mic_l clk pdm_data) :: go.body } :: rest } ]
      | [] -> assert false)

let pdm_right () =
  let clk_in = pin "clk_in" and pdm_data = pin "pdm_data" in
  proc "pdm_right" [ (clk_in, `In); (pdm_data, `In) ] (fun () ->
      let pcm_r = chan ~to_host:true ~depth:32 "pcm_r" in
      let w, a, i1, i2, i3, d1, d2, d3, c = regs [ "wr"; "ar"; "r1"; "r2"; "r3"; "f1"; "f2"; "f3"; "cr" ] and ph = var "phr" 2 in
      let mic_r = coder ~msb:true (Clock_in { clock = clk_in; sample = Fall; hold = 0 }) in
      match stream pdm_data w (cic pcm_r (w, a, i1, i2, i3, d1, d2, d3, c, ph)) with
      | go :: rest -> [ { tr_name = "listen_right"; blocks = { go with body = Config (pdm_data, mic_r) :: go.body } :: rest } ]
      | [] -> assert false)

let all = [ ("pdm_raw_proc", pdm_raw_proc, []); ("pdm_left", pdm_left, []); ("pdm_right", pdm_right, [ ("clk_in", 2 * half) ]) ]
