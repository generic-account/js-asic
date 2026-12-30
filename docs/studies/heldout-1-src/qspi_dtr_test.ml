(* QSPI DTR bench: the 3-engine controller against a behavioural flash
   (EDh: SDR command, DTR address + mode, 7 dummy clocks, DTR data). *)
open Protodsl
open Dut
open Harness
module I = Interp

let uio = Proto.uio
let mem a = ((a * 37) + 11) land 0xFF

type st = { mutable seen_cmd : int; mutable seen_am : int; mutable edges : int; mutable cmd : int; mutable am : int; mutable out : int option; mutable nib : int; mutable pre_sck : bool }

(* [one]: the one-process board (qspi_dtr_core.ml): its own FIFO data
   holds the bytes, no readers *)
let run_with ?(one = false) prog () =
  print_endline "qspi dtr: controller + 2 readers vs behavioural flash";
  let bn =
    bench [ Proto.ir prog ]
      (List.map2 (fun n u -> (n, [ (0, uio u) ])) [ "sck"; "cs"; "io0"; "io1"; "io2"; "io3" ] (if one then [ 4; 5; 0; 1; 2; 3 ] else [ 5; 0; 1; 2; 3; 4 ]))
  in
  let c = chip bn 0 in
  let s = { seen_cmd = 0; seen_am = 0; edges = 0; cmd = 0; am = 0; out = None; nib = 0; pre_sck = false } in
  let lv n = Option.value bn.last.(net bn n) ~default:true in
  let ionib () = List.fold_left (fun a k -> (a lsl 1) lor if lv ("io" ^ string_of_int k) then 1 else 0) 0 [ 3; 2; 1; 0 ] in
  let dummy = 7 in
  (* the model steps in io0's driver (io0's net is resolved after sck and cs) *)
  (* the flash reacts a cycle after the edge (its clock-to-output, ~6 ns,
     rounded up to a cycle: a cycle of hold at the reader's edge) *)
  let qd = match Sys.getenv_opt "QD" with Some s -> int_of_string s | None -> 1 in
  let hist = Array.make 8 (false, true) and hp = ref 0 in
  let step () =
    hist.(!hp land 7) <- (lv "sck", lv "cs");
    let sck, cs = hist.((!hp - qd) land 7) in
    incr hp;
    if cs then (s.edges <- 0; s.cmd <- 0; s.am <- 0; s.out <- None; s.nib <- 0)
    else if sck <> s.pre_sck then (
      s.edges <- s.edges + 1;
      let e = s.edges in
      (* edges 1..16: command (rises read IO0); 17..24 address/mode nibbles *)
      if e <= 16 then (if sck then s.cmd <- (s.cmd lsl 1) lor if lv "io0" then 1 else 0)
      else if e <= 24 then (s.am <- (s.am lsl 4) lor ionib (); s.seen_cmd <- s.cmd; s.seen_am <- s.am)
      else if e >= 24 + (2 * dummy) && s.cmd = 0xED then (
        (* after the last dummy fall: a nibble each edge, high first *)
        let a = (s.am lsr 8) + (s.nib / 2) in
        s.out <- Some (if s.nib mod 2 = 0 then mem a lsr 4 else mem a land 15);
        s.nib <- s.nib + 1));
    s.pre_sck <- sck
  in
  let drv k = fun _ -> (if k = 0 then step ()); match s.out with Some v -> Some { I.value = (v lsr k) land 1 = 1; enable = true } | None -> None in
  List.iter (fun k -> drive bn ("io" ^ string_of_int k) (drv k)) [ 0; 1; 2; 3 ];
  let n = 16 in
  I.write c "dtr_controller" "address" (bits 24 0x012340);
  I.write c "dtr_controller" "mode" (bits 8 0xFF);
  I.write c "dtr_controller" "dummy" (bits 8 dummy);
  I.write c "dtr_controller" "length" (bits 16 n);
  if not one then (
    I.write c "rise_reader" "words" (bits 16 (n / 2));
    I.write c "fall_reader" "words" (bits 16 (n / 2));
    I.start c "rise_reader" "read_rises";
    I.start c "fall_reader" "read_falls");
  run bn 5;
  I.start c "dtr_controller" "fast_read_quad_dtr";
  run bn 4000;
  check_eq "command" show_hex 0xED s.seen_cmd;
  check_eq "address+mode" show_hex 0x012340FF s.seen_am;
  if Sys.getenv_opt "DBG" <> None then (List.iter (fun n -> print_endline (n ^ " " ^ show_edges (edges bn n))) [ "sck"; "io0"; "io1"; "io2"; "io3" ]);
  let bytes =
    if one then drain c "dtr_controller" "data"
    else
      let hi = drain c "rise_reader" "hi_nibbles" and lo = drain c "fall_reader" "lo_nibbles" in
      if Sys.getenv_opt "DBG" <> None then (print_endline (show_hexes hi); print_endline (show_hexes lo));
      (* host: interleave the two readers' nibbles *)
      List.concat (List.map2 (fun h l -> [ ((h lsr 4) lsl 4) lor (l lsr 4); ((h land 15) lsl 4) lor (l land 15) ]) hi lo)
  in
  check_eq "data" show_hexes (List.init n (fun i -> mem (0x012340 + i))) bytes;
  check_eq "status" (fun s -> s) "done" (show_status (I.status c "dtr_controller" ));
  ()

let run = run_with Qspi_dtr.qspi_dtr_board
