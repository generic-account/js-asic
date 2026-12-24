(* SpaceWire bench: one link end with D/S looped back to itself (a loopback
   plug): the state machine must reach Run on its own NULLs and FCT, then
   data, EOP and a time-code go through. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uo = Proto.uo and ui = Proto.ui and uio = Proto.uio

let () =
  let bit = match Sys.getenv_opt "BIT" with Some s -> int_of_string s | None -> 6 in
  Printf.printf "spacewire: loopback at %d cycles a bit (%.1f Mbit/s)\n" bit (60. /. float bit);
  let bn =
    bench [ Proto.ir Spacewire.spacewire_board ]
      [ ("d", [ (0, uo 0); (0, ui 0) ]); ("s", [ (0, uo 1); (0, ui 1) ]); ("null", [ (0, uio 3) ]); ("fct", [ (0, uio 4) ]); ("err", [ (0, uio 5) ]);
        ("en", [ (0, uio 6) ]) ]
  in
  let c = chip bn 0 in
  I.write c "spw_tx" "link_enabled" (bits 1 1);
  I.start c "spw_rx" "receive_link";
  I.start c "spw_tx" "link";
  run bn 6000;
  check_eq "state after start-up (5 = Run)" show_int 5 (int (I.read c "spw_tx" "state_now"));
  List.iter (fun t -> ignore (I.push c "spw_tx" "tx_chars" (bits 9 t))) [ 0x41; 0x42; 0xC3; 0x101 (* EOP *); 0x103; 0x2A (* ESC + data: time-code *) ];
  run bn 6000;
  let toks = drain c "spw_rx" "rx_tokens" in
  let toks = List.filter (fun t -> t <> 0x200) toks (* FCTs *) in
  check_eq "tokens" show_hexes [ 0x41; 0x42; 0xC3; 0x201; 0x32A ] toks;
  check_eq "still Run" show_int 5 (int (I.read c "spw_tx" "state_now"));
  check "no rx error" (List.for_all (fun (_, v) -> not v) (edges bn "err"));
  exit (if !failures = 0 then 0 else 1)
