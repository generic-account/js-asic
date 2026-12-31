(* UPDI: the programmer against the model target, one open-drain wire. *)
open Protodsl
open Dut
open Harness
module I = Interp

let uio = Proto.uio
let p = "updi_programmer" and t = "updi_target"

(* [prog], [net]: the board and the wire's chip pins (updi_core_test.ml:
   the two nodes on their own pins, tied) *)
let run_with ?(prog = Updi.updi_board) ?(net = [ (0, uio 0) ]) () =
  print_endline "updi: programmer <-> model target";
  let bn = bench [ Proto.ir prog ] [ ("updi", net) ] in
  let c = chip bn 0 in
  I.write c p "divisor" (bits 16 520);
  I.write c p "timeout" (bits 24 200_000);
  I.write c t "divisor_t" (bits 16 520);
  I.write c t "guard" (bits 16 1040);
  I.start c t "serve";
  let call tr setup =
    setup ();
    I.start c p tr;
    run bn 1;
    run_until ~limit:4_000_000 bn (fun () -> I.status c p <> I.Busy);
    Printf.printf "  %s: %s at cycle %d\n" tr (show_status (I.status c p)) bn.now;
    check (tr ^ " done") (I.status c p = I.Done)
  in
  let got () = int (I.read c p "got") in
  call "enable" (fun () -> I.write c p "reset_link" (bits 1 1));
  check_eq "STATUSA (UPDIREV)" show_hex 0x30 (got ());
  call "load_cs" (fun () -> I.write c p "cs" (bits 4 2));
  check_eq "CTRLA as stored by enable" show_hex 0x80 (got ());
  call "store_byte" (fun () -> I.write c p "address" (bits 16 0x1234); I.write c p "value" (bits 8 0x5A));
  check_eq "STS seen by target" show_hexes [ 0x12345A ] (drain c t "writes");
  call "load_byte" (fun () -> ());
  check_eq "LDS" show_hex (0x12 lxor 0x34) (got ());
  call "read_block" (fun () -> I.write c p "address" (bits 16 0x3F00); I.write c p "count" (bits 9 5));
  check_eq "REPEAT + LD *ptr++" show_hexes [ 0; 1; 2; 3; 4 ] (drain c p "rx_bytes");
  call "read_sib" (fun () -> ());
  check_eq "SIB" (fun l -> String.init (List.length l) (fun i -> Char.chr (List.nth l i))) (List.init 16 (fun i -> Char.code "megaAVR P:0D:1-3".[i])) (drain c p "rx_bytes");
  call "send_key" (fun () -> I.write c p "key" (Hardcaml.Bits.of_string "64'h2067_6f72_504d_564e"));
  check_eq "KEY last byte (MSB)" show_hexes [ 0xFFFF20 ] (drain c t "writes");
  (* no target: No_response *)
  I.stop c t;
  run bn 10;
  I.start c p "load_cs";
  run bn 1;
  run_until ~limit:4_000_000 bn (fun () -> I.status c p <> I.Busy);
  check_eq "silent target" show_status (I.Failed 1) (I.status c p);
  ()

let run = run_with
