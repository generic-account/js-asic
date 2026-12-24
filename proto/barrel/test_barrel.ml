(* Cyclesim of core + 8 ports, N = 4 and 8 (flops):
   thread 0 toggles pin 0 through port 0 (NRZ, 0x5555 words) at an exact
   period; thread 1 counts; thread 2 runs CRC-32 over "123456789".
   Checks: round-robin issue order, pin edges exactly [period] apart,
   counter writes exactly 2N cycles apart, CRC result. *)
open! Base
open Hardcaml
open Barrel_proto.Barrel
module A = Asm

let failures = ref 0

let check name ok =
  Stdio.printf "  %-48s %s\n" name (if ok then "ok" else "FAIL");
  if not ok then Int.incr failures
;;

let program ~period =
  let t0 = 16
  and t1 = 48
  and t2 = 80
  and idle = 120 in
  let code =
    List.init 8 ~f:(fun i -> i, A.br (match i with 0 -> t0 | 1 -> t1 | 2 -> t2 | _ -> idle))
    @ List.mapi
        ~f:(fun i w -> t0 + i, w)
        [ A.li 1 period
        ; A.pwr ~port:0 ~reg:2 1
        ; A.time 2
        ; A.addi 2 2 60
        ; A.pwr ~port:0 ~reg:1 2
        ; A.li 3 0xF1 (* enable, output, NRZ, timer, 16 bits *)
        ; A.pwr ~port:0 ~reg:3 3
        ; A.li 4 0x5555
        ; A.wait_port 0 (* t0 + 8 *)
        ; A.pwr ~port:0 ~reg:0 4
        ; A.br (t0 + 8)
        ]
    @ List.mapi ~f:(fun i w -> t1 + i, w) [ A.li 1 0; A.addi 1 1 1; A.br (t1 + 1) ]
    @ List.mapi
        ~f:(fun i w -> t2 + i, w)
        ([ A.li 1 0xFFFF
         ; A.crc 3 1
         ; A.crc 4 1
         ; A.li 1 0x8320
         ; A.crc 1 1
         ; A.li 1 0xEDB8
         ; A.crc 2 1
         ]
         @ List.concat_map (String.to_list "123456789") ~f:(fun ch -> [ A.li 1 (Char.to_int ch); A.crc 0 1 ])
         @ [ A.crc 5 ~rd:2 0; A.crc 6 ~rd:3 0; A.br idle ])
    @ [ idle, A.br idle ]
  in
  code
;;

let run threads =
  Stdio.printf "N = %d\n" threads;
  let period = (3 * threads) + 1 in
  let sim =
    Cyclesim.create (top_circuit ~debug:true ~threads ~storage:Flops ~name:"barrel_top" ())
  in
  let inp n = Cyclesim.in_port sim n
  and out n = Cyclesim.out_port sim n in
  let set n w v = inp n := Bits.of_int ~width:w v in
  let get n = Bits.to_int !(out n) in
  (* async reset: Cyclesim applies it with [reset], not through the pin *)
  Cyclesim.reset sim;
  set "prog_we" 1 1;
  List.iter (program ~period) ~f:(fun (a, w) ->
    set "prog_addr" 9 a;
    set "prog_data" 32 w;
    Cyclesim.cycle sim);
  set "prog_we" 1 0;
  set "run" 1 1;
  let tids = ref []
  and edges = ref []
  and counts = ref []
  and crc = ref [] in
  let last_pin = ref 0 in
  for cyc = 0 to 2999 do
    tids := get "issue_tid" :: !tids;
    Cyclesim.cycle sim;
    let pin = get "pin_out" land 1 in
    if pin <> !last_pin then edges := cyc :: !edges;
    last_pin := pin;
    if get "wb_en" = 1
    then (
      match get "wb_tid", get "wb_rd" with
      | 1, 1 -> counts := (cyc, get "wb_data") :: !counts
      | 2, (2 | 3) -> crc := (get "wb_rd", get "wb_data") :: !crc
      | _ -> ())
  done;
  let tids = List.rev !tids
  and edges = List.rev !edges
  and counts = List.drop (List.rev !counts) 1 (* the li r1, 0 *) in
  check "round robin issue order" (List.for_alli tids ~f:(fun i t -> t = i % threads));
  let gaps l = List.map2_exn (List.drop_last_exn l) (List.tl_exn l) ~f:(fun a b -> b - a) in
  let eg = gaps edges in
  check
    (Printf.sprintf "pin 0: %d edges, all %d cycles apart" (List.length edges) period)
    (List.length edges > 100 && List.for_all eg ~f:(( = ) period));
  let cg = gaps (List.map counts ~f:fst) in
  check
    (Printf.sprintf "counter: %d writes, %d cycles apart, +1 each" (List.length counts) (2 * threads))
    (List.length counts > 100
     && List.for_all cg ~f:(( = ) (2 * threads))
     && List.for_alli counts ~f:(fun i (_, v) -> v = (i + 1) land 0xffff));
  let crc32 =
    match List.Assoc.find !crc 3 ~equal:( = ), List.Assoc.find !crc 2 ~equal:( = ) with
    | Some hi, Some lo -> lnot ((hi lsl 16) lor lo) land 0xFFFFFFFF
    | _ -> -1
  in
  check (Printf.sprintf "CRC-32(\"123456789\") = %08x" crc32) (crc32 = 0xCBF43926)
;;

let () =
  run 4;
  run 8;
  if !failures > 0 then Stdlib.exit 1
;;
