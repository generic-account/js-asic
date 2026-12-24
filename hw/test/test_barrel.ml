(* The barrel chip (bchip.ml) end to end in Cyclesim: the host talks over
   the SPI pins only; programs are hand-assembled (Bdecode.Asm). *)
open! Base
open Hardcaml
module B = Js_asic.Bchip
module Sim = Cyclesim.With_interface (B.I) (B.O)
module Spi = Js_asic.Host_spi_model
module A = Js_asic.Bdecode.Asm
module Src = Js_asic.Bdecode.Src
module P = Js_asic.Tport_stub

type t =
  { sim : Sim.t
  ; i : Bits.t ref B.I.t
  ; o : Bits.t ref B.O.t
  ; mutable cycles : int
  ; mutable loop : int -> int -> int (* uio_out -> uio_oe -> uio_in *)
  }

let create () =
  let sim = Sim.create B.create in
  let t =
    { sim
    ; i = Cyclesim.inputs sim
    ; o = Cyclesim.outputs ~clock_edge:Before sim
    ; cycles = 0
    ; loop = (fun _ _ -> 0)
    }
  in
  t.i.rst_n := Bits.gnd;
  t.i.ui_in := Bits.of_int ~width:8 0x80;
  Cyclesim.cycle sim;
  Cyclesim.cycle sim;
  t.i.rst_n := Bits.vdd;
  for _ = 1 to 4 do
    Cyclesim.cycle sim
  done;
  t
;;

let value x = Bits.to_int !x

let cycle t =
  t.i.uio_in := Bits.of_int ~width:8 (t.loop (value t.o.uio_out) (value t.o.uio_oe));
  Cyclesim.cycle t.sim;
  t.cycles <- t.cycles + 1
;;

let run t n =
  for _ = 1 to n do
    cycle t
  done
;;

let pins t ~cs ~sclk ~mosi =
  let b x k = if x then 1 lsl k else 0 in
  t.i.ui_in := Bits.of_int ~width:8 (b (not cs) 7 lor b sclk 5 lor b mosi 6)
;;

(* one SPI frame (mode 0, 2 cycles per half bit); the bytes read back *)
let transfer t bits =
  pins t ~cs:true ~sclk:false ~mosi:false;
  run t 2;
  let byte = ref 0 in
  let got = ref [] in
  List.iteri bits ~f:(fun n bit ->
    pins t ~cs:true ~sclk:false ~mosi:bit;
    run t 2;
    pins t ~cs:true ~sclk:true ~mosi:bit;
    cycle t;
    byte := ((!byte lsl 1) lor (value t.o.uo_out lsr 7)) land 255;
    if n >= 32 && n % 8 = 7 then got := !byte :: !got;
    cycle t);
  pins t ~cs:true ~sclk:false ~mosi:false;
  run t 2;
  pins t ~cs:false ~sclk:false ~mosi:false;
  run t 3;
  List.rev !got
;;

let write t addr bytes = ignore (transfer t (Spi.write addr bytes) : int list)
let read t addr n = transfer t (Spi.read addr n)
let le16 x = [ x land 255; (x lsr 8) land 255 ]
let le32 x = le16 (x land 0xffff) @ le16 (x lsr 16)

let words16 bytes =
  let rec go = function
    | lo :: hi :: rest -> (lo lor (hi lsl 8)) :: go rest
    | _ -> []
  in
  go bytes
;;

let load t ~org items = write t (4 * org) (List.concat_map (A.assemble ~org items) ~f:le32)

(* entries: thread or -1 *)
let slots t entries =
  let nib e = if e < 0 then 0 else 8 lor e in
  let rec pairs = function
    | a :: b :: rest -> (nib a lor (nib b lsl 4)) :: pairs rest
    | _ -> []
  in
  write t 0x3000 (pairs entries);
  write t 0x3004 [ 1 ]
;;

let start t tid pc = write t (0x3010 + (4 * tid)) [ pc land 255; pc lsr 8 ]
let page t tid p = write t (0x3040 + tid) [ p ]
let status t tid = List.hd_exn (read t (0x3010 + (4 * tid)) 1)
let mem t w n = words16 (read t (0x2000 + (2 * w)) (2 * n))
let chan t ch ~base ~size = write t (0x3100 + (8 * ch)) (le16 base @ le16 size)
let count t ch = List.hd_exn (words16 (read t (0x3104 + (8 * ch)) 2))
let push t ch ws = write t (0x4000 + (0x100 * ch)) (List.concat_map ws ~f:le16)
let pop t ch n = words16 (read t (0x4000 + (0x100 * ch)) (2 * n))

let wait_done t tid =
  let rec go k =
    if k = 0 then failwith "thread did not finish";
    let s = status t tid in
    if s land 2 = 0 then go (k - 1) else s
  in
  go 200
;;

let hex l = String.concat ~sep:" " (List.map l ~f:(Printf.sprintf "%04x"))

(* ------------------------------------------------------------------ *)

let%expect_test "two programs over SPI, then the slot table" =
  let t = create () in
  (* thread 0: r0 = sum 1..10; time of the loop; store at page 1 *)
  let prog_a =
    A.
      [ ldi 0 0
      ; ldi 1 10
      ; time 4
      ; label "loop"
      ; add 0 0 1
      ; subi 1 1 1
      ; bnz "loop"
      ; time 5
      ; sub 5 5 4
      ; st 0 0
      ; st 5 1
      ; done_
      ]
  in
  (* thread 1: a 32-bit add with carry and a few logic ops; page 2 *)
  let prog_b =
    A.
      [ ldi 0 0xfff0
      ; ldi 1 0x0001
      ; ldi 2 0x0020
      ; ldi 3 0x0002
      ; add 0 0 2
      ; alu Js_asic.Bdecode.Op.addc 1 1 3
      ; xori 4 0 0x00ff
      ; ext 5 4 ~pos:4 ~len:4
      ; st 0 0
      ; st 1 1
      ; st 4 2
      ; st 5 3
      ; done_
      ]
  in
  load t ~org:0 prog_a;
  load t ~org:0x100 prog_b;
  page t 0 1;
  page t 1 2;
  (* thread 0 in slots 0 and 4 (an issue every 4 cycles), thread 1 in slot 2 *)
  slots t [ 0; -1; 1; -1; 0; -1; -1; -1 ];
  start t 0 0;
  start t 1 0x100;
  Stdio.printf "status %x %x\n" (wait_done t 0) (wait_done t 1);
  (* thread 0's loop: TIME to TIME is 31 instructions, one issue per 4
     cycles (slots 0 and 4): 124 = 0x7c *)
  Stdio.printf "thread 0: %s\n" (hex (mem t 16 2));
  Stdio.printf "thread 1: %s\n" (hex (mem t 32 4));
  [%expect {|
    status 2 2
    thread 0: 0037 007c
    thread 1: 0010 0004 00ef 000e
    |}]
;;

let%expect_test "a thread owning all 8 slots" =
  let t = create () in
  let prog =
    A.
      [ ldi 0 1
      ; time 6
      ; add 0 0 0
      ; add 0 0 0
      ; add 0 0 0
      ; add 0 0 0
      ; addi 1 0 5
      ; add 2 1 0
      ; sub 3 2 1
      ; mov 4 3
      ; time 7
      ; sub 7 7 6
      ; st 0 0
      ; st 1 1
      ; st 2 2
      ; st 3 3
      ; st 4 4
      ; st 7 5
      ; done_
      ]
  in
  load t ~org:0 prog;
  slots t (List.init 8 ~f:(fun _ -> 0));
  start t 0 0;
  ignore (wait_done t 0 : int);
  (* 9 instructions from TIME to TIME at one issue per 4 cycles *)
  Stdio.printf "%s\n" (hex (mem t 0 6));
  [%expect {| 0010 0015 0025 0010 0010 0024 |}]
;;

let%expect_test "FIFO host to thread and back" =
  let t = create () in
  chan t 2 ~base:0x100 ~size:5;
  chan t 3 ~base:0x200 ~size:7;
  let prog =
    A.
      [ label "loop"
      ; pop 0 2
      ; addi 0 0 0x101
      ; push 3 0
      ; b "loop"
      ]
  in
  load t ~org:0x40 prog;
  slots t [ -1; -1; -1; 5; -1; -1; -1; -1 ];
  start t 5 0x40;
  let sent = List.init 12 ~f:(fun k -> (k * 0x1111) land 0xffff) in
  (* in bursts that fit the 5-word ring *)
  let got = ref [] in
  List.iter (List.chunks_of sent ~length:4) ~f:(fun ws ->
    push t 2 ws;
    run t 200;
    let n = count t 3 in
    got := !got @ pop t 3 n);
  Stdio.printf "%s\n" (hex !got);
  Stdio.printf "count %d %d, thread %x\n" (count t 2) (count t 3) (status t 5);
  [%expect {|
    0101 1212 2323 3434 4545 5656 6767 7878 8989 9a9a abab bcbc
    count 0 0, thread 1
    |}]
;;

let%expect_test "CRC-32 check value, CRC-16 in nibbles" =
  let t = create () in
  write t 0x3050 (le32 0x04C11DB7 @ le32 0x10210000);
  let msg = List.map (String.to_list "123456789") ~f:Char.to_int in
  let crc32 =
    A.[ ldi 0 0xffff; ldi 1 0xffff ]
    @ List.concat_map msg ~f:(fun c -> A.[ ldi 2 c; crc ~lsb:true ~poly:0 0 2 ])
    @ A.[ xori 0 0 0xffff; xori 1 1 0xffff; st 0 0; st 1 1; done_ ]
  in
  (* CRC-16/CCITT-FALSE, MSB first, the state in the high half (r3) *)
  let crc16 =
    A.[ ldi 2 0; ldi 3 0xffff ]
    @ List.concat_map msg ~f:(fun c ->
      A.[ ldi 4 c; crc ~n:4 ~poly:1 2 4; shli 4 4 4; crc ~n:4 ~poly:1 2 4 ])
    @ A.[ st 3 2; done_ ]
  in
  load t ~org:0 crc32;
  load t ~org:0x80 crc16;
  slots t [ 0; 1; -1; -1; 0; 1; -1; -1 ];
  start t 0 0;
  start t 1 0x80;
  ignore (wait_done t 0 : int);
  ignore (wait_done t 1 : int);
  (match mem t 0 3 with
   | [ lo; hi; c16 ] -> Stdio.printf "crc32 %04x%04x crc16 %04x\n" hi lo c16
   | _ -> assert false);
  [%expect {| crc32 cbf43926 crc16 29b1 |}]
;;

let%expect_test "UART-style transmit through a port, loopback receive" =
  let t = create () in
  (* uio0 (port 0) drives uio1 (port 1) *)
  t.loop <- (fun out oe -> if oe land 1 = 1 then (out land 1) lsl 1 else 2);
  chan t 0 ~base:0x000 ~size:16;
  chan t 1 ~base:0x010 ~size:16;
  let period = 8 in
  let tx =
    A.
      [ ldi 1 period
      ; pcfg 0 P.Cfg.period 1
      ; ldi 1 3 (* drive, idle high *)
      ; pcfg 0 P.Cfg.mode 1
      ; label "next"
      ; pop 2 1
      ; shli 2 2 1
      ; ori 2 2 0x200 (* start 0, 8 data bits, stop 1 *)
      ; out 0 2 10
      ; b "next"
      ]
  in
  let rx =
    A.
      [ ldi 1 period
      ; pcfg 1 P.Cfg.period 1
      ; ldi 1 10 (* first sample ~1.5 bits after the edge (it is seen 3 cycles late) *)
      ; pcfg 1 P.Cfg.offset 1
      ; ldi 1 7
      ; pcfg 1 P.Cfg.rx_bits 1
      ; ldi 1 4 (* re-arm *)
      ; pcfg 1 P.Cfg.mode 1
      ; pstart 1 P.Start.on_fall
      ; label "next"
      ; in_ 3 1
      ; push 0 3
      ; b "next"
      ]
  in
  load t ~org:0 tx;
  load t ~org:0x20 rx;
  slots t [ 0; -1; -1; -1; 1; -1; -1; -1 ];
  start t 1 0x20;
  run t 100;
  start t 0 0;
  let bytes = [ 0x55; 0xa3; 0x00; 0xff; 0x3c ] in
  push t 1 bytes;
  run t (List.length bytes * 10 * period + 200);
  let n = count t 0 in
  Stdio.printf "received %d: %s\n" n (hex (pop t 0 n));
  [%expect {| received 5: 0055 00a3 0000 00ff 003c |}]
;;

let%expect_test "WAIT on T and an ~on vector" =
  let t = create () in
  let prog =
    A.
      [ time 0
      ; addi 1 0 200
      ; sett 1
      ; wait Src.t
      ; time 2
      ; sub 2 2 1
      ; st 2 0
      ; addi 1 2 0 (* r1 = late *)
      ; time 0
      ; addi 0 0 300
      ; sett 0
      ; on 1 Src.t "handler"
      ; label "spin"
      ; addi 3 3 1
      ; b "spin"
      ; label "handler"
      ; time 4
      ; sub 4 4 0
      ; st 4 1
      ; done_
      ]
  in
  load t ~org:0 prog;
  slots t [ 3; -1; -1; -1; -1; -1; -1; -1 ];
  start t 3 0;
  ignore (wait_done t 3 : int);
  (* One slot: an issue every 8 cycles, all X stages at one phase p mod 8.
     WAIT T (T = p + 200) passes at its X with time = T; the TIME after it
     is one instruction (8 cycles) later: 8. The ~on: T = p + 300 = p + 4
     (mod 8); the first F at or after T is T + 2 (F = X - 2), it fetches the
     vector, whose TIME executes at T + 4: 4. *)
  Stdio.printf "%s\n" (hex (mem t 0 2));
  [%expect {| 0008 0004 |}]
;;

(* The issue rule (barrel.ml): a thread issues in its slot iff its last
   issue was >= 4 cycles earlier. TIME to TIME across 12 instructions,
   against that rule from the first TIME's issue cycle (slot = time mod 8,
   F = X - 2). *)
let%expect_test "issue timing follows the slot rule for any table" =
  let tables =
    [ [ 0 ]; [ 0; 1 ]; [ 0; 2 ]; [ 0; 4 ]; [ 0; 3; 5 ]; [ 1; 2; 3 ]; List.init 8 ~f:Fn.id; [ 7 ] ]
  in
  List.iter tables ~f:(fun owned ->
    let t = create () in
    let prog =
      A.([ time 6 ] @ List.init 12 ~f:(fun _ -> add 0 0 0) @ [ time 7; st 6 0; st 7 1; done_ ])
    in
    load t ~org:0 prog;
    slots t (List.init 8 ~f:(fun s -> if List.mem owned s ~equal:Int.equal then 2 else -1));
    start t 2 0;
    ignore (wait_done t 2 : int);
    match mem t 0 2 with
    | [ t6; t7 ] ->
      let c0 = t6 - 2 in
      let rec next c last n =
        if n = 0
        then last
        else if c - last >= 4 && List.mem owned (c % 8) ~equal:Int.equal
        then next (c + 1) c (n - 1)
        else next (c + 1) last n
      in
      let model = next (c0 + 1) c0 13 - c0 in
      Stdio.printf
        "slots %-16s %3d cycles, model %3d\n"
        (String.concat ~sep:"," (List.map owned ~f:Int.to_string))
        ((t7 - t6) land 0xffff)
        model
    | _ -> assert false);
  [%expect {|
    slots 0                104 cycles, model 104
    slots 0,1              104 cycles, model 104
    slots 0,2              104 cycles, model 104
    slots 0,4               52 cycles, model  52
    slots 0,3,5             69 cycles, model  69
    slots 1,2,3            104 cycles, model 104
    slots 0,1,2,3,4,5,6,7   52 cycles, model  52
    slots 7                104 cycles, model 104
    |}]
;;
