(* The barrel chip (bchip.ml) end to end in Cyclesim: the host talks over
   the SPI pins only; programs are hand-assembled (Bdecode.Asm). *)
open! Base
open Hardcaml
module B = Js_asic.Bchip
module Sim = Cyclesim.With_interface (B.I) (B.O)
module Spi = Js_asic.Host_spi_model
module A = Js_asic.Bdecode.Asm
module Src = Js_asic.Bdecode.Src
module P = Js_asic.Tport
module Pf = Js_asic.Bdecode.Pf

type t =
  { sim : Sim.t
  ; i : Bits.t ref B.I.t
  ; o : Bits.t ref B.O.t
  ; mutable cycles : int
  ; mutable loop : int -> int -> int (* uio_out -> uio_oe -> uio_in *)
  ; mutable host_ui : int (* ui[7:5]: the host SPI pins *)
  ; mutable ext_ui : int -> int (* ui[4:0] in cycle t *)
  ; wave : (int, int * int) Hashtbl.t (* cycle -> uio_out, uio_oe in it *)
  ; mutable tb_off : int (* the chip's time base in cycle t is t + tb_off *)
  ; mutable probe : unit -> unit (* after each cycle *)
  }

let value x = Bits.to_int !x

let create () =
  let sim = Sim.create ~config:Cyclesim.Config.trace_all B.create in
  let t =
    { sim
    ; i = Cyclesim.inputs sim
    ; o = Cyclesim.outputs ~clock_edge:Before sim
    ; cycles = 0
    ; loop = (fun _ _ -> 0xff)
    ; host_ui = 0x80
    ; ext_ui = (fun _ -> 0)
    ; wave = Hashtbl.create (module Int)
    ; tb_off = 0
    ; probe = (fun () -> ())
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
  (* the time base register after this edge is the time of cycle 0 *)
  let tb =
    match Cyclesim.lookup_reg_by_name sim "time_base" with
    | Some r -> Bits.to_int (Cyclesim.Reg.to_bits r)
    | None -> failwith "no time_base"
  in
  t.tb_off <- tb;
  t
;;

(* the pads: uio_in from the last cycle's outputs (t.loop), ui from the
   host pins and ext_ui; outputs recorded per cycle *)
let cycle t =
  t.i.uio_in := Bits.of_int ~width:8 (t.loop (value t.o.uio_out) (value t.o.uio_oe));
  t.i.ui_in := Bits.of_int ~width:8 (t.host_ui lor (t.ext_ui t.cycles land 0x1f));
  Cyclesim.cycle t.sim;
  Hashtbl.set t.wave ~key:t.cycles ~data:(value t.o.uio_out, value t.o.uio_oe);
  t.probe ();
  t.cycles <- t.cycles + 1
;;

let run t n =
  for _ = 1 to n do
    cycle t
  done
;;

let pins t ~cs ~sclk ~mosi =
  let b x k = if x then 1 lsl k else 0 in
  t.host_ui <- b (not cs) 7 lor b sclk 5 lor b mosi 6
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

(* ---------------- the timed ports (tport.ml) ---------------- *)

let mode_bits l = List.fold l ~init:0 ~f:(fun acc k -> acc lor (1 lsl k))

(* configure port p (mode, a, b) through r1, then STOP: the pin takes its
   idle level and drive *)
let port_cfg pt ~mode ~a ~b =
  [ A.ldi 1 a
  ; A.pcfg pt P.r_a 1
  ; A.ldi 1 b
  ; A.pcfg pt P.r_b 1
  ; A.ldi 1 (mode_bits mode)
  ; A.pcfg pt P.r_mode 1
  ; A.pabort pt
  ]
;;

(* the chip cycle whose time base is [tb] *)
let cycle_of t tb =
  assert (t.cycles < 0x10000);
  (tb - t.tb_off) land 0xffff
;;

let pin_at t ~bit c = (fst (Hashtbl.find_exn t.wave c) lsr bit) land 1
let oe_at t ~bit c = (snd (Hashtbl.find_exn t.wave c) lsr bit) land 1

(* uio[bit] against [want] in every cycle of [lo, hi) (shown from c0 = T) *)
let check_pin ?(what = pin_at) t ~name ~bit ~c0 ~lo ~hi want =
  let bad = List.filter (List.range lo hi) ~f:(fun c -> what t ~bit c <> want c) in
  match bad with
  | [] -> Stdio.printf "%s exact, cycles T%+d..T%+d\n" name (lo - c0) (hi - c0 - 1)
  | c :: _ -> Stdio.printf "%s: %d bad cycles, first %d (got %d)\n" name (List.length bad) c (what t ~bit c)
;;

(* the changes of uio[bit] in [lo, hi), as offsets from [c0] *)
let edges t ~bit ~c0 ~lo ~hi =
  List.filter_map (List.range (lo + 1) hi) ~f:(fun c ->
    if pin_at t ~bit c <> pin_at t ~bit (c - 1) then Some (Printf.sprintf "%+d" (c - c0)) else None)
  |> String.concat ~sep:" "
;;

let bits_lsb v n = List.init n ~f:(fun k -> (v lsr k) land 1)

let%expect_test "UART transmit at T, loopback receive (chars), cycle-exact" =
  let t = create () in
  (* uio2 (port 2) drives uio3 (port 3); released pads read 1 *)
  t.loop <- (fun out oe -> if oe land 4 <> 0 then (0xff land lnot 8) lor (((out lsr 2) land 1) lsl 3) else 0xff);
  chan t 0 ~base:0x100 ~size:16;
  chan t 1 ~base:0x110 ~size:16;
  let p = 16 in
  let nbytes = 5 in
  (* thread 0: TX on port 2, idle high; the first start bit at T = now +
     400; 10-bit words (start 0, 8 data, stop 1), each marked last (a gap
     is no underrun); then waits for idle (PCFG) and stores the status *)
  let tx =
    port_cfg 2 ~mode:[ P.m_idle_lvl; P.m_idle_drv ] ~a:(p / 2) ~b:(p / 2)
    @ A.
        [ ldi 5 nbytes
        ; time 0
        ; addi 0 0 400
        ; sett 0
        ; st 0 0
        ; at 2
        ; label "next"
        ; pop 2 1
        ; shli 2 2 1
        ; ori 2 2 0x200
        ; out ~flags:(Pf.tx lor Pf.last) 2 2 10
        ; subi 5 5 1
        ; bnz "next"
        ; pcfg 2 P.r_mode 1 (* blocks while busy: waits for the end *)
        ; pstat 3 2
        ; st 3 1
        ; done_
        ]
  in
  (* thread 1: RX on port 3: a repeating 10-bit receive word started by
     each seen fall (es), read in the middle of each bit (a = P / 2); the
     word is in q[15:6] *)
  let rx =
    port_cfg 3 ~mode:[ P.m_es; P.m_efall ] ~a:(p / 2) ~b:(p / 2)
    @ A.
        [ ldi 5 nbytes
        ; pstart ~flags:Pf.rep 3 10
        ; label "next"
        ; in_ 3 3
        ; shri 3 3 6
        ; push 0 3
        ; subi 5 5 1
        ; bnz "next"
        ; pstat 3 3
        ; st 3 0
        ; done_
        ]
  in
  load t ~org:0 tx;
  load t ~org:0x40 rx;
  page t 0 1;
  page t 1 2;
  slots t [ 0; -1; -1; -1; 1; -1; -1; -1 ];
  let bytes = [ 0x55; 0xa3; 0x00; 0xff; 0x3c ] in
  push t 1 bytes;
  start t 1 0x40;
  run t 200;
  start t 0 0;
  ignore (wait_done t 0 : int);
  ignore (wait_done t 1 : int);
  let tt = List.hd_exn (mem t 16 1) in
  let c_t = cycle_of t tt in
  let words = List.map bytes ~f:(fun b -> (b lsl 1) lor 0x200) in
  let line = List.concat_map words ~f:(fun w -> bits_lsb w 10) in
  let want c =
    if c < c_t then 1 else (match List.nth line ((c - c_t) / p) with Some v -> v | None -> 1)
  in
  let hi = c_t + (List.length line * p) + 50 in
  check_pin t ~name:"tx pin" ~bit:2 ~c0:c_t ~lo:(c_t - 100) ~hi want;
  check_pin t ~name:"tx oe" ~what:oe_at ~bit:2 ~c0:c_t ~lo:(c_t - 100) ~hi (fun _ -> 1);
  Stdio.printf "tx edges from T: %s\n" (edges t ~bit:2 ~c0:c_t ~lo:(c_t - 100) ~hi);
  let n = count t 0 in
  Stdio.printf "received %d: %s (sent %s)\n" n (hex (pop t 0 n)) (hex words);
  Stdio.printf "status tx %02x rx %02x\n" (List.hd_exn (mem t 17 1)) (List.hd_exn (mem t 32 1));
  [%expect {|
    tx pin exact, cycles T-100..T+849
    tx oe exact, cycles T-100..T+849
    tx edges from T: +0 +16 +32 +48 +64 +80 +96 +112 +128 +144 +160 +176 +208 +256 +272 +288 +320 +464 +480 +496 +640 +688 +752 +784
    received 5: 02aa 0346 0200 03fe 0278 (sent 02aa 0346 0200 03fe 0278)
    status tx 10 rx 50
    |}]
;;

(* Manchester (1 = low then high), half bit [hb], LSB first, from [o] *)
let manch_wave ?(idle = 0) ~o ~hb bits c =
  if c < o
  then idle
  else (
    let j = (c - o) / (2 * hb) in
    match List.nth bits j with
    | None -> idle
    | Some b -> if (c - o) % (2 * hb) < hb then 1 - b else b)
;;

let%expect_test "Manchester transmit, 3 cycles a half bit (10BASE-T style), a thread with 2 slots" =
  let t = create () in
  chan t 0 ~base:0x100 ~size:16;
  (* the frame: preamble and SFD as LSB-first words, then a payload *)
  let frame = [ 0x5555; 0x5555; 0x5555; 0xD555; 0x1234; 0xBEEF ] in
  let prog =
    port_cfg 4 ~mode:[ P.m_manch; P.m_idle_drv ] ~a:3 ~b:3
    @ A.
        [ pop 5 0 (* the number of words *)
        ; time 0
        ; addi 0 0 300
        ; sett 0
        ; st 0 0
        ; at 4
        ; subi 5 5 1
        ; label "loop"
        ; pop 2 0
        ; out ~flags:Pf.tx 4 2 16
        ; subi 5 5 1
        ; bnz "loop"
        ; pop 2 0
        ; out ~flags:(Pf.tx lor Pf.last) 4 2 16
        ; pcfg 4 P.r_mode 1
        ; pstat 3 4
        ; st 3 1
        ; done_
        ]
  in
  load t ~org:0 prog;
  page t 2 1;
  slots t [ 2; -1; -1; -1; 2; -1; -1; -1 ];
  push t 0 (List.length frame :: frame);
  start t 2 0;
  ignore (wait_done t 2 : int);
  let c_t = cycle_of t (List.hd_exn (mem t 16 1)) in
  let bits = List.concat_map frame ~f:(fun w -> bits_lsb w 16) in
  let hi = c_t + (List.length bits * 6) + 40 in
  check_pin t ~name:"manchester pin" ~bit:4 ~c0:c_t ~lo:(c_t - 50) ~hi (manch_wave ~o:c_t ~hb:3 bits);
  check_pin t ~name:"manchester oe" ~what:oe_at ~bit:4 ~c0:c_t ~lo:(c_t - 50) ~hi (fun _ -> 1);
  Stdio.printf "first edges from T: %s\n"
    (String.concat ~sep:" " (List.take (String.split (edges t ~bit:4 ~c0:c_t ~lo:(c_t - 50) ~hi) ~on:' ') 12));
  Stdio.printf "status %02x\n" (List.hd_exn (mem t 17 1));
  [%expect {|
    manchester pin exact, cycles T-50..T+615
    manchester oe exact, cycles T-50..T+615
    first edges from T: +3 +9 +15 +21 +27 +33 +39 +45 +51 +57 +63 +69
    status 10
    |}]
;;

let%expect_test "clocked_by receive (SPI target, mode 0) from pins: ui0 sck, ui1 mosi" =
  let t = create () in
  chan t 0 ~base:0x100 ~size:16;
  (* net 0 = pin 15 (ui0, the clock); port 16 (ui1) is clocked by it *)
  write t 0x3200 [ 15 ];
  let prog =
    port_cfg 16 ~mode:[ P.m_ck; P.m_erise ] ~a:0 ~b:1
    @ A.
        [ ldi 5 3
        ; pstart ~flags:Pf.rep 16 8
        ; label "next"
        ; in_ 3 16
        ; shri 3 3 8
        ; brev 3 3 8 (* SPI is MSB first *)
        ; push 0 3
        ; subi 5 5 1
        ; bnz "next"
        ; pstat 3 16
        ; st 3 0
        ; done_
        ]
  in
  load t ~org:0 prog;
  page t 6 1;
  slots t [ -1; -1; -1; -1; -1; -1; 6; -1 ];
  start t 6 0;
  run t 100;
  let sent = [ 0xC3; 0x5E; 0xA5 ] in
  let bits = List.concat_map sent ~f:(fun b -> List.rev (bits_lsb b 8)) in
  let o = t.cycles + 20 in
  let n = List.length bits in
  (* sck low on [o + 12 j, o + 12 j + 6), high after; mosi bit j on
     [o + 12 j, o + 12 (j + 1)) *)
  t.ext_ui
  <- (fun c ->
       if c < o || c >= o + (12 * n)
       then 0
       else (
         let j = (c - o) / 12 in
         let sck = if (c - o) % 12 >= 6 then 1 else 0 in
         sck lor (List.nth_exn bits j lsl 1)));
  ignore (wait_done t 6 : int);
  let k = count t 0 in
  Stdio.printf "received %d: %s; status %02x\n" k (hex (pop t 0 k)) (List.hd_exn (mem t 16 1));
  [%expect {| received 3: 00c3 005e 00a5; status 50 |}]
;;

(* An item that sees txr in X can find txr = 0 in W: a keep word reaches
   its last bit in between (here: A, 2 bits with readback, read a after
   its start; the thread's next OUT is in X 7 cycles after A's W). The
   port refuses it, the barrel replays it; it then blocks until A's
   result is taken (by thread 1) and is sent after. Both words are sent
   and read back for every a. *)
let%expect_test "an item refused in W replays (no lost item)" =
  List.iter [ 4; 5; 6; 7; 8 ] ~f:(fun a ->
    let t = create () in
    chan t 0 ~base:0x100 ~size:16;
    let replays = ref 0 in
    let node = Option.value_exn (Cyclesim.lookup_node_by_name t.sim "port_replay") in
    t.loop <- (fun out oe -> out land oe lor (lnot oe land 0xff));
    t.probe <- (fun () -> replays := !replays + Cyclesim.Node.to_int node);
    let send =
      port_cfg 5 ~mode:[ P.m_idle_lvl; P.m_idle_drv ] ~a ~b:5
      @ A.
          [ ldi 2 0b01
          ; ldi 3 0b10
          ; out ~flags:(Pf.tx lor Pf.keep) 5 2 2
          ; out ~flags:(Pf.tx lor Pf.keep lor Pf.last) 5 3 2
          ; done_
          ]
    in
    let take = A.[ label "l"; in_ 4 5; shri 4 4 14; push 0 4; b "l" ] in
    load t ~org:0 send;
    load t ~org:0x40 take;
    slots t [ 0; -1; -1; -1; 1; -1; -1; -1 ];
    start t 1 0x40;
    start t 0 0;
    ignore (wait_done t 0 : int);
    run t 200;
    let k = count t 0 in
    Stdio.printf "a %d: replays %d, read back %d: %s\n" a !replays k (hex (pop t 0 k)));
  [%expect {|
    a 4: replays 0, read back 2: 0001 0002
    a 5: replays 1, read back 2: 0001 0002
    a 6: replays 0, read back 2: 0001 0002
    a 7: replays 0, read back 2: 0001 0002
    a 8: replays 0, read back 2: 0001 0002
    |}]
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
