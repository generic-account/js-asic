(* The barrel chip (bchip.ml) end to end in Cyclesim: the host talks over
   the SPI pins only; programs are Bisa ops, assembled by Bdecode.Asm
   (labels; Bisa.encode_a). *)
open! Base
open Hardcaml
module Engine = Js_asic.Barrel
module Chip = Js_asic.Bchip
module Sim = Cyclesim.With_interface (Chip.I) (Chip.O)
module Spi = Js_asic.Host_spi_model
module H = Js_asic.Bhost
module A = Js_asic.Bdecode.Asm
module B = Js_asic.Bisa
module P = Js_asic.Tport

(* port item flags *)
let fl ?(tx = false) ?(keep = false) ?(last = false) ?(rep = false) () = { B.no_flags with tx; keep; last; rep }

type t =
  { sim : Sim.t
  ; i : Bits.t ref Chip.I.t
  ; o : Bits.t ref Chip.O.t
  ; mutable cycles : int
  ; mutable loop : int -> int -> int (* uio_out -> uio_oe -> uio_in *)
  ; mutable host_ui : int (* ui[7:5]: the host SPI pins *)
  ; mutable ext_ui : int -> int (* ui[4:0] in cycle t *)
  ; wave : (int, int * int) Hashtbl.t (* cycle -> uio_out, uio_oe in it *)
  ; mutable tb_off : int (* the chip's time base in cycle t is t + tb_off *)
  ; mutable probe : unit -> unit (* after each cycle *)
  ; rm : Js_asic.Reset_model.t (* the async reset, modelled *)
  }

let value x = Bits.to_int !x

let cycle t =
  t.i.uio_in := Bits.of_int ~width:8 (t.loop (value t.o.uio_out) (value t.o.uio_oe));
  t.i.ui_in := Bits.of_int ~width:8 (t.host_ui lor (t.ext_ui t.cycles land 0x1f));
  Js_asic.Reset_model.cycle t.rm t.sim ~rst_n:(value t.i.rst_n = 1);
  Hashtbl.set t.wave ~key:t.cycles ~data:(value t.o.uio_out, value t.o.uio_oe);
  t.probe ();
  t.cycles <- t.cycles + 1
;;

(* a reset pulse on rst_n (Reset_model.pulse, through [cycle]: the pads
   as the test drives them); in reset every uio is released and uo is low *)
let reset t =
  let step v =
    t.i.rst_n := if v then Bits.vdd else Bits.gnd;
    let r = Js_asic.Reset_model.in_reset t.rm ~rst_n:v in
    cycle t;
    if r && (value t.o.uio_oe <> 0 || value t.o.uo_out <> 0)
    then failwith (Printf.sprintf "in reset: uio_oe %02x uo %02x (want 0 0)" (value t.o.uio_oe) (value t.o.uo_out))
  in
  step true;
  step false;
  step false;
  for _ = 1 to Js_asic.Reset_model.release_edges + Js_asic.Reset_model.free_after do
    step true
  done
;;

(* the time base register now is the time of cycle t.cycles *)
let time_base t =
  match Cyclesim.lookup_reg_by_name t.sim "time_base" with
  | Some r -> Bits.to_int (Cyclesim.Reg.to_bits r)
  | None -> failwith "no time_base"
;;

let set_tb_off t = t.tb_off <- (time_base t - t.cycles) land 0xffff

let create () =
  let sim = Sim.create ~config:Cyclesim.Config.trace_all Chip.create in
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
    ; rm = Js_asic.Reset_model.create ()
    }
  in
  t.i.ui_in := Bits.of_int ~width:8 0x80;
  reset t;
  (* cycle 0 is the first after the reset *)
  t.cycles <- 0;
  Hashtbl.clear t.wave;
  set_tb_off t;
  t
;;

(* the pads: uio_in from the last cycle's outputs (t.loop), ui from the
   host pins and ext_ui; outputs recorded per cycle *)
let run t n =
  for _ = 1 to n do
    cycle t
  done
;;

let pins t ~cs ~sclk ~mosi =
  let b x k = if x then 1 lsl k else 0 in
  t.host_ui <- b (not cs) 7 lor b sclk 5 lor b mosi 6
;;

(* one SPI frame (Host_spi_model.wave); the bytes read back *)
let transfer t bits =
  let byte = ref 0 in
  let n = ref 0 in
  let got = ref [] in
  Array.iter (Spi.wave bits) ~f:(fun (cs, sclk, mosi, sample) ->
    pins t ~cs ~sclk ~mosi;
    cycle t;
    if sample
    then (
      byte := ((!byte lsl 1) lor (value t.o.uo_out lsr 7)) land 255;
      if !n >= 32 && !n % 8 = 7 then got := !byte :: !got;
      Int.incr n));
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
  write t H.slots_addr (pairs entries);
  write t H.commit_addr [ 1 ]
;;

let start t tid pc = write t (H.thread_addr tid) [ pc land 255; pc lsr 8 ]
let page t tid p = write t (H.page_addr tid) [ p ]
let status t tid = List.hd_exn (read t (H.thread_addr tid) 1)
let mem t w n = words16 (read t (H.data_base + (2 * w)) (2 * n))
let chan t ch ~base ~size = match H.chan_ops { ch; base; size } with H.Write (a, bs) -> write t a bs | H.Read _ -> assert false
let count t ch = List.hd_exn (words16 (read t (H.count_addr ch) 2))
let push t ch ws = write t (H.window ch) (List.concat_map ws ~f:le16)
let pop t ch n = words16 (read t (H.window ch) (2 * n))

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
      ; alu B.ADDC 1 1 3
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
  [%test_result: int list] (mem t 0 6) ~expect:[16;21;37;16;16;9];
  [%expect {| |}]
;;

let%expect_test "FIFO host to thread and back" =
  let t = create () in
  chan t 2 ~base:0x100 ~size:4;
  chan t 3 ~base:0x200 ~size:8;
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
  (* in bursts that fit the 4-word ring *)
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
  write t (H.poly_addr 0) (le32 0x04C11DB7 @ le32 0x10210000);
  let msg = List.map (String.to_list "123456789") ~f:Char.to_int in
  let crc32 =
    A.[ ldi 0 0xffff; ldi 1 0xffff ]
    @ List.concat_map msg ~f:(fun c -> A.[ ldi 2 c; crc ~wide:true ~lsb:true ~poly:0 0 2 ])
    @ A.[ xori 0 0 0xffff; xori 1 1 0xffff; st 0 0; st 1 1; done_ ]
  in
  (* CRC-16/CCITT-FALSE, MSB first, narrow: the state in r3 alone *)
  let crc16 =
    A.[ ldi 2 0; ldi 3 0xffff ]
    @ List.concat_map msg ~f:(fun c ->
      A.[ ldi 4 c; crc ~n:4 ~poly:1 3 4; shli 4 4 4; crc ~n:4 ~poly:1 3 4 ])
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
let port_cfg ?(imm = false) pt ~mode ~a ~b =
  if imm
  then
    [ A.pcfgi pt P.r_a a; A.pcfgi pt P.r_b b; A.pcfgi pt P.r_mode (mode_bits mode); A.pabort pt ]
  else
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

let uart_loopback ?t ~imm () =
  let port_cfg = port_cfg ~imm in
  let t = match t with Some t -> t | None -> create () in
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
        ; out ~f:(fl ~tx:true ~last:true ()) 2 2 10
        ; subi 5 5 1
        ; bnz "next"
        ; (if imm then pcfgi 2 P.r_mode (mode_bits [ P.m_idle_lvl; P.m_idle_drv ]) else pcfg 2 P.r_mode 1)
          (* blocks while busy: waits for the end *)
        ; pstat 3 2
        ; st 3 1
        ; done_
        ]
  in
  (* thread 1: RX on port 3: a repeating 10-bit receive word started by
     each seen fall (es), read in the middle of each bit (a = P / 2); the
     word is in q[15:6]; IN aligns it *)
  let rx =
    port_cfg 3 ~mode:[ P.m_es; P.m_efall ] ~a:(p / 2) ~b:(p / 2)
    @ A.
        [ ldi 5 nbytes
        ; out ~f:(fl ~keep:true ~rep:true ()) 3 0 10
        ; label "next"
        ; in_ 3 3 10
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
  Stdio.printf "status tx %02x rx %02x\n" (List.hd_exn (mem t 17 1)) (List.hd_exn (mem t 32 1))
;;

let%expect_test "UART transmit at T, loopback receive (chars), cycle-exact" =
  uart_loopback ~imm:false ();
  [%expect {|
    tx pin exact, cycles T-100..T+849
    tx oe exact, cycles T-100..T+849
    tx edges from T: +0 +16 +32 +48 +64 +80 +96 +112 +128 +144 +160 +176 +208 +256 +272 +288 +320 +464 +480 +496 +640 +688 +752 +784
    received 5: 02aa 0346 0200 03fe 0278 (sent 02aa 0346 0200 03fe 0278)
    status tx 10 rx 50
    |}]
;;

(* rst_n mid-run (docs/reviews/chip.md finding 1; Reset_model): a UART
   word on the wire when rst_n falls. In reset (low and the two held edges)
   every uio is released and uo low ([reset] checks each cycle); after it
   no thread runs, the time base restarted, the SRAMs kept their words
   (the last run's tx status, word 17), and the same loopback, loaded
   again, gives the same pins and results as on a fresh chip. *)
let%expect_test "rst_n mid-run: pads released at once, state reset, the chip runs again" =
  let t = create () in
  uart_loopback ~t ~imm:false ();
  let st17 = List.hd_exn (mem t 17 1) in
  (* thread 0 again (program and pages still loaded): mid-word at reset *)
  slots t [ 0; -1; -1; -1; 1; -1; -1; -1 ];
  push t 1 [ 0x55; 0xa3 ];
  start t 0 0;
  run t 500;
  let busy = (value t.o.uio_oe lsr 2) land 1 in
  let before = time_base t in
  reset t;
  let restarted = time_base t < before in
  let oe = value t.o.uio_oe in
  Stdio.printf
    "before reset: port 2 driving %d; after: uio_oe %02x, status t0 %02x t1 %02x, time base restarted %b, word 17 %02x (was %02x)\n"
    busy
    oe
    (status t 0)
    (status t 1)
    restarted
    (List.hd_exn (mem t 17 1))
    st17;
  set_tb_off t;
  uart_loopback ~t ~imm:false ();
  [%expect {|
    tx pin exact, cycles T-100..T+849
    tx oe exact, cycles T-100..T+849
    tx edges from T: +0 +16 +32 +48 +64 +80 +96 +112 +128 +144 +160 +176 +208 +256 +272 +288 +320 +464 +480 +496 +640 +688 +752 +784
    received 5: 02aa 0346 0200 03fe 0278 (sent 02aa 0346 0200 03fe 0278)
    status tx 10 rx 50
    before reset: port 2 driving 1; after: uio_oe 00, status t0 00 t1 00, time base restarted true, word 17 10 (was 10)
    tx pin exact, cycles T-100..T+849
    tx oe exact, cycles T-100..T+849
    tx edges from T: +0 +16 +32 +48 +64 +80 +96 +112 +128 +144 +160 +176 +208 +256 +272 +288 +320 +464 +480 +496 +640 +688 +752 +784
    received 5: 02aa 0346 0200 03fe 0278 (sent 02aa 0346 0200 03fe 0278)
    status tx 10 rx 50
    |}]
;;

(* the same, every port configured by PCFGI (immediates) *)
let%expect_test "UART loopback, ports configured by PCFGI" =
  uart_loopback ~imm:true ();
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
        ; out ~f:(fl ~tx:true ()) 4 2 16
        ; subi 5 5 1
        ; bnz "loop"
        ; pop 2 0
        ; out ~f:(fl ~tx:true ~last:true ()) 4 2 16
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
  (* net 0 = cond entry 0 = pin 15 (ui0, the clock), a plain copy; port
     16 (ui1) is clocked by it *)
  write t (H.cond_addr 0 0) (le16 15);
  write t (H.cond_addr 0 1) (le16 (Js_asic.Cond.lut (fun ~a ~a':_ ~b:_ ~b':_ -> a)));
  let prog =
    port_cfg 16 ~mode:[ P.m_ck; P.m_erise ] ~a:0 ~b:1
    @ A.
        [ ldi 5 3
        ; out ~f:(fl ~keep:true ~rep:true ()) 16 0 8
        ; label "next"
        ; in_ ~al:B.Msb 3 16 8 (* SPI is MSB first *)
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

(* A shared clock pin (bchip's pin driver 1 + j / 3): uio1 and uio2 are
   two lines' data ports, each with clock out (x1 co, cpha 0), on clock
   nets 0 and 1; uio0's driver merges them. One thread sends a 4-bit word
   on uio1 at T, then on uio2, then on uio1 again, back to back (each
   word's T the previous one's end): at each hand-over the old port's
   clock returns to cpol in the same cycle the new one's bit starts, so
   the pin must show one clock of 12 cycles with no extra edge or pulse.
   uio3 and uio4 show the two clock nets alone (drivers 4, 5). Driver 3
   (all four nets, nets 2 and 3 repeating port 2) gives the same, and so
   does an open-drain clock (cod: the enable carries it). Before the third
   word the thread waits for uio1 to be idle (a PCFG): AT is for an idle
   port. *)
let shared_clock ?(cod = false) ~cpol ~drv () =
  let t = create () in
  let a = 4
  and b = 4
  and n = 4 in
  let w = n * (a + b) in
  write t (H.cknet_addr 0) [ 1; 2; 2; 2 ];
  write t (H.pindrv_addr 0) [ drv; 0; 0; 4; 5 ];
  let cfg pt =
    [ A.pcfgi pt P.r_a a
    ; A.pcfgi pt P.r_b b
    ; A.pcfgi pt P.r_mode (mode_bits [ P.m_idle_drv ])
    ; A.pcfgi ~sub:P.x_ck pt 3 (1 lor (cpol lsl 1) lor if cod then 8 else 0) (* co, cpol, cod *)
    ; A.pabort pt
    ]
  in
  let prog =
    cfg 1
    @ cfg 2
    @ A.
        [ ldi 2 0b1011
        ; ldi 3 0b0110
        ; time 0
        ; addi 0 0 200
        ; st 0 0
        ; sett 0
        ; at 1
        ; out ~f:(fl ~tx:true ~last:true ()) 1 2 n
        ; addi 0 0 w
        ; sett 0
        ; at 2
        ; out ~f:(fl ~tx:true ~last:true ()) 2 3 n
        ; pcfgi 1 P.r_a a (* blocks while busy: AT is for an idle port *)
        ; addi 0 0 w
        ; sett 0
        ; at 1
        ; out ~f:(fl ~tx:true ~last:true ()) 1 3 n
        ; done_
        ]
  in
  load t ~org:0 prog;
  page t 0 1;
  slots t [ 0; 0; 0; 0; 0; 0; 0; 0 ] (* every port op written well before its T *);
  start t 0 0;
  ignore (wait_done t 0 : int);
  run t 200;
  let c_t = cycle_of t (List.hd_exn (mem t 16 1)) in
  (* the clock: cpol, then per bit a cycles cpol and b cycles ~cpol, for 3
     words back to back from T *)
  let ck ~words c =
    let d = c - c_t in
    let wk = if d < 0 then -1 else d / w in
    if d < 0 || not (List.mem words wk ~equal:Int.equal) then cpol else if d % (a + b) < a then cpol else 1 - cpol
  in
  let lo = c_t - 60
  and hi = c_t + (3 * w) + 60 in
  if cod
  then (
    (* open drain: low while driven, released (oe 0) for high *)
    check_pin t ~name:"shared clock uio0 (oe)" ~what:oe_at ~bit:0 ~c0:c_t ~lo ~hi (fun c -> 1 - ck ~words:[ 0; 1; 2 ] c);
    check_pin t ~name:"uio0 level" ~bit:0 ~c0:c_t ~lo ~hi (fun _ -> 0))
  else (
    check_pin t ~name:"shared clock uio0" ~bit:0 ~c0:c_t ~lo ~hi (ck ~words:[ 0; 1; 2 ]);
    check_pin t ~name:"uio0 oe" ~what:oe_at ~bit:0 ~c0:c_t ~lo ~hi (fun _ -> 1));
  let what = if cod then fun t ~bit c -> 1 - oe_at t ~bit c else pin_at in
  check_pin t ~what ~name:"net 0 alone (uio3)" ~bit:3 ~c0:c_t ~lo ~hi (ck ~words:[ 0; 2 ]);
  check_pin t ~what ~name:"net 1 alone (uio4)" ~bit:4 ~c0:c_t ~lo ~hi (ck ~words:[ 1 ]);
  if not cod then Stdio.printf "uio0 edges from T: %s\n" (edges t ~bit:0 ~c0:c_t ~lo ~hi)
;;

let%expect_test "shared clock pin: two ports clock uio0 in turn, back to back" =
  List.iter [ 0, 1; 1, 1; 0, 3; 1, 3 ] ~f:(fun (cpol, drv) ->
    Stdio.printf "cpol %d, driver %d\n" cpol drv;
    shared_clock ~cpol ~drv ());
  Stdio.printf "open-drain clock (cod), cpol 1, driver 1\n";
  shared_clock ~cod:true ~cpol:1 ~drv:1 ();
  [%expect {|
    cpol 0, driver 1
    shared clock uio0 exact, cycles T-60..T+155
    uio0 oe exact, cycles T-60..T+155
    net 0 alone (uio3) exact, cycles T-60..T+155
    net 1 alone (uio4) exact, cycles T-60..T+155
    uio0 edges from T: +4 +8 +12 +16 +20 +24 +28 +32 +36 +40 +44 +48 +52 +56 +60 +64 +68 +72 +76 +80 +84 +88 +92 +96
    cpol 1, driver 1
    shared clock uio0 exact, cycles T-60..T+155
    uio0 oe exact, cycles T-60..T+155
    net 0 alone (uio3) exact, cycles T-60..T+155
    net 1 alone (uio4) exact, cycles T-60..T+155
    uio0 edges from T: +4 +8 +12 +16 +20 +24 +28 +32 +36 +40 +44 +48 +52 +56 +60 +64 +68 +72 +76 +80 +84 +88 +92 +96
    cpol 0, driver 3
    shared clock uio0 exact, cycles T-60..T+155
    uio0 oe exact, cycles T-60..T+155
    net 0 alone (uio3) exact, cycles T-60..T+155
    net 1 alone (uio4) exact, cycles T-60..T+155
    uio0 edges from T: +4 +8 +12 +16 +20 +24 +28 +32 +36 +40 +44 +48 +52 +56 +60 +64 +68 +72 +76 +80 +84 +88 +92 +96
    cpol 1, driver 3
    shared clock uio0 exact, cycles T-60..T+155
    uio0 oe exact, cycles T-60..T+155
    net 0 alone (uio3) exact, cycles T-60..T+155
    net 1 alone (uio4) exact, cycles T-60..T+155
    uio0 edges from T: +4 +8 +12 +16 +20 +24 +28 +32 +36 +40 +44 +48 +52 +56 +60 +64 +68 +72 +76 +80 +84 +88 +92 +96
    open-drain clock (cod), cpol 1, driver 1
    shared clock uio0 (oe) exact, cycles T-60..T+155
    uio0 level exact, cycles T-60..T+155
    net 0 alone (uio3) exact, cycles T-60..T+155
    net 1 alone (uio4) exact, cycles T-60..T+155
    |}]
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
          ; out ~f:(fl ~tx:true ~keep:true ()) 5 2 2
          ; out ~f:(fl ~tx:true ~keep:true ~last:true ()) 5 3 2
          ; done_
          ]
    in
    let take = A.[ label "l"; in_ ~al:B.Raw 4 5 16; shri 4 4 14; push 0 4; b "l" ] in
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
      ; wait B.src_t
      ; time 2
      ; sub 2 2 1
      ; st 2 0
      ; addi 1 2 0 (* r1 = late *)
      ; time 0
      ; addi 0 0 300
      ; sett 0
      ; on 1 B.src_t "handler"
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

(* TIME in X is two clocks after its slot. *)
let%expect_test "issue timing follows the slot rule for any table" =
  let tables =
    [ [ 0 ]; [ 0; 1 ]; [ 0; 2 ]; [ 0; 4 ]; [ 0; 3; 5 ]; [ 1; 2; 3 ]; List.init 8 ~f:Fn.id; [ 7 ] ]
  in
  List.iter tables ~f:(fun owned ->
    let t = create () in
    let prog =
      A.([ time 6 ] @ List.init 12 ~f:(fun _ -> nop) @ [ time 7; st 6 0; st 7 1; done_ ])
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
        else if c - last >= 1 && List.mem owned (c % 8) ~equal:Int.equal
        then next (c + 1) c (n - 1)
        else next (c + 1) last n
      in
      let model = next (c0 + 1) c0 13 - c0 in
      [%test_result: int] ((t7 - t6) land 0xffff) ~expect:model
    | _ -> assert false);
  [%expect {| |}]
;;


(* ------------------------------------------------------------------ *)
(* The issue rule, instruction by instruction (docs/barrel-rtl.md "Slots
   and hazards"), modelled here from the ISA's meaning of each op, not
   from barrel.ml's Hz. A probe records every instruction that reaches X
   (its thread, PC, cycle); the model predicts each issue (F = X - 2) from
   the ones before and the thread's slots:
     the next owned slot >= the previous issue + 1 and >= issue(j) +
     sep(j, i) for each older j: 3 after a control op; a read of a word j
     writes: 2 if j's result is late (LD, LDX, POP, CRC) else 1; a port
     user after a port op: 2. *)

type fact =
  { src : int list
  ; dst : int list
  ; late : bool
  ; port_op : bool
  ; port_user : bool
  ; ctrl : bool
  }

let fact ?(src = []) ?(dst = []) ?(late = false) ?(port_op = false) ?(port_user = false) ?(ctrl = false) () =
  { src; dst; late; port_op; port_user; ctrl }
;;

let sep (j : fact) (i : fact) =
  let raw = List.exists i.src ~f:(fun r -> List.mem j.dst r ~equal:Int.equal) in
  List.reduce_exn
    ~f:Int.max
    [ 1
    ; (if j.ctrl then 3 else 1)
    ; (if raw then if j.late then 2 else 1 else 1)
    ; (if j.port_op && i.port_user then 2 else 1)
    ]
;;

(* issues predicted for a thread's executed facts, from the first issue;
   slot numbers: cycle c is slot c mod 8 *)
let predict ~owned (seq : fact list) first =
  let own c = List.mem owned (c % 8) ~equal:Int.equal in
  let rec slot c = if own c then c else slot (c + 1) in
  let a = Array.of_list seq in
  let iss = Array.create ~len:(Array.length a) first in
  for i = 1 to Array.length a - 1 do
    let lower =
      let m = ref (iss.(i - 1) + 1) in
      for j = Int.max 0 (i - 3) to i - 1 do
        m := Int.max !m (iss.(j) + sep a.(j) a.(i))
      done;
      !m
    in
    iss.(i) <- slot lower
  done;
  Array.to_list iss
;;

(* record (thread, pc, F slot-cycle) of every instruction X takes; the
   F cycle is counted so that its value mod 8 is its slot *)
let probe_x t =
  let reg n = Option.value_exn (Cyclesim.lookup_reg_by_name t.sim n) in
  let vx = reg "sched_vx"
  and tid = reg "sched_tidx"
  and pcx = reg "pcx"
  and slot = reg "slot_ctr" in
  let v r = Bits.to_int (Cyclesim.Reg.to_bits r) in
  let log = ref [] in
  t.probe
  <- (fun () ->
       (* the registers now hold the next cycle's state *)
       let c = t.cycles + 1 in
       let phase = (v slot - c) % 8 in
       if v vx = 1 then log := (v tid, v pcx, c - 2 + phase) :: !log);
  fun () -> List.rev !log
;;

(* a random op over r0..r6 (r7: the loop counter); [lbl]: a forward label *)
let rand_op rng ~lbl =
  let n k = Random.State.int rng k in
  let r () = n 7 in
  match n 21 with
  | 0 | 1 ->
    let d = r ()
    and a = r ()
    and b = r () in
    let op = List.nth_exn B.[ ADD; ADDC; SUB; SUBC; AND; OR; XOR; ANDN; SHL; SHR; SAR; SEL ] (n 12) in
    A.alu op d a b, fact ~src:[ a; b ] ~dst:[ d ] ()
  | 2 ->
    let d = r ()
    and a = r () in
    A.addi d a (n 0x10000), fact ~src:[ a ] ~dst:[ d ] ()
  | 3 ->
    let d = r () in
    A.ldi d (n 0x10000), fact ~dst:[ d ] ()
  | 4 ->
    let d = r ()
    and b = r () in
    A.mov d b, fact ~src:[ b ] ~dst:[ d ] ()
  | 5 | 6 ->
    let d = r () in
    A.ld d (n 16), fact ~dst:[ d ] ~late:true ()
  | 7 ->
    let d = r () in
    A.st d (7 + n 9), fact ~src:[ d ] ()
  | 8 | 9 ->
    let p = 2 * n 3
    and b = r () in
    let wide = n 2 = 0 in
    let acc = if wide then [ p; p + 1 ] else [ p ] in
    ( A.crc ~n:(1 + n 8) ~lsb:(n 2 = 0) ~hi:(n 2 = 0) ~poly:(n 4) ~wide p b
    , fact ~src:(b :: acc) ~dst:acc ~late:true () )
  | 10 ->
    let d = r ()
    and a = r () in
    A.ext d a ~pos:(n 16) ~len:(1 + n 16), fact ~src:[ a ] ~dst:[ d ] ()
  | 11 ->
    let d = r ()
    and b = r () in
    A.ins d b ~pos:(n 16) ~len:(1 + n 16), fact ~src:[ d; b ] ~dst:[ d ] ()
  | 12 ->
    let d = r ()
    and a = r () in
    A.brev d a (1 + n 16), fact ~src:[ a ] ~dst:[ d ] ()
  | 13 ->
    let a = r ()
    and b = r () in
    A.cmp a b, fact ~src:[ a; b ] ()
  | 14 ->
    let a = r () in
    (if n 2 = 0 then A.beqi else A.bnei) a (n 4) lbl, fact ~src:[ a ] ~ctrl:true ()
  | 15 -> A.b ~cc:(B.cc_of (n 8)) lbl, fact ~ctrl:true ()
  | 16 -> A.nop, fact ()
  | 17 -> A.chk (n 8), fact ~port_user:true ()
  | 18 ->
    let d = r () in
    A.pstat d (n 20), fact ~dst:[ d ] ~port_op:true ~port_user:true ()
  | 19 ->
    (* r7 (0..4) + 0x300..: words no thread writes *)
    let d = r () in
    A.ldx d 7 (0x300 + n 0xf0), fact ~src:[ 7 ] ~dst:[ d ] ~late:true ()
  | _ -> A.addt (n 0x10000), fact ~ctrl:true ()
;;

(* a program at [org]: random ops with forward branches and one counted
   loop, then r0..r6 stored at offsets 0..6 of the page, DONE; and the
   facts by PC *)
let rand_prog rng ~org ~len =
  let lab k = Printf.sprintf "o%d_%d" org k in
  let body =
    List.init len ~f:(fun k -> k, rand_op rng ~lbl:(lab (Int.min len (k + 1 + Random.State.int rng 4))))
  in
  let lp = Random.State.int rng len in
  let lend = lp + Int.min 5 (len - 1 - lp) in
  let items =
    (A.ldi 7 (2 + Random.State.int rng 3), fact ~dst:[ 7 ] ())
    :: List.concat_map body ~f:(fun (k, (it, f)) ->
      let head = [ A.label (lab k), fact () ] in
      let tail =
        if k = lend
        then
          [ A.subi 7 7 1, fact ~src:[ 7 ] ~dst:[ 7 ] (); A.bnei 7 0 (lab lp), fact ~src:[ 7 ] ~ctrl:true () ]
        else []
      in
      head @ [ it, f ] @ tail)
    @ [ A.label (lab len), fact () ]
    @ List.init 7 ~f:(fun k -> A.st k k, fact ~src:[ k ] ())
    @ [ A.done_, fact ~ctrl:true () ]
  in
  let facts = Hashtbl.create (module Int) in
  ignore
    (List.fold items ~init:org ~f:(fun pc (it, f) ->
       match it with
       | A.Label _ -> pc
       | A.I _ ->
         Hashtbl.set facts ~key:pc ~data:f;
         pc + 1)
     : int);
  List.map items ~f:fst, facts
;;

(* 1..4 threads with random programs and a random slot table: the pages
   afterwards and every issue against [predict] *)
let scenario seed =
  let rng = Random.State.make [| seed |] in
  let k = 1 + Random.State.int rng 4 in
  let t = create () in
  let get = probe_x t in
  let table =
    let tb = Array.init 8 ~f:(fun _ -> if Random.State.int rng 4 = 0 then -1 else Random.State.int rng k) in
    for th = 0 to k - 1 do
      if not (Array.mem tb th ~equal:Int.equal) then tb.(Random.State.int rng 8) <- th
    done;
    for th = 0 to k - 1 do
      if not (Array.mem tb th ~equal:Int.equal) then tb.(th) <- th
    done;
    Array.to_list tb
  in
  let facts =
    List.init k ~f:(fun th ->
      let prog, facts = rand_prog rng ~org:(0x80 * th) ~len:(20 + Random.State.int rng 30) in
      load t ~org:(0x80 * th) prog;
      page t th (th + 1);
      facts)
  in
  slots t table;
  List.iter (List.init k ~f:Fn.id) ~f:(fun th -> start t th (0x80 * th));
  List.iter (List.init k ~f:Fn.id) ~f:(fun th -> ignore (wait_done t th : int));
  let log = get () in
  let bad = ref 0
  and n = ref 0 in
  List.iteri facts ~f:(fun th facts ->
    let mine = List.filter log ~f:(fun (tid, _, _) -> tid = th) in
    let owned = List.filter_mapi table ~f:(fun s e -> if e = th then Some s else None) in
    let seq = List.map mine ~f:(fun (_, pc, _) -> Hashtbl.find_exn facts pc) in
    let got = List.map mine ~f:(fun (_, _, c) -> c) in
    let want = predict ~owned seq (List.hd_exn got) in
    n := !n + List.length got;
    List.iter2_exn got want ~f:(fun g w -> if g <> w then Int.incr bad));
  let pages = List.init k ~f:(fun th -> mem t (16 * (th + 1)) 16) in
  k, !n, !bad, pages
;;

let%expect_test "random programs: the same results; every issue as the rule" =
  let issues = ref 0 in
  let seeds = Option.value_map (Stdlib.Sys.getenv_opt "BARREL_SEEDS") ~default:12 ~f:Int.of_string in
  for seed = 1 to seeds do
    let k, n, bad, pages = scenario seed in
    issues := !issues + n;
    if bad > 0 then Stdio.printf "seed %d: %d of %d issues off the rule\n" seed bad n;
    Stdio.printf "seed %2d: %d threads, pages %s\n" seed k (Stdlib.Digest.to_hex (Stdlib.Digest.string (hex (List.concat pages))))
  done;
  [%test_pred: int] (fun n -> n > 1000) !issues;
  [%expect {|
    seed  1: 3 threads, pages 8bab1a5a0a318cd5eb2cf30a7b50213b
    seed  2: 2 threads, pages 07965b3a3e04cb4765e917acb51206b1
    seed  3: 4 threads, pages 7fa187dfba58166325c93670a4ced86e
    seed  4: 1 threads, pages 29f68268b704c50c0cdb20c7cac87504
    seed  5: 4 threads, pages 60b48e179c8cea138105e944e0084401
    seed  6: 1 threads, pages 1a87bf6edec06958a98d994b5e49d5f1
    seed  7: 4 threads, pages bb5d0b0403784f4458f8e6928adde1ed
    seed  8: 1 threads, pages 5d1759c9913f6d9aad02587707f046a9
    seed  9: 1 threads, pages 278544fc2eb18dc99824793e1135e3f6
    seed 10: 4 threads, pages 8fa6c35b2f4cfe630133d44c25795f1e
    seed 11: 3 threads, pages 9fc86f98fd39161c4842c129772e9844
    seed 12: 3 threads, pages cdfcf646842168f31e88b5ba9d6bb054
    |}]
;;

(* the gaps between the issues of a thread's instructions (DONE left out) *)
let gaps ?(owned = List.init 8 ~f:Fn.id) prog =
  let t = create () in
  let get = probe_x t in
  load t ~org:0 (prog @ [ A.done_ ]);
  slots t (List.init 8 ~f:(fun s -> if List.mem owned s ~equal:Int.equal then 0 else -1));
  start t 0 0;
  ignore (wait_done t 0 : int);
  let cs = List.map (get ()) ~f:(fun (_, _, c) -> c) in
  let rec d = function
    | a :: (b :: _ as rest) -> (b - a) :: d rest
    | _ -> []
  in
  List.drop_last_exn (d cs)
;;

let%expect_test "8 slots: independent code issues every cycle; dependent code stalls exactly" =
  let check name prog want = [%test_result: int list] ~message:name (gaps prog) ~expect:want in
  let rep n x = List.init n ~f:(fun _ -> x) in
  check "independent LDI" (List.init 16 ~f:(fun k -> A.ldi (k % 8) k)) (rep 15 1);
  check "independent ALU" (List.init 12 ~f:(fun k -> A.addi (k % 4) (4 + (k % 4)) 1)) (rep 11 1);
  check "RAW chain" (rep 8 (A.add 1 1 1)) (rep 7 1);
  check "RAW over one" A.[ ldi 1 5; ldi 2 6; add 3 1 1 ] [ 1; 1 ];
  check "load use" A.[ ld 1 0; addi 2 1 1 ] [ 2 ];
  check "load to store" A.[ ld 1 0; st 1 1 ] [ 2 ];
  check "load over one" A.[ ld 1 0; nop; addi 2 1 1 ] [ 1; 1 ];
  check "CRC chain" A.[ crc 0 4; crc 0 4; crc 0 5 ] (rep 2 2);
  check "CRC pair half" A.[ crc ~wide:true 2 4; mov 5 3 ] [ 2 ];
  check "narrow CRC: rd alone" A.[ crc 2 4; mov 5 3 ] [ 1 ];
  (* PCFGI's reg field (25:24) and port (22:18) hold no register; OUTC's
     r field is its channel: no RAW on r6 / r7 / r0 *)
  check "PCFGI reads no register" A.[ ldi 6 1; ldi 7 1; ldi 4 1; pcfgi 16 3 0x55 ] [ 1; 1; 1 ];
  check "PCFG reads its register" A.[ ldi 3 1; pcfg 16 1 3 ] [ 1 ];
  (* an RX word's register is its hunt pattern under mode hs (Bisa 4):
     a RAW like a TX word's *)
  check "RX OUT reads its register" A.[ ldi 3 1; out ~f:B.rx_flags 16 3 8 ] [ 1 ];
  check "TX OUT reads its register" A.[ ldi 3 1; out 9 3 8 ] [ 1 ];
  check "branch untaken, taken" A.[ ldi 1 1; nop; nop; bnei 1 1 "x"; beqi 1 1 "x"; label "x"; nop ]
    [ 1; 1; 1; 3; 3 ];
  check "ADDT" A.[ addt 5; nop; nop ] [ 3; 1 ];
  check "port op, port user" A.[ pstat 1 3; pstat 2 3; nop; chk 0 ] [ 2; 1; 1 ];
  check "port op, other work" A.[ pstat 1 3; ldi 2 0; chk 0 ] [ 1; 1 ];
  [%expect {| |}]
;;

let%expect_test "fewer slots: each issue rounds up to the thread's next slot" =
  let g owned prog want = [%test_result: int list] (gaps ~owned prog) ~expect:want in
  g [ 0; 4 ] (List.init 6 ~f:(fun k -> A.ldi k k)) [ 4; 4; 4; 4; 4 ];
  g [ 0; 4 ] (List.init 6 ~f:(fun _ -> A.add 1 1 1)) [ 4; 4; 4; 4; 4 ];
  g [ 0; 1; 2 ] (List.init 7 ~f:(fun k -> A.ldi k k)) [ 1; 1; 6; 1; 1; 6 ];
  g [ 0; 1; 2 ] (List.init 4 ~f:(fun _ -> A.add 1 1 1)) [ 1; 1; 6 ];
  [%expect {| |}]

(* ---------------- ISA A rev 2 (bisa.ml): encoding and new ops ---------------- *)

(* every op form survives encode_a / decode_a *)
let%expect_test "Bisa encode_a / decode_a round trip, every op form" =
  let f = { B.tx = true; keep = false; last = true; rep = false; seg = true; mon = false; arb = true } in
  let ops =
    List.concat_map B.alu_ops ~f:(fun g ->
      [ B.Alu { f = g; rd = 3; ra = 5; b = B.R 6; aux = 0x9a }; B.Alu { f = g; rd = 7; ra = 1; b = B.I 0xbeef; aux = (if B.takes_aux g then 0xbeef else 0) } ])
    @ B.
        [ Nop
        ; Ldi { rd = 2; imm = 0xffff }
        ; Crc { rd = 4; rb = 1; n = 5; lsb = true; hi = true; poly = 3; wide = true }
        ; Crc { rd = 3; rb = 7; n = 8; lsb = false; hi = false; poly = 1; wide = false }
        ; Ld { rd = 1; off = 1000 }
        ; St { rd = 2; off = 7 }
        ; Ldx { rd = 3; ra = 4; off = 12 }
        ; Stx { rd = 5; ra = 6; off = 0x3ff }
        ; Push { ch = 7; rd = 1; pair = true }
        ; Pop { rd = 2; ch = 3; pair = false; nowait = true }
        ; Pop { rd = 2; ch = 3; pair = true; nowait = false }
        ; Chk { ch = 5 }
        ; Out { p = 19; r = 3; n = N 16; f; msb = true }
        ; Out { p = 0; r = 7; n = Nr 6; f = no_flags; msb = false }
        ; At { p = 12 }
        ; In { r = 1; p = 8; n = N 1; al = Lsb }
        ; In { r = 1; p = 8; n = Nr 2; al = Msb }
        ; In { r = 1; p = 8; n = N 9; al = Raw }
        ; Drv { p = 3; level = 2 }
        ; Pcfg { p = 4; reg = 3; sub = 0x55; b = R 6 }
        ; Pcfg { p = 4; reg = 3; sub = 1; b = I 0xbeef }
        ; Pcfg { p = 19; reg = 1; sub = 0; b = I 7 }
        ; Pstat { r = 5; p = 18 }
        ; Pabort { p = 9 }
        ; Outc { p = 2; ch = 6; n = 12; f; msb = true }
        ; Inc { ch = 1; p = 17; n = 3; al = Msb }
        ; Time { rd = 4 }
        ; Sett { ra = 3 }
        ; Addt { b = R 5; base = 1 }
        ; Addt { b = I 1234; base = 0 }
        ; Rdp { rd = 2; p = 15 }
        ; Evt { rd = 1; src = 127 }
        ; Pcfg { p = 24; reg = 0; sub = 0; b = R 2 }
        ; Pcfg { p = 31; reg = 9; sub = 0; b = R 7 }
        ; Pcfg { p = 27; reg = 3; sub = 0; b = I 0x0fff }
        ; Pcfg { p = 24; reg = 7; sub = 0; b = I 0x0102 }
        ; Pcfg { p = 25; reg = 8; sub = 0; b = I 0xabcd }
        ; Pstat { r = 3; p = 29 }
        ; Pabort { p = 30 }
        ; Cin { r = 6; k = 2; cnt = false }
        ; Cin { r = 1; k = 7; cnt = true }
        ; Wait { src0 = src_fired 5; src1 = src_level 2; target = 3 }
        ; On { entry = 1; src = src_fired 0; target = 2 }
        ; B { cc = NP; target = 4095 }
        ; B { cc = Always; target = 1 }
        ; Bi { kind = Bltu; ra = 3; imm = 200; target = 77 }
        ; Bi { kind = Beq; ra = 0; imm = 0; target = 0 }
        ; Bi { kind = Bne; ra = 7; imm = 255; target = 9 }
        ; Dbnz { ra = 6; target = 300 }
        ; Jmp { target = 5 }
        ; Call { target = 6 }
        ; Ret
        ; Done
        ; Fail { e = 0xa5 }
        ; Wait { src0 = src_t; src1 = src_none; target = 0 }
        ; Wait { src0 = src_port 3 1; src1 = src_chan 2 1; target = 999 }
        ; On { entry = 3; src = src_pin_low 4; target = 42 }
        ; Off { mask = 9 }
        ]
  in
  let bad = List.filter ops ~f:(fun o -> not (Poly.equal (B.decode_a (B.encode_a o)) o)) in
  Stdio.printf "%d forms, %d bad\n" (List.length ops) (List.length bad);
  List.iter bad ~f:(fun o -> Stdio.printf "  %s -> %s\n" (B.show o) (B.show (B.decode_a (B.encode_a o))));
  [%expect {| 100 forms, 0 bad |}]
;;

let rows l =
  List.iteri (List.chunks_of l ~length:8) ~f:(fun k r -> Stdio.printf "%2d: %s\n" (8 * k) (hex r))
;;

(* run [prog] on thread 0 (one slot) and dump [n] words of page 0 *)
let run_prog ?(setup = fun _ -> ()) prog n =
  let t = create () in
  setup t;
  load t ~org:0 prog;
  slots t [ 0; -1; -1; -1; -1; -1; -1; -1 ];
  start t 0 0;
  ignore (wait_done t 0 : int);
  t, mem t 0 n
;;

let%expect_test "ALU: shift carry, borrow, PAR, SEL, SET, chains, EXT INS BREV TST, EVT" =
  let prog =
    A.
      [ ldi 0 0x8001
      ; shli 1 0 1 (* 0002, C = 1 *)
      ; set B.C 2
      ; alui B.SHR 3 0 4 (* 0800, C = bit 3 = 0 *)
      ; set B.C 4
      ; alui B.SAR 5 0 1 (* c000, C = 1 *)
      ; set B.C 6
      ; st 1 0; st 2 1; st 3 2; st 4 3; st 5 4; st 6 5
      ; shli 1 0 0 (* by 0: 8001, C = 0, N = 1 *)
      ; set B.C 2
      ; set B.N 3
      ; ldi 4 3
      ; alu B.SHL 5 0 4 (* by r4 = 3: 0008 *)
      ; st 1 6; st 2 7; st 3 8; st 5 9
      ; ldi 1 1
      ; ldi 2 2
      ; sub 3 1 2 (* ffff, C = borrow = 1, N = 1, Z = 0 *)
      ; set B.C 4
      ; set B.N 5
      ; set B.Z 6
      ; sub 7 2 1 (* 1, C = 0 *)
      ; set B.C 0
      ; st 3 10; st 4 11; st 5 12; st 6 13; st 7 14; st 0 15
      ; ldi 0 0x8001
      ; par 1 0 (* 0, Z = 1 *)
      ; set B.Z 2
      ; ldi 3 7
      ; par 4 3 (* 1, Z = 0 *)
      ; set B.Z 5
      ; st 1 16; st 2 17; st 4 18; st 5 19
      ; ldi 0 0x1111
      ; ldi 1 0x2222
      ; cmpi 0 0x1111 (* Z = 1, C = 0 *)
      ; sel 2 0 1
      ; sel ~on_c:true 3 0 1
      ; cmpi 0 0x2000 (* Z = 0, C = 1 *)
      ; sel 4 0 1
      ; sel ~on_c:true 5 0 1
      ; st 2 20; st 3 21; st 4 22; st 5 23
      ; ldi 0 0xffff
      ; ldi 1 1
      ; ldi 2 1
      ; ldi 3 0
      ; add 0 0 2 (* 0, C = 1, Z = 1 *)
      ; alu B.ADDC 1 1 3 (* 2, Z = 1 & 0 *)
      ; set B.Z 4
      ; cmp 0 0
      ; alu B.CMPC 0 1 1 (* Z = 1 & 1 *)
      ; set B.Z 5
      ; ldi 6 0
      ; cmp 6 6
      ; alu B.CMPC 0 1 6 (* Z = 1 & 0 *)
      ; set B.Z 7
      ; st 0 24; st 1 25; st 4 26; st 5 27; st 7 28
      ; ldi 0 0
      ; ldi 1 1
      ; ldi 2 1
      ; ldi 3 0
      ; sub 0 0 2 (* ffff, borrow *)
      ; alu B.SUBC 1 1 3 (* 1 - 0 - 1 = 0 *)
      ; st 0 29; st 1 30
      ; ldi 0 0xabcd
      ; ext 1 0 ~pos:4 ~len:8 (* bc *)
      ; ldi 2 0xffff
      ; ldi 3 0
      ; ins 2 3 ~pos:4 ~len:4 (* ff0f *)
      ; ldi 3 5
      ; ins 0 3 ~pos:12 ~len:4 (* 5bcd *)
      ; brev 4 1 8 (* 3d *)
      ; alui B.TST 0 1 3 (* bc & 3 = 0: Z *)
      ; set B.Z 5
      ; ldi 6 0
      ; ins 6 3 ~pos:14 ~len:4 (* 4000 *)
      ; st 1 31; st 2 32; st 0 33; st 4 34; st 5 35; st 6 36
      ; evt 0 B.src_always
      ; evt 1 B.src_none
      ; mov 2 0
      ; st 0 37; st 1 38; st 2 39
      ; done_
      ]
  in
  let _, m = run_prog prog 40 in
  rows m;
  [%expect {|
     0: 0002 0001 0800 0000 c000 0001 8001 0000
     8: 0001 0008 ffff 0001 0001 0000 0001 0000
    16: 0000 0001 0001 0000 1111 2222 2222 1111
    24: 0000 0002 0000 0001 0000 ffff 0000 00bc
    32: ff0f 5bcd 003d 0001 4000 0001 0000 0001
    |}]
;;

let%expect_test "DBNZ loop, WAIT target, ADDT now, POP nowait, RDP" =
  let prog =
    A.
      [ ldi 0 5
      ; ldi 1 0
      ; label "loop"
      ; addi 1 1 3
      ; dbnz 0 "loop"
      ; st 1 0 (* 15 *)
      ; st 0 1 (* 0 *)
      ; ldi 2 0
      ; wait ~src1:B.src_always ~l:"jumped" B.src_none
      ; ldi 2 0xbad
      ; label "jumped"
      ; wait ~src1:B.src_always ~l:"bad" B.src_always (* src0: go on *)
      ; addi 2 2 1
      ; st 2 2 (* 1 *)
      ; time 1
      ; addt ~now:true 200
      ; wait B.src_t
      ; time 2
      ; sub 3 2 1
      ; st 3 3 (* 8 + 200 + 8 *)
      ; pop ~nowait:true 4 0 (* the host's word, P = 0 *)
      ; set B.P 5
      ; pop ~nowait:true 6 0 (* empty: 0, P = 1 *)
      ; set B.P 7
      ; st 4 4; st 5 5; st 6 6; st 7 7
      ; rdp 0 15 (* ui0 *)
      ; rdp 1 16 (* ui1 *)
      ; st 0 8; st 1 9
      ; done_
      ; label "bad"
      ; fail 1
      ]
  in
  let setup t =
    chan t 0 ~base:0x100 ~size:4;
    push t 0 [ 0x1234 ];
    t.ext_ui <- (fun _ -> 0b01)
  in
  let _, m = run_prog ~setup prog 10 in
  rows m;
  [%expect {|
     0: 000f 0000 0001 00d8 1234 0000 0000 0001
     8: 0001 0000
    |}]
;;

let%expect_test "CRC narrow / wide, msb / lsb: check values of 123456789" =
  let t = create () in
  (* poly entries, MSB-aligned: 0 CRC-32, 1 CCITT, 2 CRC-16 (ARC) *)
  write t (H.poly_addr 0) (le32 0x04C11DB7 @ le32 0x10210000 @ le32 0x80050000);
  let msg = List.map (String.to_list "123456789") ~f:Char.to_int in
  let run init per fin = A.(init @ List.concat_map msg ~f:(fun c -> ldi 7 c :: per) @ fin @ [ done_ ]) in
  (* CRC-32/BZIP2: wide, msb, init and xorout ffffffff *)
  let bzip2 =
    run A.[ ldi 0 0xffff; ldi 1 0xffff ] A.[ crc ~wide:true ~poly:0 0 7 ] A.[ xori 0 0 0xffff; xori 1 1 0xffff; st 0 0; st 1 1 ]
  in
  (* CRC-16/ARC: narrow, lsb (reflected), init 0 *)
  let arc = run A.[ ldi 3 0 ] A.[ crc ~lsb:true ~poly:2 3 7 ] A.[ st 3 2 ] in
  (* CRC-16/XMODEM in 3 + 5 bits of the high byte: narrow, msb, init 0 *)
  let xmodem =
    run A.[ ldi 5 0 ] A.[ shli 7 7 8; crc ~n:3 ~hi:true ~poly:1 5 7; shli 7 7 3; crc ~n:5 ~hi:true ~poly:1 5 7 ] A.[ st 5 3 ]
  in
  load t ~org:0 bzip2;
  load t ~org:0x80 arc;
  load t ~org:0x100 xmodem;
  slots t [ 0; 1; 2; -1; 0; 1; 2; -1 ];
  start t 0 0;
  start t 1 0x80;
  start t 2 0x100;
  List.iter [ 0; 1; 2 ] ~f:(fun k -> ignore (wait_done t k : int));
  (match mem t 0 4 with
   | [ lo; hi; a; x ] -> Stdio.printf "bzip2 %04x%04x arc %04x xmodem %04x\n" hi lo a x
   | _ -> assert false);
  [%expect {| bzip2 fc891918 arc bb3d xmodem 31c3 |}]
;;

(* uio5 loops back to itself (TX with readback: a keep word returns the
   bits read; the read point a = 4 is past the pad synchroniser). OUTC sends channel 1's words, INC puts the read-back words
   into channel 0; then OUT / IN with n from a register; alignments. *)
let%expect_test "OUTC / INC round trip through a channel and a port; IN lsb / msb / raw, OUT msb, nr" =
  let t = create () in
  t.loop <- (fun out oe -> out land oe lor (lnot oe land 0xff));
  chan t 0 ~base:0x100 ~size:32;
  chan t 1 ~base:0x140 ~size:32;
  let words = [ 0xa5; 0x13; 0xf0 ] in
  let rb = fl ~tx:true ~keep:true () in
  let pass k (msb, al) =
    let l = "l" ^ Int.to_string k in
    A.[ ldi 5 3; label l; outc ~f:rb ~msb 5 1 8; inc ~al 0 5 8; dbnz 5 l ]
  in
  let prog =
    port_cfg 5 ~mode:[ P.m_idle_lvl; P.m_idle_drv ] ~a:4 ~b:4
    @ List.concat_mapi [ false, B.Lsb; true, B.Lsb; false, B.Msb; true, B.Msb ] ~f:pass
    @ A.
        [ ldi 6 6
        ; ldi 2 0x2c
        ; out ~f:rb ~msb:true ~nr:6 5 2 0
        ; in_ ~nr:6 3 5 0 (* lsb: 101100 sent MSB first, read LSB first: 001101 *)
        ; out ~f:rb ~nr:6 5 2 0
        ; in_ ~al:B.Msb ~nr:6 4 5 0 (* 101100 reversed *)
        ; out ~f:rb 5 2 6
        ; in_ ~al:B.Raw 6 5 6 (* q[15:10] *)
        ; push 0 3
        ; push 0 4
        ; push 0 6
        ; done_
        ]
  in
  load t ~org:0 prog;
  slots t [ 0; -1; -1; -1; 0; -1; -1; -1 ];
  push t 1 (List.concat (List.init 4 ~f:(fun _ -> words)));
  start t 0 0;
  ignore (wait_done t 0 : int);
  let k = count t 0 in
  let got = pop t 0 k in
  rows got;
  Stdio.printf "left in ch1: %d\n" (count t 1);
  [%expect {|
     0: 00a5 0013 00f0 00a5 00c8 000f 00a5 00c8
     8: 000f 00a5 0013 00f0 000d 000d b000
    left in ch1: 0
    |}]
;;

(* the replay test with OUTC: the refused item's popped word is kept (the
   stash) and sent by the replayed OUTC, nothing lost or duplicated *)
let%expect_test "OUTC refused in W replays from the stash (no lost word)" =
  List.iter [ 4; 5; 6 ] ~f:(fun a ->
    let t = create () in
    chan t 0 ~base:0x100 ~size:16;
    chan t 1 ~base:0x140 ~size:16;
    push t 1 [ 0b01; 0b10; 0b11 ];
    let replays = ref 0 in
    let node = Option.value_exn (Cyclesim.lookup_node_by_name t.sim "port_replay") in
    t.loop <- (fun out oe -> out land oe lor (lnot oe land 0xff));
    t.probe <- (fun () -> replays := !replays + Cyclesim.Node.to_int node);
    let send =
      port_cfg 5 ~mode:[ P.m_idle_lvl; P.m_idle_drv ] ~a ~b:5
      @ A.
          [ outc ~f:(fl ~tx:true ~keep:true ()) 5 1 2
          ; outc ~f:(fl ~tx:true ~keep:true ()) 5 1 2
          ; outc ~f:(fl ~tx:true ~keep:true ~last:true ()) 5 1 2
          ; done_
          ]
    in
    let take = A.[ label "l"; in_ ~al:B.Raw 4 5 16; shri 4 4 14; push 0 4; b "l" ] in
    load t ~org:0 send;
    load t ~org:0x40 take;
    slots t [ 0; -1; -1; -1; 1; -1; -1; -1 ];
    start t 1 0x40;
    start t 0 0;
    ignore (wait_done t 0 : int);
    run t 200;
    let k = count t 0 in
    Stdio.printf "a %d: replays %d, read back %d: %s; ch1 left %d\n" a !replays k (hex (pop t 0 k)) (count t 1));
  [%expect {|
    a 4: replays 0, read back 3: 0001 0002 0003; ch1 left 0
    a 5: replays 2, read back 3: 0001 0002 0003; ch1 left 0
    a 6: replays 0, read back 3: 0001 0002 0003; ch1 left 0
    |}]
;;

(* ---------------- timing guards and faults (council-1 H3-H6, H9) ---------------- *)

let first_fall t ~bit ~lo ~hi =
  List.find (List.range (lo + 1) hi) ~f:(fun c -> pin_at t ~bit c = 0 && pin_at t ~bit (c - 1) = 1)
;;

(* AT on port 2 (idle high, a = b = 4) with T = now + [toff] (after an
   optional 16-bit word that keeps the port busy), then an 8-bit word whose
   first bit falls the pin; PSTAT after the port is idle again *)
let at_case ~name ?(busy = false) toff =
  let t = create () in
  let prog =
    port_cfg 2 ~mode:[ P.m_idle_lvl; P.m_idle_drv ] ~a:4 ~b:4
    @ (if busy then A.[ ldi 2 0xffff; out ~f:(fl ~tx:true ~last:true ()) 2 2 16 ] else [])
    @ A.
        [ ldi 2 0xf0
        ; time 0
        ; addi 0 0 (toff land 0xffff)
        ; sett 0
        ; st 0 0
        ; at 2
        ; out ~f:(fl ~tx:true ~last:true ()) 2 2 8
        ; pcfgi 2 P.r_mode (mode_bits [ P.m_idle_lvl; P.m_idle_drv ]) (* waits for idle *)
        ; pstat 3 2
        ; st 3 1
        ; done_
        ]
  in
  load t ~org:0 prog;
  slots t [ 0; -1; -1; -1; -1; -1; -1; -1 ];
  start t 0 0;
  ignore (wait_done t 0 : int);
  match mem t 0 2 with
  | [ tt; st ] ->
    let c_t = cycle_of t tt in
    let e = first_fall t ~bit:2 ~lo:0 ~hi:t.cycles in
    Stdio.printf
      "%-26s T-w~%5d: PSTAT %02x (late %d, under %d), first fall %s\n"
      name
      toff
      st
      ((st lsr 7) land 1)
      (st land 1)
      (match e with Some c -> Printf.sprintf "T%+d" (c - c_t) | None -> "none")
  | _ -> assert false
;;

let%expect_test "AT guard: in range exact; past saturates; too far, busy port: flag late" =
  at_case ~name:"in range" 100;
  at_case ~name:"past (T - 10)" (-10);
  at_case ~name:"too far (T = now + 5000)" 5000;
  at_case ~name:"busy port" ~busy:true 60;
  (* the window's low end (T - w = toff - 33 here): 4 is late (rev-tport 5:
     the segment of 1 lands a cycle late at the port), 5 is the first
     exact one (one slot: the OUT after it comes 8 cycles later, so under) *)
  at_case ~name:"T - w = 4" 37;
  at_case ~name:"T - w = 5" 38;
  [%expect {|
    in range                   T-w~  100: PSTAT 10 (late 0, under 0), first fall T+0
    past (T - 10)              T-w~  -10: PSTAT 91 (late 1, under 1), first fall T+54
    too far (T = now + 5000)   T-w~ 5000: PSTAT 90 (late 1, under 0), first fall T-869
    busy port                  T-w~   60: PSTAT 90 (late 1, under 0), first fall T+80
    T - w = 4                  T-w~   37: PSTAT 91 (late 1, under 1), first fall T+7
    T - w = 5                  T-w~   38: PSTAT 11 (late 0, under 1), first fall T+6
    |}]
;;

(* T reached is sticky: a T reached 40000 cycles ago (> 2^15) still reads
   reached; SETT clears it (a new T ahead waits) *)
let%expect_test "T reached stays reached for > 32768 cycles, until T is written" =
  let prog =
    A.
      [ time 0
      ; sett 0 (* T = now: reached at once *)
      ; ldi 1 5000
      ; label "spin"
      ; dbnz 1 "spin" (* 5000 x 8 = 40000 cycles *)
      ; time 2
      ; sub 3 2 0
      ; st 3 0 (* the spin, ~40000 *)
      ; time 2
      ; wait B.src_t
      ; time 3
      ; sub 3 3 2
      ; st 3 1 (* the WAIT: one issue (8) *)
      ; time 2
      ; addi 0 2 1000
      ; sett 0
      ; wait B.src_t
      ; time 3
      ; sub 3 3 2
      ; st 3 2 (* a fresh T: ~1000 *)
      ; done_
      ]
  in
  let t = create () in
  load t ~org:0 prog;
  slots t [ 0; -1; -1; -1; -1; -1; -1; -1 ];
  start t 0 0;
  run t 45000;
  ignore (wait_done t 0 : int);
  rows (mem t 0 3);
  [%expect {| 0: 9c58 0010 03f0 |}]
;;

(* the tick select (x8): a and b count 16 or 256 cycles; a segment's count
   too; AT's delay stays in cycles *)
let%expect_test "tick select: /16 and /256 bit times exact, segments scaled, AT exact" =
  List.iter [ 0, 4; 1, 10; 2, 2 ] ~f:(fun (ksel, ab) ->
    let t = create () in
    let prog =
      port_cfg 2 ~mode:[ P.m_idle_lvl; P.m_idle_drv ] ~a:ab ~b:ab
      @ A.
          [ ldi 1 ksel
          ; pcfg ~sub:P.x_tick 2 P.r_ext 1
          ; ldi 2 0x55
          ; ldi 4 3 (* a low segment of 3 counts *)
          ; time 0
          ; addi 0 0 200
          ; sett 0
          ; st 0 0
          ; at 2
          ; out ~f:(fl ~tx:true ()) 2 2 8
          ; out ~f:{ B.no_flags with seg = true; tx = true } 2 4 1
          ; drv 2 1
          ; pcfgi 2 P.r_mode (mode_bits [ P.m_idle_lvl; P.m_idle_drv ])
          ; pstat 3 2
          ; st 3 1
          ; done_
          ]
    in
    load t ~org:0 prog;
    slots t [ 0; -1; -1; -1; -1; -1; -1; -1 ];
    start t 0 0;
    ignore (wait_done t 0 : int);
    match mem t 0 2 with
    | [ tt; st ] ->
      let c_t = cycle_of t tt in
      Stdio.printf
        "x8 = %d, a = b = %d: PSTAT %02x, edges from T: %s\n"
        ksel
        ab
        st
        (edges t ~bit:2 ~c0:c_t ~lo:(c_t - 50) ~hi:t.cycles)
    | _ -> assert false);
  [%expect {|
    x8 = 0, a = b = 4: PSTAT 11, edges from T: +8 +16 +24 +32 +40 +48 +56 +68
    x8 = 1, a = b = 10: PSTAT 10, edges from T: +320 +640 +960 +1280 +1600 +1920 +2240 +2608
    x8 = 2, a = b = 2: PSTAT 10, edges from T: +1024 +2048 +3072 +4096 +5120 +6144 +7168 +8960
    |}]
;;

(* undefined opcodes: FAIL #255 (Bisa.fail_undef); the NOP word runs *)
let%expect_test "an undefined opcode stops the thread: failed, code 255" =
  List.iter [ "NOP (0)", 0; "opcode 31", 31 lsl 26; "opcode 63", 63 lsl 26; "opcode 0, bit 0", 1; "opcode 47", 47 lsl 26; "opcode 45 (SFLG's)", 45 lsl 26 ] ~f:(fun (name, bad) ->
    let t = create () in
    let pre = A.assemble ~org:0 A.[ ldi 0 1; st 0 0 ] in
    let post = A.assemble ~org:3 A.[ ldi 0 2; st 0 0; done_ ] in
    write t 0 (List.concat_map (pre @ [ bad ] @ post) ~f:le32);
    slots t [ 0; -1; -1; -1; -1; -1; -1; -1 ];
    start t 0 0;
    run t 400;
    let s = status t 0 in
    let code = List.hd_exn (read t (H.thread_addr 0 + 1) 1) in
    Stdio.printf "%-16s status %d (failed %d) code %d, word %d; decode_a %s\n" name s ((s lsr 2) land 1) code (List.hd_exn (mem t 0 1)) (B.show (B.decode_a bad)));
  (* the one definition (Bisa.defined_opcode): decode_a gives every
     undefined opcode as FAIL #255, every defined one as itself *)
  let wrong =
    List.filter (List.init 64 ~f:Fn.id) ~f:(fun k ->
      let w = (k lsl 26) lor 1 in
      let undef = match B.decode_a w with B.Fail { e } -> e = B.fail_undef | _ -> false | exception Invalid_argument _ -> false in
      Bool.( <> ) undef (k = 0 || not (B.defined_opcode k)))
  in
  Stdio.printf "opcodes where decode_a disagrees with defined_opcode: [%s]\n" (String.concat ~sep:" " (List.map wrong ~f:Int.to_string));
  Stdio.printf "FAIL #255 encodes: %b\n" (try ignore (B.encode_a (B.Fail { e = 255 }) : int); true with Invalid_argument _ -> false);
  [%expect {|
    NOP (0)          status 2 (failed 0) code 0, word 2; decode_a NOP
    opcode 31        status 4 (failed 1) code 255, word 1; decode_a FAIL #255
    opcode 63        status 4 (failed 1) code 255, word 1; decode_a FAIL #255
    opcode 0, bit 0  status 4 (failed 1) code 255, word 1; decode_a FAIL #255
    opcode 47        status 4 (failed 1) code 255, word 1; decode_a FAIL #255
    opcode 45 (SFLG's) status 4 (failed 1) code 255, word 1; decode_a FAIL #255
    opcodes where decode_a disagrees with defined_opcode: []
    FAIL #255 encodes: false
    |}]
;;
