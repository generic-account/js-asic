(* The condition unit wired into the barrel chip (bchip.ml, cond.ml;
   Bisa section 1): host configuration and read-back, pseudo-ports 24-31
   from a program (PCFGI commands, PSTAT, CIN, PABORT), the level and
   fired event sources, soft flags, a net from an entry. The harness is
   test_barrel.ml's (SPI pins only). *)
open! Base
module H = Test_barrel
module A = Js_asic.Bdecode.Asm
module B = Js_asic.Bisa
module C = Js_asic.Cond

let lut_a = C.lut (fun ~a ~a':_ ~b:_ ~b':_ -> a)
let lut_rise = C.lut (fun ~a ~a' ~b:_ ~b':_ -> a && not a')
let lut_fall_and_b = C.lut (fun ~a ~a' ~b ~b':_ -> (not a) && a' && b)

(* host commands (bchip.ml's map) *)
let cfg t e f v = H.write t (Js_asic.Bhost.cond_addr e f) (H.le16 v)
let clr t v = H.write t Js_asic.Bhost.cond_clr_addr (H.le16 v)
let sflg t v = H.write t (Js_asic.Bhost.cond_clr_addr + 2) (H.le16 v)
let rd8 t a = List.hd_exn (H.read t a 1)
let stamp t e = List.hd_exn (H.words16 (H.read t (0x3410 + (2 * e)) 2))
let cnt t e = List.hd_exn (H.words16 (H.read t (0x3420 + (2 * e)) 2))

(* ui[bit] goes to [v] in cycle [c] and stays *)
let set_ui (t : H.t) ~bit ~at v =
  let old = t.ext_ui in
  t.ext_ui <- (fun c -> if c >= at then old c land lnot (1 lsl bit) lor (v lsl bit) else old c)
;;

let%expect_test "host: configure entries, read level / fired / stamp / counter, CLR" =
  let t = H.create () in
  (* e0: ui0 (pin 15), a plain copy; e1: the rise of ui0, count mode *)
  cfg t 0 C.f_src 15;
  cfg t 0 C.f_lut lut_a;
  cfg t 1 C.f_src 15;
  cfg t 1 C.f_lut lut_rise;
  cfg t 1 C.f_ctl (C.ctl_word ~mode:C.m_count ~n:1 ());
  Stdio.printf "pending %d, levels %02x fired %02x\n" (rd8 t 0x3280) (rd8 t 0x3408) (rd8 t 0x3409);
  let p = t.cycles + 10 in
  set_ui t ~bit:0 ~at:p 1;
  H.run t 40;
  Stdio.printf "after ui0 rises: e0 %d e1 %d, levels %02x fired %02x\n" (rd8 t 0x3400) (rd8 t 0x3401) (rd8 t 0x3408) (rd8 t 0x3409);
  (* stamps: tbase of the cycle out rose: pad + 2 + N (cond.ml section 2) *)
  Stdio.printf "stamp e0 - pad = %d, e1 - pad = %d; e1 count %d\n" (H.cycle_of t (stamp t 0) - p) (H.cycle_of t (stamp t 1) - p) (cnt t 1);
  set_ui t ~bit:0 ~at:(t.cycles + 5) 0;
  H.run t 20;
  set_ui t ~bit:0 ~at:(t.cycles + 5) 1;
  H.run t 20;
  Stdio.printf "two rises: e1 count %d\n" (cnt t 1);
  clr t (0b11 lor (0b10 lsl 8));
  Stdio.printf "CLR fired 0,1 and cnt 1: fired %02x, e1 count %d, level %02x\n" (rd8 t 0x3409) (cnt t 1) (rd8 t 0x3408);
  sflg t 0x0005;
  Stdio.printf "flags %02x\n" (rd8 t 0x340A);
  sflg t 0x0100;
  Stdio.printf "flags %02x\n" (rd8 t 0x340A);
  [%expect {|
    pending 0, levels 00 fired 00
    after ui0 rises: e0 3 e1 2, levels 01 fired 03
    stamp e0 - pad = 3, e1 - pad = 3; e1 count 1
    two rises: e1 count 2
    CLR fired 0,1 and cnt 1: fired 00, e1 count 0, level 01
    flags 05
    flags 04
    |}]
;;

(* A thread configures entry 1 (I2C START: SDA = ui1 falls while SCL =
   ui0 high) by PCFGI 25, clears its fired bit (PSTAT), waits on it
   (WAIT fired 1), reads its stamp (CIN: clears fired), checks fired is
   clear (PSTAT), then reads the level of entry 0 (EVT 120). *)
let%expect_test "program: WAIT on a fired bit, CIN stamp, PSTAT, EVT level" =
  let t = H.create () in
  let prog =
    A.
      [ ccmd 1 B.ca_src (C.src_word 16 15)
      ; ccmd 1 B.ca_lut lut_fall_and_b
      ; ccmd 0 B.ca_src 15
      ; ccmd 0 B.ca_lut lut_a
      ; pstat 3 25 (* clears a fired bit set before *)
      ; wait (B.src_fired 1)
      ; time 4
      ; cin 2 1
      ; pstat 3 25
      ; st 2 0
      ; st 4 1
      ; st 3 2
      ; evt 5 (B.src_level 0)
      ; st 5 3
      ; pabort 25 (* fired 1 and counter 1 *)
      ; done_
      ]
  in
  H.load t ~org:0 prog;
  H.page t 0 1;
  H.slots t [ 0; -1; -1; -1; -1; -1; -1; -1 ];
  (* SCL high, SDA high from the start *)
  t.ext_ui <- (fun _ -> 0b11);
  H.start t 0 0;
  H.run t 200;
  let p = t.cycles + 7 in
  set_ui t ~bit:1 ~at:p 0;
  ignore (H.wait_done t 0 : int);
  (match H.mem t 16 4 with
   | [ st; tm; ps; lv ] ->
     Stdio.printf "stamp - pad %d, woke - pad %d, PSTAT after CIN %02x, level e0 %d\n" (H.cycle_of t st - p) (H.cycle_of t tm - p) ps lv
   | _ -> assert false);
  Stdio.printf "fired %02x levels %02x\n" (rd8 t 0x3409) (rd8 t 0x3408);
  [%expect {|
    stamp - pad 3, woke - pad 18, PSTAT after CIN 00, level e0 1
    fired 01 levels 01
    |}]
;;

(* PSTAT clears only a fired bit it read: a second edge is seen once; an
   ~on on a level source fires; SFLG from a program feeds an entry. *)
let%expect_test "program: PSTAT clear, ~on on a level, SFLG into an entry" =
  let t = H.create () in
  let prog =
    A.
      [ ccmd 2 B.ca_src (C.src_flag + 3) (* e2 = soft flag 3 *)
      ; ccmd 2 B.ca_lut lut_a
      ; ccmd 3 B.ca_src 15
      ; ccmd 3 B.ca_lut lut_rise
      ; on 0 (B.src_level 2) "flag"
      ; ccmd 0 B.ca_sflg (1 lsl 3)
      ; label "spin"
      ; b "spin"
      ; label "flag"
      ; pstat 1 27
      ; st 1 0
      ; wait (B.src_fired 3)
      ; pstat 1 27
      ; pstat 2 27
      ; st 1 1
      ; st 2 2
      ; done_
      ]
  in
  H.load t ~org:0 prog;
  H.page t 0 1;
  H.slots t [ 0; -1; -1; -1; 0; -1; -1; -1 ];
  H.start t 0 0;
  H.run t 300;
  set_ui t ~bit:0 ~at:(t.cycles + 3) 1;
  ignore (H.wait_done t 0 : int);
  Stdio.printf "PSTAT before the edge %02x, at it %02x, after %02x; flags %02x\n"
    (List.nth_exn (H.mem t 16 3) 0) (List.nth_exn (H.mem t 16 3) 1) (List.nth_exn (H.mem t 16 3) 2) (rd8 t 0x340A);
  [%expect {| PSTAT before the edge 00, at it 20, after 00; flags 08 |}]
;;

(* Bhost 6: go first clears every entry's fired bit and count
   (Bhost.clear_conds_ops), so a held entry ([stable]) whose pin kept its
   level through the load counts from go, as the interpreter's from its
   cycle 0 (i2s's clock_stopped had fired before its thread armed it). *)
let%expect_test "host: go's CLR restarts a held entry" =
  let t = H.create () in
  (* e0: ui0 (pin 15) high, held 1500 cycles (longer than the reads) *)
  cfg t 0 C.f_src 15;
  cfg t 0 C.f_lut lut_a;
  cfg t 0 C.f_ctl (C.ctl_word ~mode:C.m_held ~n:1 ());
  cfg t 0 C.f_thr 1500;
  set_ui t ~bit:0 ~at:t.cycles 1;
  H.run t 1600;
  Stdio.printf "held: level %02x fired %02x\n" (rd8 t 0x3408) (rd8 t 0x3409);
  List.iter Js_asic.Bhost.clear_conds_ops ~f:(function Js_asic.Bhost.Write (a, b) -> H.write t a b | Read _ -> ());
  Stdio.printf "after go's CLR: level %02x fired %02x count < 1000 %b\n" (rd8 t 0x3408) (rd8 t 0x3409) (cnt t 0 < 1000);
  H.run t 1600;
  Stdio.printf "held again: level %02x fired %02x\n" (rd8 t 0x3408) (rd8 t 0x3409);
  [%expect {|
    held: level 01 fired 01
    after go's CLR: level 00 fired 00 count < 1000 true
    held again: level 01 fired 01
    |}]
;;
