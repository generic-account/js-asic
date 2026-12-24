(* IO-Link (SDCI, IEC 61131-9 / IO-Link Interface and System Spec V1.1.3)
   master port, COM3 = 230.4 kbit/s (COM2 38.4k, COM1 4.8k by the same code).

   Physical: a 3-wire transceiver (TxD, EN, RxD; C/Q inverted by the
   transceiver, so the UART here has the usual polarity: idle high).
   UART frame: start, 8 data LSB first, even parity, 1 stop (11 bits).

   M-sequence (Annex A):
     master: MC | CKT | [PDout ...] [OD ...]
     device: [OD ...] [PDin ...] | CKS
   MC  = R/W(7) channel(6:5) address(4:0)
   CKT = M-sequence type(7:6) checksum(5:0)
   CKS = event(7) PD invalid(6) checksum(5:0)
   Checksum (A.1.6): XOR of every octet of the message (with the 6
   checksum bits 0) and the seed 0x52, compressed 8 -> 6 bits:
     D5 = c7^c5^c3^c1  D4 = c6^c4^c2^c0  D3 = c7^c6  D2 = c5^c4  D1 = c3^c2  D0 = c1^c0

   Wake-up (WURQ, 5.3.3): the master drives C/Q to the opposite level for
   T_WU = 80 us (75..85), then waits T_REN (<= 500 us) and tries COM3,
   COM2, COM1, each with a TYPE_0 read of direct parameter MinCycleTime
   (page channel, address 2), T_DMT = 27..37 bit times between tries.

   Timing (A.3): the device answers within t_A = 1..10 bit times of the
   master's last stop bit; octets of a message at most t1 (master) / t2
   (device: 3 bit times) apart; the master repeats the M-sequence every
   MasterCycleTime. *)
open Protodsl.Proto

type error = No_response | Frame_error | Checksum_error | Underrun | Bad_length

let%pin txd = output and en = output
let%pin rxd = input

let com3 = 260 (* 60e6 / 230400 = 260.42 cycles: +0.16 % (see results) *)
let com2 = 1563 (* 1562.5 *)
let com1 = 12500

(* The bit time in cycles: a var, so establish can step through the rates.
   ~min: the checker times every frame at its shortest. *)
let%var bitc = bits 16

let sdci = line ~tx:txd ~rx:rxd ~bit_order:Lsb_first (Timing.period (cycles_of ~min:(cycles 200) bitc))

let compress c =
  let b i = bit c i in
  concat_msb
    [ b 7 ^: b 5 ^: b 3 ^: b 1; b 6 ^: b 4 ^: b 2 ^: b 0; b 7 ^: b 6; b 5 ^: b 4; b 3 ^: b 2; b 1 ^: b 0 ]

let xor_bytes v n = List.fold_left (fun acc i -> acc ^: v.:[(8 * i) + 7, 8 * i]) (of_int ~width:8 0) (List.init n Fun.id)

(* ---------------- the master message ---------------- *)

let%param mtype = bits 2 (* M-sequence type 0, 1, 2 *)
let%param m_n = bits 4 (* octets after MC and CKT: 0..8 *)
let%param d_n = bits 4 (* device octets before CKS: 0..7 *)
let%param cycle_time = bits 24 (* MasterCycleTime in cycles *)
let%param t_reply = bits 24 (* cycles from our last stop bit's middle to the device's last octet being in *)

let%from_host msg = bits 8 ~depth:64 (* per cycle: MC, then m_n octets *)
let%to_host reply = bits 8 ~depth:64 (* per cycle: the device's d_n octets, then its CKS *)
let%result rate = bits 2 (* establish: 1 COM1, 2 COM2, 3 COM3; 0 none *)
let%result min_cycle = bits 8

let%var mc = bits 8 and ckt = bits 8 and byte = bits 8 and acc = bits 8 and buf = bits 64
let%var rbuf = bits 56 and cks = bits 8 and par_ok = bits 1 and waiting = bits 1 and cyc = bits 1 and heard = bits 1 and dmt = bits 24

(* Pop m_n octets into buf, first at bit 0 (8 shifts either way), XOR them into acc. *)
let load_octets =
  seq
    (List.init 8 (fun i ->
         branch (m_n >:. i)
           [ pop msg ~into:byte; acc := acc ^: byte; buf := byte @: buf.:[63, 8] ]
           ~else_:[ buf := zero 8 @: buf.:[63, 8] ]))

let master_frame = chars ~parity:`Even ~stop:1 [ field mc; field ckt; field buf ~bits:(m_n @: zero 3) ]

(* The device's reply: d_n octets and CKS, one chars receive; parity and
   stop errors in par_ok. *)
let device_frame = chars ~parity:`Even ~stop:1 ~ok:par_ok [ field rbuf ~bits:(d_n @: zero 3); field cks ]

let reply_ok = cks.:[5, 0] ==: compress acc

type rstate = Rx | Timed_out

let timed_out = stable waiting ~for_:(cycles_of t_reply)

(* One M-sequence: MC and the octets popped, CKT worked out, sent with EN
   high; EN drops as the last stop bit ends; then the reply. *)
let m_sequence ~on_silence =
  seq
    [ acc := of_int ~width:8 0x52 ^: mc ^: (mtype @: zero 6);
      load_octets;
      ckt := mtype @: compress acc;
      drive en high;
      hold (cycles 2);
      send sdci [ master_frame ];
      drive en low;
      waiting := vdd;
      hold (cycles 1);
      machine Rx ~on:[ (timed_out, Timed_out) ] (function
        | Rx -> [ receive sdci [ device_frame ] ]
        | Timed_out -> on_silence);
      waiting := gnd;
      branch (~:par_ok) [ fail Frame_error ];
      acc := xor_bytes rbuf 7 ^: (cks.:[7, 6] @: zero 6) ^: of_int ~width:8 0x52;
      branch (~:reply_ok) [ fail Checksum_error ] ]

let push_reply =
  seq
    (List.init 7 (fun i -> branch (d_n >:. i) [ push reply rbuf.:[(8 * i) + 7, 8 * i] ])
    @ [ push reply cks ])

(* Cyclic exchange: every cycle_time, one M-sequence. Until the host stops it. *)
let%transaction cyclic =
  [ branch (m_n >:. 8) [ fail Bad_length ];
    forever
      [ cyc := vdd (* restarts the cycle timer *);
        branch (~:(has_data msg)) [ fail Underrun ];
        pop msg ~into:mc;
        m_sequence ~on_silence:[ fail No_response ];
        push_reply;
        wait (stable cyc ~for_:(cycles_of cycle_time)) ] ]

(* ---------------- establish: wake-up and rate search ---------------- *)

type estate = Try | Got

let%var r = bits 2

let%transaction establish =
  [ rate := zero 2;
    (* WURQ: C/Q to the other level for 80 us (TxD low: the line driven active) *)
    branch (is rxd high) [ drive txd low ] ~else_:[ drive txd high ];
    drive en high;
    hold (us 80);
    drive txd high;
    drive en low;
    hold (us 500) (* T_REN *);
    r := of_int ~width:2 3;
    machine Try (function
      | Try ->
          [ bitc := mux r [ of_int ~width:16 0; of_int ~width:16 com1; of_int ~width:16 com2; of_int ~width:16 com3 ];
            dmt := mux r [ of_int ~width:24 0; of_int ~width:24 (27 * com1); of_int ~width:24 (27 * com2); of_int ~width:24 (27 * com3) ];
            mc := of_int ~width:8 0xA2 (* read, page, address 2: MinCycleTime *);
            acc := of_int ~width:8 (0x52 lxor 0xA2);
            ckt := zero 2 @: compress acc;
            drive en high;
            hold (cycles 2);
            send sdci [ chars ~parity:`Even ~stop:1 [ field mc; field ckt ] ];
            drive en low;
            waiting := vdd;
            hold (cycles 1);
            machine Rx ~on:[ (timed_out, Timed_out) ] (function
              | Rx -> [ receive sdci [ chars ~parity:`Even ~stop:1 ~ok:par_ok [ field byte; field cks ] ]; heard := vdd ]
              | Timed_out -> [ heard := gnd ]);
            waiting := gnd;
            acc := byte ^: (cks.:[7, 6] @: zero 6) ^: of_int ~width:8 0x52;
            branch (heard &: par_ok &: (cks.:[5, 0] ==: compress acc)) [ rate := r; min_cycle := byte; goto Got ];
            (* T_DMT: 27 bit times, then the next rate *)
            hold (cycles_of dmt);
            r := r -:. 1;
            branch (r <>:. 0) [ goto Try ];
            fail No_response ]
      | Got -> []) ]

let%process iolink_master = [ establish; cyclic ]

(* ---------------- a device, for the loopback bench ---------------- *)

let%pin dtx = output and den = output
let%pin drx = input
let%var dmc = bits 8 and dckt = bits 8 and dbuf = bits 64 and dok = bits 1 and dacc = bits 8 and dcks = bits 8
let%var dout = bits 56 and dbyte = bits 8
let%param dev_bitc = bits 16 and dev_m_n = bits 4 and dev_d_n = bits 4
let%param min_cycle_time = bits 8
let%from_host pd_in = bits 8 ~depth:64 (* per message: dev_d_n octets *)
let%to_host got = bits 8 ~depth:64 (* MC, then the master's octets *)

let dsdci = line ~tx:dtx ~rx:drx ~bit_order:Lsb_first (Timing.period (cycles_of ~min:(cycles 200) dev_bitc))

let load_out =
  seq
    (List.init 7 (fun i ->
         branch (dev_d_n >:. i)
           [ pop pd_in ~into:dbyte; dacc := dacc ^: dbyte; dout := dbyte @: dout.:[55, 8] ]
           ~else_:[ dout := zero 8 @: dout.:[55, 8] ]))

type dstate = Listen

(* A TYPE_0 read of MinCycleTime first (establish), then dev_m_n-octet messages. *)
let%transaction device =
  [ receive dsdci [ chars ~parity:`Even ~stop:1 ~ok:dok [ field dmc; field dckt ] ];
    dcks := zero 8;
    dacc := of_int ~width:8 0x52 ^: min_cycle_time;
    dcks := zero 2 @: compress dacc;
    hold (cycles_of dev_bitc) (* t_A: 1 bit *);
    drive den high;
    send dsdci [ chars ~parity:`Even ~stop:1 [ field min_cycle_time; field dcks ] ];
    drive den low;
    machine Listen (function
      | Listen ->
          [ receive dsdci [ chars ~parity:`Even ~stop:1 ~ok:dok [ field dmc; field dckt; field dbuf ~bits:(dev_m_n @: zero 3) ] ];
            dacc := xor_bytes dbuf 8 ^: dmc ^: (dckt.:[7, 6] @: zero 6) ^: of_int ~width:8 0x52;
            branch (dok &: (dckt.:[5, 0] ==: compress dacc))
              [ push got dmc;
                seq (List.init 8 (fun i -> branch (dev_m_n >:. i) [ push got dbuf.:[(8 * i) + 7, 8 * i] ]));
                dacc := of_int ~width:8 0x52;
                load_out;
                dcks := zero 2 @: compress dacc;
                hold (cycles_of dev_bitc);
                drive den high;
                send dsdci [ chars ~parity:`Even ~stop:1 [ field dout ~bits:(dev_d_n @: zero 3); field dcks ] ];
                drive den low ];
            goto Listen ]) ]

let%process iolink_device = [ device ]

let%program iolink_board = chip ~engines:Chip.[ full ] [ place iolink_master [ txd => uo 0; en => uo 1; rxd => ui 0 ] ]

let%program iolink_loop =
  chip ~engines:Chip.[ times 2 full ]
    [ place iolink_master [ txd => uo 0; en => uo 1; rxd => ui 0 ];
      place iolink_device [ dtx => uo 2; den => uo 3; drx => ui 1 ] ]

let programs = [ ("iolink", iolink_board); ("iolink_loop", iolink_loop) ]
