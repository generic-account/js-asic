(* cJTAG (IEEE 1149.7) debug and test system (DTS) side, two pins:
   TCKC (we drive) and TMSC (bidirectional, a bus keeper holds it).
   Held-out: written from 1149.7's description of escapes, the Online
   Activation Code and the OScan1 scan format.

   Bits on TMSC: the DTS changes TMSC after TCKC falls; the receiver
   samples it as TCKC rises.

   Escapes (TCKC held high while TMSC toggles; the count of TMSC edges in
   one TCKC high phase is the escape): 4..5 deselection, 6..7 selection,
   8 or more reset. A selection escape is followed by the Online
   Activation Code, 12 bits on TMSC one per TCKC: OAC (4), EC (4), CP (4).

   OScan1: every TCK of the TAP is a 3-bit packet on TMSC:
     nTDI (DTS drives, TDI inverted) | TMS (DTS) | TDO (TS drives; the DTS
     releases TMSC for this bit)
   so TAP moves (walks) are packets too. Scans go LSB first, as in
   1149.1 (dsl/fanout/jtag.ml); the host pushes TDI bytes and gets TDO.

   Transactions: escape_seq (reset / selection / deselection escape by
   edge count), select (selection escape + OAC), std_walk (TMS bits one per TCKC, the "standard" packet,
   for zero-bit scans and control commands before OScan1 is set; the
   host sequences the 1149.7 commands from these), and in OScan1:
   oscan_reset (5 TMS 1s, a 0), scan_ir, scan_dr. *)
open Protodsl.Proto

type error = Bad_length

let%pin tckc = output
let%pin tmsc = inout

let%param half_period = bits 8
let%param length = bits 16 (* scan bits *)
let%param escape_edges = bits 4 (* 4: deselect, 6: select, 8: reset *)
let%param tms_bits = bits 16 and tms_count = bits 5 (* std_walk: LSB first *)
let%param oac = bits 12 (* OAC, EC, CP as sent, LSB first; e.g. OAC 1100, EC 1000, CP = OAC xor EC *)
let%from_host tdi_bytes = bits 8 ~depth:64
let%to_host tdo_bytes = bits 8 ~depth:64

let%var left = bits 16 and out_byte = bits 8 and nb = bits 4 and in_byte = bits 8
let%var edges = bits 4
let%var t0 = bits 1 and t1 = bits 1 and t2 = bits 1 and t3 = bits 1
let%var t4 = bits 1 and t5 = bits 1 and t6 = bits 1 and t7 = bits 1

let half = cycles_of ~min:(cycles 3) half_period
(* TDO is read at the rise and seen 3 cycles later (pin time); the next
   packet's nTDI (a select and a NOT: 1 cycle) is due at the fall: the
   high phase is at least 4 cycles on the engine. *)
let clock =
  Timing.clocked ~sample:Rise tckc ~t_low:half ~t_high:(cycles_of ~min:(cycles 5) half_period) ~t_hold:(cycles 1)
let tm = line ~tx:tmsc ~rx:tmsc ~bit_order:Lsb_first clock

(* ---------------- Escapes ---------------- *)

type esc = Toggle

let escape n =
  seq
    [ edges := n;
      drive tmsc high;
      hold half;
      drive tckc high;
      hold half;
      machine Toggle (function
        | Toggle ->
            [ drive tmsc low;
              hold half;
              drive tmsc high;
              hold half;
              edges := edges -:. 2;
              branch (edges >:. 1) [ goto Toggle ] ]);
      drive tckc low;
      hold half;
      drive tmsc released ]

(* escape_edges 8: reset, 6: selection, 4: deselection (2: a custom
   escape where the TAP.7 has one). *)
let%transaction escape_seq = [ escape escape_edges ]
let%transaction select = [ escape (of_int ~width:4 6); send tm [ field oac ] ]

(* Standard packets: TMS only, one bit per TCKC. A zero-bit DR scan from
   Run-Test/Idle is TMS 1 0 1 1 0 (std_walk 0b01101, 5). *)
let%transaction std_walk =
  [ branch (tms_count ==:. 0) [ fail Bad_length ]; send tm [ field tms_bits ~bits:tms_count ] ]


(* ---------------- OScan1 ---------------- *)

let tdo_vars = [| t0; t1; t2; t3; t4; t5; t6; t7 |]

(* One packet: nTDI, TMS, then the target's TDO. *)
let packet ~ntdi ~tms ~tdo = [ ntdi; tms; by_receiver [ tdo ] ]

(* A TAP walk of constant TMS bits (TDI 0, TDO ignored), LSB first. *)
let walk n v =
  send tm
    (List.concat
       (List.init n (fun i -> packet ~ntdi:(reserved vdd) ~tms:(reserved (of_int ~width:1 ((v lsr i) land 1))) ~tdo:(reserved gnd))))

(* A whole byte, TMS 0 (not the scan's last bit). *)
let byte_frame =
  List.concat
    (List.init 8 (fun i -> packet ~ntdi:(field (~:(out_byte.:[i, i]))) ~tms:(reserved gnd) ~tdo:(field tdo_vars.(i))))

(* One bit: out_byte's bit 0; TMS 1 on the scan's last bit (Shift -> Exit1). *)
let bit_frame tms = packet ~ntdi:(field (~:(out_byte.:[0, 0]))) ~tms:(reserved tms) ~tdo:(field t0)

(* A pause between transfers (TCKC rests low): each send then starts
   fresh. Needed on the engine target, where a grid continued across the
   loop's run must fit in the high phase after the TDO read. *)
let pause = hold (cycles 1)

type shift_state = Byte | Tail | Bit | Done

let shift =
  seq
    [ left := length;
      machine Byte (function
        | Byte (* whole bytes while more than 8 bits are left *) ->
            [ branch (left <=:. 8) [ goto Tail ];
              pop tdi_bytes ~into:out_byte;
              wait (has_room tdo_bytes);
              pause;
              send tm byte_frame;
              push tdo_bytes (t7 @: t6 @: t5 @: t4 @: t3 @: t2 @: t1 @: t0);
              left := left -:. 8;
              goto Byte ]
        | Tail (* the last 1..8 bits, a packet at a time *) ->
            [ pop tdi_bytes ~into:out_byte; wait (has_room tdo_bytes); in_byte := zero 8; nb := left.:[3, 0]; goto Bit ]
        | Bit ->
            [ pause;
              branch (left ==:. 1) [ send tm (bit_frame vdd) ] ~else_:[ send tm (bit_frame gnd) ];
              in_byte := t0 @: in_byte.:[7, 1];
              out_byte := gnd @: out_byte.:[7, 1];
              left := left -:. 1;
              branch (left <>:. 0) [ goto Bit ];
              goto Done ]
        | Done -> [ push tdo_bytes (log_shift srl in_byte (of_int ~width:4 8 -: nb)) ]) ]

(* From Run-Test/Idle: Select-DR, Select-IR, Capture-IR, Shift-IR (TMS 1 1 0 0);
   Select-DR, Capture-DR, Shift-DR (1 0 0); back: Exit1 -> Update -> Idle (1 0). *)
let%transaction oscan_reset = [ walk 6 0b011111 ]

let%transaction scan_ir = [ branch (length <:. 2) [ fail Bad_length ]; walk 4 0b0011; shift; pause; walk 2 0b01 ]
let%transaction scan_dr = [ branch (length ==:. 0) [ fail Bad_length ]; walk 3 0b001; shift; pause; walk 2 0b01 ]

let%process cjtag_dts = [ escape_seq; select; std_walk; oscan_reset; scan_ir; scan_dr ]

let%program cjtag_board = chip [ place cjtag_dts [ tckc => uo 0; tmsc => uio 0 ] ]

let programs = [ ("cjtag", cjtag_board) ]
