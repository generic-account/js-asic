(* MDB/ICP (Multi-Drop Bus / Internal Communication Protocol, NAMA v4.2):
   the VMC (master) and a peripheral, 9600 baud, 9N1 with a mode bit.

   Character: start 0, 8 data LSB first, mode bit, stop 1 (11 bits).
   VMC -> peripheral: address byte (mode 1: address in bits 7..3, command in
   2..0), data bytes (mode 0), CHK (mode 0). Peripheral -> VMC: data bytes
   (mode 0) and CHK with the mode bit set, or a single ACK 00 / NAK FF with
   the mode bit set. The VMC answers a data response with ACK 00, RET AA or
   NAK FF (mode 0). CHK = sum mod 256 of every byte before it.
   Timing: t_inter-byte <= 1 ms, t_response <= 5 ms, bus reset: TX held
   active (0) >= 100 ms, then t_setup 200 ms.

   9600 baud = 6250 cycles a bit at 60 MHz, exactly.

   WORKAROUND (no 9th data bit in [chars]): sending, each character is a raw
   NRZ frame [start 0; byte; mode; stop 1] on the line (characters follow on
   the grid). Receiving, [chars ~parity:`Even ~ok]: the mode bit sits where
   the parity bit is, so mode = even_parity(byte) xor (not ok) (a bad stop
   bit runs the else_ instead). *)
open Protodsl.Proto

let char_raw b mode = [ reserved gnd; field b; field mode; reserved vdd ]
let parity8 b = reduce ~f:( ^: ) (List.init 8 (fun i -> b.:[i, i]))

(* ---------------- peripheral ---------------- *)
let%pin ptx = open_drain (* the peripherals' TX line is wired (open collector) *)
let%pin prx = input
let pl = line ~tx:ptx ~rx:prx ~bit_order:Lsb_first (Timing.period (cycles 6250))
let%param my_addr = bits 5

(* every command byte for us (address byte first, CHK last), then a status *)
let%to_host p_cmd = bits 8 ~depth:40
let%to_host p_status = bits 16 (* code(4) @: 4 zero @: bytes(8) *)
(* the host's answer to the command just reported: a length, then the bytes *)
let%from_host p_resp_len = bits 8
let%from_host p_resp = bits 8 ~depth:40

let%var pb = bits 8 and pok = bits 1 and pmode = bits 1 and psum = bits 8 and plast = bits 8 and pn = bits 8
let%var pin_cmd = bits 1 and pwait = bits 1

type pev = Cmd_ok | Chk_bad | Acked | Nak_sent | Vmc_ack | Vmc_ret | Vmc_nak | Vmc_silent | Framing | Restart

let report e = push p_status (code e ~width:4 @: zero 4 @: pn)

type pst = P_idle | P_data | P_end | P_reply | P_rbyte | P_rchk | P_ackwait | P_noack

let pchar ~else_ = receive pl [ chars ~parity:`Even ~stop:1 ~ok:pok ~else_ [ field pb ] ]
let pmode_of = pmode := parity8 pb ^: ~:pok
let psend b mode = send pl (char_raw b mode)

let periph = function
  | P_idle ->
      [ pin_cmd := gnd;
        pwait := gnd;
        pchar ~else_:[ goto P_idle ];
        pmode_of;
        branch (~:pmode) [ goto P_idle ] (* another device's data *);
        branch (pb.:[7, 3] <>: my_addr) [ goto P_idle ];
        psum := zero 8;
        plast := pb;
        pn := of_int ~width:8 1;
        push p_cmd pb;
        pin_cmd := vdd (* restarts the inter-byte timer *);
        goto P_data ]
  | P_data ->
      [ pchar ~else_:[ report Framing; goto P_idle ];
        pmode_of;
        branch pmode [ report Restart; goto P_idle ] (* a new address byte: the VMC gave up on this one *);
        psum := psum +: plast;
        plast := pb;
        push p_cmd pb;
        pn := pn +:. 1;
        pin_cmd := vdd;
        goto P_data ]
  | P_end (* > 1 ms of silence after a byte: the command is over *) ->
      [ pin_cmd := gnd;
        branch (pn <:. 2) [ goto P_idle ] (* no CHK *);
        branch (psum <>: plast) [ report Chk_bad; pmode := vdd; pb := ones 8; psend pb pmode; goto P_idle ];
        report Cmd_ok;
        (* t_response 5 ms from the CHK, of which ~1.7 ms have passed: give
           the host 2 ms to answer, else ACK *)
        wait (has_data p_resp_len) ~timeout:(ms 2) ~else_:[ pmode := vdd; pb := zero 8; psend pb pmode; report Acked; goto P_idle ];
        goto P_reply ]
  | P_reply -> [ pop p_resp_len ~into:pn; psum := zero 8; pmode := gnd; goto P_rbyte ]
  | P_rbyte ->
      [ pop p_resp ~into:pb;
        psum := psum +: pb;
        psend pb pmode;
        pn := pn -:. 1;
        branch (pn ==:. 0) [ goto P_rchk ];
        goto P_rbyte ]
  | P_rchk -> [ pmode := vdd; psend psum pmode; pwait := vdd; goto P_ackwait ]
  | P_ackwait ->
      [ pchar ~else_:[ report Framing; goto P_idle ];
        pwait := gnd;
        branch (pb ==:. 0x00) [ report Vmc_ack; goto P_idle ];
        branch (pb ==:. 0xAA) [ report Vmc_ret (* GAP: the sent bytes left the FIFO; the host pushes them again *); goto P_idle ];
        report Vmc_nak;
        goto P_idle ]
  | P_noack -> [ pwait := gnd; report Vmc_silent; goto P_idle ]

let%transaction serve =
  [ pin_cmd := gnd;
    pwait := gnd;
    (* GAP: t_inter-byte (1 ms) is from a stop bit to the next start bit,
       but a timer can only run from a receive's end (mid stop bit) to the
       next receive's end: 1 character (1146 us) + 1 ms + margin. *)
    machine P_idle ~on:[ (stable pin_cmd ~for_:(us 2250), P_end); (stable pwait ~for_:(us 6200), P_noack) ] periph ]

let%process mdb_peripheral = [ serve ]

(* ---------------- VMC ---------------- *)
let%pin vtx = output
let%pin vrx = input
let vl = line ~tx:vtx ~rx:vrx ~bit_order:Lsb_first (Timing.period (cycles 6250))
let%param v_len = bits 8 (* command bytes, address byte included, CHK not *)
let%from_host v_cmd = bits 8 ~depth:40
let%to_host v_resp = bits 8 ~depth:40 (* response data bytes, CHK not *)
let%result v_count = bits 8 and v_single = bits 8

let%var vb = bits 8 and vok = bits 1 and vmode = bits 1 and vsum = bits 8 and vlast = bits 8 and vn = bits 8
let%var vfirst = bits 1 and vwait = bits 1

type verr = No_response | V_framing | V_chk_bad | Inter_byte

type vst = V_byte | V_chk | V_rfirst | V_rbyte | V_last | V_done | V_timeout | V_gap

let vchar ~else_ = receive vl [ chars ~parity:`Even ~stop:1 ~ok:vok ~else_ [ field vb ] ]
let vsend b mode = send vl (char_raw b mode)

let vmc = function
  | V_byte ->
      [ pop v_cmd ~into:vb;
        vsum := vsum +: vb;
        vmode := vfirst;
        vfirst := gnd;
        vsend vb vmode;
        vn := vn -:. 1;
        branch (vn ==:. 0) [ goto V_chk ];
        goto V_byte ]
  | V_chk -> [ vmode := gnd; vsend vsum vmode; vwait := vdd (* t_response *); goto V_rfirst ]
  | V_rfirst ->
      [ vchar ~else_:[ fail V_framing ];
        vwait := gnd;
        vmode := parity8 vb ^: ~:vok;
        branch vmode [ v_single := vb; v_count := zero 8; goto V_done ] (* ACK or NAK *);
        vsum := zero 8;
        vlast := vb;
        vn := of_int ~width:8 0;
        vfirst := vdd (* inter-byte timer *);
        goto V_rbyte ]
  | V_rbyte ->
      [ vchar ~else_:[ fail V_framing ];
        vfirst := vdd;
        vmode := parity8 vb ^: ~:vok;
        vsum := vsum +: vlast;
        push v_resp vlast;
        vn := vn +:. 1;
        vlast := vb;
        branch vmode [ goto V_last ];
        goto V_rbyte ]
  | V_last ->
      [ vfirst := gnd;
        v_count := vn;
        branch (vsum <>: vlast) [ vmode := gnd; vb := of_int ~width:8 0xAA; vsend vb vmode; fail V_chk_bad ] (* RET *);
        vmode := gnd;
        vb := zero 8;
        vsend vb vmode (* ACK *) ]
  | V_done -> []
  | V_timeout -> [ fail No_response ]
  | V_gap -> [ fail Inter_byte ]

let%transaction command =
  [ vn := v_len;
    vsum := zero 8;
    vfirst := vdd;
    vwait := gnd;
    v_single := zero 8;
    machine V_byte ~on:[ (stable vwait ~for_:(us 6200) (* t_response 5 ms + the answer's first character, as above *), V_timeout); (stable vfirst ~for_:(us 2250) &: ~:vwait, V_gap) ] vmc ]

let%transaction bus_reset = [ drive vtx low; hold (ms 100); drive vtx high; hold (ms 200) ]

let%process mdb_vmc = [ command; bus_reset ]

let%program mdb_board = chip ~engines:Chip.[ times 2 full ] [ place mdb_vmc [ vtx => uo 0; vrx => ui 0 ]; place mdb_peripheral [ ptx => uio 1; prx => ui 1 ] ]

let programs = [ ("mdb", mdb_board) ]
