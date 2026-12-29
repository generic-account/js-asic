(* MDB/ICP (Multi-Drop Bus / Internal Communication Protocol, NAMA v4.2):
   the VMC (master) and a peripheral, 9600 baud, 9N1 with a mode bit,
   rewritten with the language extensions (docs/studies/lang-ext.md; the
   v1 version with its workarounds: docs/studies/heldout-2-src/mdb.ml).

   Character: start 0, 8 data LSB first, mode bit, stop 1 (11 bits): a
   [chars ~data:9] character whose 9th data bit is the mode bit.
   VMC -> peripheral: address byte (mode 1: address in bits 7..3, command in
   2..0), data bytes (mode 0), CHK (mode 0). Peripheral -> VMC: data bytes
   (mode 0) and CHK with the mode bit set, or a single ACK 00 / NAK FF with
   the mode bit set. The VMC answers a data response with ACK 00, RET AA or
   NAK FF (mode 0); RET asks for the same data again. CHK = sum mod 256 of
   every byte before it (a [sum_acc] fed across the characters).
   Timing: t_inter-byte <= 1 ms (a stop bit to the next start bit),
   t_response <= 5 ms, bus reset: TX held active (0) >= 100 ms, then
   t_setup 200 ms. Each is a [receive ~at] window from an anchor.

   9600 baud = 6250 cycles a bit at 60 MHz, exactly. *)
open Protodsl.Proto

let bit = 6250
let char_len = 11 * bit (* a character, start bit to the end of the stop bit *)
let inter_byte = 60_000 (* 1 ms *)
let t_response = 300_000 (* 5 ms *)

(* the next character's start bit, from the last one's: within 1 ms of its stop bit *)
let next_char = window (cycles 0) (cycles (char_len + inter_byte))

(* a response's start, from the start of the last character before it: after
   its stop bit (a receive ends at the stop bit's read, half a bit before),
   within t_response *)
let response = window (cycles char_len) (cycles (char_len + t_response))
let ch9 ?else_ items = chars ~data:9 ~stop:1 ?else_ items
let byte9 v = of_int ~width:9 v (* mode bit (8) and byte *)

(* GAP (G-AT-CONT): a receive right after another on the same line (only a
   run between) continues its grid, and ~at is refused there, even for a
   chars frame whose start bit is the other side's. A 1-cycle hold makes
   the next character's receive fresh (it waits for the start bit anyway:
   the receive before ended at the stop bit's read). Sends and receives use
   their own lines (tx only, rx only), so they never continue each other. *)
let fresh = hold (cycles 1)

(* ---------------- peripheral ---------------- *)
let%pin ptx = open_drain (* the peripherals' TX line is wired (open collector) *)
let%pin prx = input
let pl = line ~tx:ptx ~bit_order:Lsb_first (Timing.period (cycles bit))
let pl_rx = line ~rx:prx ~bit_order:Lsb_first (Timing.period (cycles bit))
let%param my_addr = bits 5

(* every command byte for us (address byte first, CHK last), then a status *)
let%to_host p_cmd = bits 8 ~depth:40
let%to_host p_status = bits 16 ~depth:4 (* code(4) @: 4 zero @: bytes(8) *)

(* the host's answer to the command just reported: a length, then the bytes
   (bit 8, the mode bit, 0); kept in the FIFO until the VMC's ACK, so a RET
   sends them again *)
let%from_host p_resp_len = bits 8
let%from_host p_resp = bits 9 ~depth:40
let%acc p_sum = sum_acc ~width:8 () (* the command's bytes, its CHK included *)
let%acc p_out = sum_acc ~width:9 ~word:9 () (* the answer's (9-bit words, mode 0: the low 8 bits are the CHK) *)
let%anchor pc = anchor (* the start bit of the last character read *)

let%var pb = bits 8 and pmode = bits 1 and plast = bits 8 and pn = bits 8

type pev = Cmd_ok | Chk_bad | Acked | Nak_sent | Vmc_ack | Vmc_ret | Vmc_nak | Vmc_silent | Framing | Restart

let report ?(n = pn) e = push p_status (code e ~width:4 @: zero 4 @: n)
let report0 e = report ~n:(zero 8) e

type pst = P_idle | P_data | P_end | P_reply | P_send | P_ackwait

let pchar = [ feed p_sum [ field pb ]; field pmode ]

(* the peripheral's single-character answers, within t_response of the CHK *)
let pone v = send ~from:pc ~at:response pl [ ch9 [ reserved (byte9 v) ] ]

let periph = function
  | P_idle ->
      [ reset p_sum;
        receive ~mark:pc pl_rx [ ch9 ~else_:[ goto P_idle ] pchar ];
        branch (~:pmode) [ goto P_idle ] (* another device's data *);
        branch (pb.:[7, 3] <>: my_addr) [ goto P_idle ];
        plast := pb;
        pn := of_int ~width:8 1;
        push p_cmd pb;
        goto P_data ]
  | P_data ->
      [ fresh;
        receive ~from:pc ~mark:pc ~at:next_char ~else_:[ goto P_end ] (* 1 ms of silence: the command is over *) pl_rx
          [ ch9 ~else_:[ report Framing; goto P_idle ] pchar ];
        branch pmode [ report Restart; goto P_idle ] (* a new address byte: the VMC gave up on this one *);
        plast := pb;
        push p_cmd pb;
        pn := pn +:. 1;
        goto P_data ]
  | P_end ->
      [ branch (pn <:. 2) [ goto P_idle ] (* no CHK *);
        (* the sum fed every byte, the CHK too: sum + CHK = 2 CHK *)
        branch (value p_sum <>: plast +: plast) [ report Chk_bad; pone 0x1FF (* NAK *); goto P_idle ];
        report Cmd_ok;
        (* the host has until 3.5 ms after the CHK to answer, else ACK *)
        wait ~from:pc ~timeout:(cycles (char_len + 210_000)) ~else_:[ pone 0x100; report Acked; goto P_idle ] (has_data p_resp_len);
        goto P_reply ]
  | P_reply -> [ pop p_resp_len ~into:pn; goto P_send ]
  | P_send ->
      [ reset p_out;
        send ~from:pc ~at:response pl
          [ ch9 [ feed p_out [ stream p_resp ~words:pn ~keep:true ] ]; ch9 [ field (vdd @: (value p_out).:[7, 0]) ] ];
        goto P_ackwait ]
  | P_ackwait ->
      [ receive ~mark:pc ~at:(window (cycles 0) (cycles t_response)) ~else_:[ commit p_resp; report0 Vmc_silent; goto P_idle ] pl_rx
          [ ch9 ~else_:[ commit p_resp; report0 Framing; goto P_idle ] pchar ];
        branch (pb ==:. 0xAA) [ report0 Vmc_ret; goto P_send ] (* RET: the kept bytes again *);
        commit p_resp;
        branch (pb ==:. 0x00) [ report0 Vmc_ack; goto P_idle ];
        report0 Vmc_nak;
        goto P_idle ]

let%transaction serve = [ machine P_idle periph ]
let%process mdb_peripheral = [ serve ]

(* ---------------- VMC ---------------- *)
let%pin vtx = output
let%pin vrx = input
let vl = line ~tx:vtx ~bit_order:Lsb_first (Timing.period (cycles bit))
let vl_rx = line ~rx:vrx ~bit_order:Lsb_first (Timing.period (cycles bit))
let%param v_len = bits 8 (* command bytes, address byte included, CHK not *)
let%from_host v_cmd = bits 8 ~depth:40
let%to_host v_resp = bits 8 ~depth:40 (* response data bytes, CHK not *)
let%result v_count = bits 8 and v_single = bits 8
let%acc v_sum = sum_acc ~width:8 ()
let%anchor vc = anchor (* the start bit of the last character read *)

(* the response's data bytes, pushed to the host once the CHK is good *)
let%table v_buf = array ~len:36 (bits 8)

let%var vb = bits 8 and vmode = bits 1 and vn = bits 8 and vi = bits 8 and vret = bits 1

type verr = No_response | V_framing | V_chk_bad | Inter_byte
type vst = V_byte | V_chk | V_rfirst | V_rbyte | V_last | V_done

let vchar = [ feed v_sum [ field vb ]; field vmode ]
let vsend v = send ~from:vc ~at:response vl [ ch9 [ reserved (byte9 v) ] ]

let vmc = function
  | V_byte ->
      [ branch (vn ==:. 0) [ goto V_chk ];
        pop v_cmd ~into:vb;
        send vl [ ch9 [ feed v_sum [ field vb ]; reserved gnd ] ];
        vn := vn -:. 1;
        goto V_byte ]
  | V_chk -> [ send vl [ ch9 [ checksum v_sum; reserved gnd ] ]; goto V_rfirst ]
  | V_rfirst ->
      [ reset v_sum;
        receive ~mark:vc ~at:(window (cycles 0) (cycles t_response)) ~else_:[ fail No_response ] vl_rx [ ch9 ~else_:[ fail V_framing ] vchar ];
        branch vmode [ v_single := vb; v_count := zero 8; goto V_done ] (* ACK or NAK *);
        v_buf.%(zero 8) <- vb;
        vn := of_int ~width:8 1;
        goto V_rbyte ]
  | V_rbyte ->
      [ fresh;
        receive ~from:vc ~mark:vc ~at:next_char ~else_:[ fail Inter_byte ] vl_rx [ ch9 ~else_:[ fail V_framing ] vchar ];
        branch vmode [ goto V_last ];
        v_buf.%(vn) <- vb;
        vn := vn +:. 1;
        goto V_rbyte ]
  | V_last ->
      [ (* vb is the CHK, fed too: sum + CHK = 2 CHK *)
        branch (value v_sum <>: vb +: vb)
          [ branch vret [ vsend 0xAA; fail V_chk_bad ]; vret := vdd; vsend 0xAA (* RET *); goto V_rfirst ];
        v_count := vn;
        loop ~index:vi vn [ push v_resp v_buf.%(vi) ];
        vsend 0x00 (* ACK *) ]
  | V_done -> []

let%transaction command =
  [ reset v_sum;
    vret := gnd;
    v_single := zero 8;
    pop v_cmd ~into:vb;
    send vl [ ch9 [ feed v_sum [ field vb ]; reserved vdd ] ] (* the address byte, mode 1 *);
    vn := v_len -:. 1;
    machine V_byte vmc ]

let%transaction bus_reset = [ drive vtx low; hold (ms 100); drive vtx high; hold (ms 200) ]
let%process mdb_vmc = [ command; bus_reset ]
