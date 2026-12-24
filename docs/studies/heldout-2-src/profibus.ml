(* PROFIBUS DP slave (IEC 61158-3-3/-4-3 type 3 FDL, as EN 50170 vol. 2)
   at 12 Mbaud over RS-485, and a test master.

   UART character: start 0, 8 data LSB first, even parity, stop 1 (11 bits).
   The characters of a telegram follow with no idle between them.

     SD1  10 DA SA FC FCS 16                     (no data)
     SD2  68 LE LEr 68 DA SA FC DU... FCS 16      (LE = LEr = 4..249 = 3 + data)
     SD3  A2 DA SA FC DU[8] FCS 16
     SD4  DC DA SA                                 (token)
     SC   E5                                       (short acknowledge)

   FCS = sum mod 256 of DA SA FC DU. Before a request there are at least
   TSYN = 33 idle bits; the responder answers after its TSDR (>= 11 bits).

   12 Mbaud = 5 cycles a bit at 60 MHz, exactly. de drives the
   transceiver's DE (and /RE inverted on the board), tx and rx its D and R.

   WORKAROUND (barrel speed): a [chars] receive costs ~13 ops a character
   on the barrel (framing and parity are software on the returned word),
   which fits at 6 cycles a bit, not 5. So only the start delimiter is a
   [chars] (its start bit's fall syncs the grid exactly); the rest of the
   telegram is read as raw 11-bit character words on the same grid (no idle
   is allowed between characters), with CAN-style resync (1 cycle) on every
   falling edge, and start, stop and parity are checked in software after
   the telegram (fixed fields), or by the host (SD2 data units, which go to
   the host as raw 11-bit words). *)
open Protodsl.Proto

let%pin tx = output and de = output
let%pin rx = input

let%param address = bits 7
let%param tsdr = bits 16 (* min station delay in cycles, >= 55 (11 bits) *)

(* data units of SD2 telegrams to us, raw 11-bit characters (the host checks
   their start, parity, stop and the FCS); then an event word *)
let%to_host rx_data = bits 11 ~depth:256
let%to_host events = bits 24 (* code(4) sd kind(4) fc(8) sa(8) *)

(* the host's prepared response: header word len(8) @: data sum(8), then
   len data bytes. With none ready the slave answers SC. *)
let%from_host resp_head = bits 16
let%from_host resp_data = bits 8 ~depth:256

let%var sd = bits 8
let%var w1 = bits 11 and w2 = bits 11 and w3 = bits 11 and w4 = bits 11 and w5 = bits 11 and w6 = bits 11 and w7 = bits 11
let%var w8 = bits 11 and w9 = bits 11 and w10 = bits 11 and w11 = bits 11 and w12 = bits 11 and w13 = bits 11
let%var da = bits 8 and sa = bits 8 and fc = bits 8 and fcs = bits 8 and ed = bits 8 and le = bits 8 and sum = bits 8
let%var bad = bits 1 and par = bits 1 and n = bits 8
let%var rlen = bits 8 and rsum = bits 8 and oda = bits 8 and osa = bits 8 and ofc = bits 8

type ev = Ok_sd1 | Ok_sd2 | Ok_sd3 | Token | Sc_seen | Fcs_bad | Char_bad | Le_bad | Ed_bad | Sd_bad

let report e kind = push events (code e ~width:4 @: of_int ~width:4 kind @: fc @: sa)

(* sending: plain chars; receiving: raw words with resync *)
let pb = line ~tx ~rx ~bit_order:Lsb_first (Timing.period (cycles 5))
let pbr = line ~tx ~rx ~bit_order:Lsb_first (Timing.period ~sample:(cycles 2) ~resync:(cycles 1) (cycles 5))

type state = Sync | Request | Check1 | Check2 | Check3 | Respond | Answer_sc | Answer_sd2 | Answer_status | Bad

let c items = chars ~parity:`Even ~stop:1 ~else_:[ goto Bad ] items

(* a raw character: start 0, stop 1, even parity over data and parity *)
let byte w = w.:[8, 1]
let check1 w =
  seq [ par := reduce ~f:( ^: ) (List.init 9 (fun i -> w.:[i + 1, i + 1]));
        par := par |: w.:[0, 0];
        branch (par |: ~:(w.:[10, 10])) [ bad := vdd ] ]
let check ws = seq (List.map check1 ws)

let request =
  receive pbr
    [ c [ field sd ];
      (* every telegram but SC has 2 more characters; SC's 2 words read
         idle, inside the 33-bit TSYN before the next request *)
      field w1;
      field w2;
      branch (sd ==:. 0x68)
        [ field w3; field w4; field w5; field w6; stream rx_data ~words:(byte w1 -:. 3); field w7; field w8 ]
        ~else_:
          [ branch (sd ==:. 0x10) [ field w3; field w4; field w5 ]
              ~else_:
                [ branch (sd ==:. 0xA2) [ field w3; field w4; field w5; field w6; field w7; field w8; field w9; field w10; field w11; field w12; field w13 ] ] ] ]

let ours = ((da &:. 0x7F) ==: (gnd @: address)) |: ((da &:. 0x7F) ==:. 0x7F)

(* TSDR, DE high, the response, then DE low after the last stop bit: the
   steps after a send start at its last read, mid stop bit. *)
let respond frame = seq [ hold (cycles_of ~min:(cycles 55) tsdr); drive de high; hold (cycles 1); send pb frame; hold (cycles 3); drive de low ]

let slave = function
  | Sync -> [ wait (stable (is rx high) ~for_:(cycles 165)) (* TSYN *); bad := gnd; goto Request ]
  | Request ->
      [ request;
        branch (sd ==:. 0xE5) [ report Sc_seen 0; goto Sync ];
        branch (sd ==:. 0xDC) [ da := byte w1; sa := byte w2; check [ w1; w2 ]; report Token 4; goto Sync ];
        branch (sd ==:. 0x10) [ goto Check1 ];
        branch (sd ==:. 0x68) [ goto Check2 ];
        branch (sd ==:. 0xA2) [ goto Check3 ];
        report Sd_bad 0;
        goto Sync ]
  | Check1 ->
      [ da := byte w1; sa := byte w2; fc := byte w3; fcs := byte w4; ed := byte w5;
        check [ w1; w2; w3; w4; w5 ];
        branch bad [ report Char_bad 1; goto Sync ];
        branch (ed <>:. 0x16) [ report Ed_bad 1; goto Sync ];
        branch (~:ours) [ goto Sync ];
        sum := da +: sa +: fc;
        branch (sum <>: fcs) [ report Fcs_bad 1; goto Sync ];
        report Ok_sd1 1;
        (* FDL status request (FC low nibble 9): answer SD1 *)
        branch (fc.:[3, 0] ==:. 9) [ goto Answer_status ];
        goto Respond ]
  | Check2 ->
      (* GAP: the FCS over the streamed data units is a sum; crc cannot
         sum, and a stream's words never reach the steps. The host checks
         it (and the data characters) from rx_data. *)
      [ le := byte w1; da := byte w4; sa := byte w5; fc := byte w6; fcs := byte w7; ed := byte w8;
        check [ w1; w2; w3; w4; w5; w6; w7; w8 ];
        branch bad [ report Char_bad 2; goto Sync ];
        branch ((le <>: byte w2) |: (byte w3 <>:. 0x68) |: (le <:. 4) |: (le >:. 249)) [ report Le_bad 2; goto Sync ];
        branch (ed <>:. 0x16) [ report Ed_bad 2; goto Sync ];
        branch (~:ours) [ goto Sync ];
        report Ok_sd2 2;
        goto Respond ]
  | Check3 ->
      [ da := byte w1; sa := byte w2; fc := byte w3; fcs := byte w12; ed := byte w13;
        check [ w1; w2; w3; w4; w5; w6; w7; w8; w9; w10; w11; w12; w13 ];
        branch bad [ report Char_bad 3; goto Sync ];
        branch (ed <>:. 0x16) [ report Ed_bad 3; goto Sync ];
        branch (~:ours) [ goto Sync ];
        sum := da +: sa +: fc +: byte w4 +: byte w5 +: byte w6;
        sum := sum +: byte w7 +: byte w8 +: byte w9 +: byte w10 +: byte w11;
        branch (sum <>: fcs) [ report Fcs_bad 3; goto Sync ];
        report Ok_sd3 3;
        goto Respond ]
  | Respond ->
      [ (* the response mirrors the addresses (and the SAP extension bits) *)
        oda := sa;
        osa := da;
        branch (has_data resp_head) [ goto Answer_sd2 ] ~else_:[ goto Answer_sc ] ]
  | Answer_sc -> [ respond [ c [ reserved (of_int ~width:8 0xE5) ] ]; goto Sync ]
  | Answer_status ->
      [ oda := sa;
        osa := da;
        ofc := of_int ~width:8 0x00 (* slave station, not ready for FDL *);
        sum := sa +: da;
        respond [ c [ reserved (of_int ~width:8 0x10); field oda; field osa; field ofc; field sum; reserved (of_int ~width:8 0x16) ] ];
        goto Sync ]
  | Answer_sd2 ->
      [ pop resp_head ~into:(rlen @: rsum);
        n := rlen +:. 3;
        ofc := of_int ~width:8 0x08 (* response: data low *);
        sum := oda +: osa +: ofc +: rsum;
        respond
          [ c [ reserved (of_int ~width:8 0x68); field n; field n; reserved (of_int ~width:8 0x68); field oda; field osa; field ofc;
                stream resp_data ~words:rlen; field sum; reserved (of_int ~width:8 0x16) ] ];
        goto Sync ]
  | Bad -> [ report Char_bad 0; goto Sync ]

let%transaction serve = [ machine Sync slave ]
let%process dp_slave = [ serve ]

(* ---------------- test master: one request, then the response ---------------- *)
let%pin mtx = output and mde = output
let%pin mrx = input
let mline = line ~tx:mtx ~rx:mrx ~bit_order:Lsb_first (Timing.period (cycles 5))
let mliner = line ~tx:mtx ~rx:mrx ~bit_order:Lsb_first (Timing.period ~sample:(cycles 2) ~resync:(cycles 1) (cycles 5))
let%param m_da = bits 8 and m_fc = bits 8 and m_len = bits 8 and m_sum = bits 8
let%from_host m_out = bits 8 ~depth:256
let%to_host m_in = bits 11 ~depth:256 (* the response after its SD, raw *)
let%var m_le = bits 8 and m_fcs = bits 8 and m_sd = bits 8 and m_w1 = bits 11
let%result m_got = bits 9 and m_first = bits 8

type merr = No_answer | Bad_char

let mc items = chars ~parity:`Even ~stop:1 ~else_:[ fail Bad_char ] items

let%transaction srd =
  [ m_le := m_len +:. 3;
    m_fcs := m_da +:. 2 +: m_fc +: m_sum (* SA = 2 *);
    hold (cycles 170) (* TSYN *);
    drive mde high;
    hold (cycles 1);
    send mline
      [ mc [ reserved (of_int ~width:8 0x68); field m_le; field m_le; reserved (of_int ~width:8 0x68); field m_da; reserved (of_int ~width:8 2); field m_fc;
             stream m_out ~words:m_len; field m_fcs; reserved (of_int ~width:8 0x16) ] ];
    hold (cycles 3);
    drive mde low;
    receive mliner
      [ mc [ field m_sd ];
        (* SD2: LE, then LEr SD2 DA SA FC DU FCS ED = LE + 4 more; SC: none *)
        branch (m_sd ==:. 0x68) [ field m_w1; stream m_in ~words:(m_w1.:[8, 1] +:. 4) ] ];
    m_first := m_sd;
    m_got := gnd @: m_w1.:[8, 1] ]

let%process dp_master = [ srd ]

let%program profibus_board =
  chip ~engines:Chip.[ times 2 full ]
    [ place dp_slave [ tx => uo 0; de => uo 1; rx => ui 0 ]; place dp_master [ mtx => uo 2; mde => uo 3; mrx => ui 1 ] ]

let programs = [ ("profibus", profibus_board) ]
