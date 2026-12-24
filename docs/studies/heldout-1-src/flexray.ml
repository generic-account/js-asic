(* FlexRay (FlexRay Communications System Protocol Specification v2.1 rev A,
   ch. 3 coding/decoding, ch. 4 frame format), one channel (A), 10 Mbit/s:
   a bit is 100 ns, 6 cycles. Pins: an RxD/TxD/TxEN bus driver (TxD high =
   idle/recessive, TxEN low = drive).

     frame on the wire, MSB first:
       TSS: low, gdTSSTransmitter bits (3..15)       FSS: one high bit
       each byte: BSS (high, low) then its 8 bits    FES: low, high
     header (5 bytes): reserved, payload preamble, null frame, sync, startup,
       frame ID (11) | payload length (7, in 2-byte words) | header CRC (11)
       | cycle count (6)
     payload: 2 x length bytes; then the frame CRC (3 bytes)
     header CRC: x^11+x^9+x^8+x^7+x^2+1 (0x385), init 0x1A, over sync,
       startup, frame ID, length (20 bits); the host computes it for its
       frames (spec 4.5.2: "calculated by the host").
     frame CRC: 0x5D6DCB, init 0xFEDCBA on channel A, over header + payload.
     A receiver strobes each bit at sample 5 of 8 and re-aligns on every
     BSS's falling edge.

   BSS as chars: a chars character is 0, 8 bits, 1; back to back they give
   "1 0 byte" before every byte but the first, and the [crc] around them
   sees only the data bits, as FlexRay's CRCs do. So the frame is TSS, FSS,
   the first BSS's high bit, then chars over crc over the bytes. The chars
   reader resyncs on each start bit's fall: FlexRay's BSS edge.
   GAP (TX end): chars always ends with a stop 1, so after the last CRC
   byte the wire has 1, 0, 1 instead of FES 0, 1 (one bit too many): not
   compliant. Variant [send_frame_hostcoded]: the host codes the bytes as
   10-bit BSS+byte symbols and appends the frame CRC (chip: TSS, FSS, FES).
   GAP (header CRC): a crc may not be inside another non-parity crc, so the
   receiver does not check the header CRC; it pushes it for the host.
   GAP (node): no time base for the communication cycle (macroticks, static
   slots, clock synchronisation, startup); the host starts each send in
   its slot. *)
open Protodsl.Proto

let p = match Sys.getenv_opt "P" with Some s -> int_of_string s | None -> 6

let%pin txd = output and txen = output
let%pin rxd = input

let fr = line ~tx:txd ~idle:high (Timing.period (cycles p))
(* the chars reader re-aligns on every BSS fall, which is FlexRay's own
   bit synchronisation (no ~resync: that needs tx on the line) *)
let fr_rx = line ~rx:rxd (Timing.period (cycles p))
let frame_crc ?ok items = crc ~width:24 ~poly:0x5D6DCB ~init:0xFEDCBA ?ok items
let tss = reserved (zero 9)

(* ---------------- Transmitter ---------------- *)

let%param hdr = bits 40 (* the 5 header bytes, header CRC included (the host's) *)
let%param words = bits 7 (* payload length, 2-byte words; = hdr bits 17..23 *)
let%from_host tx_payload = bits 16 ~depth:127

let%transaction send_frame =
  [ drive txen low;
    send fr [ tss; reserved vdd (* FSS *); reserved vdd (* BSS high *);
              chars ~stop:1 [ frame_crc [ field hdr; stream tx_payload ~words ] ];
              reserved gnd; reserved vdd (* FES, after chars' last stop 1: one bit too many *) ];
    drive txen high ]

let%param symbols = bits 9 (* BSS+byte symbols the host pushed: 5 + 2 x length + 3 *)
let%from_host tx_symbols = bits 10 ~depth:262

let%transaction send_frame_hostcoded =
  [ drive txen low;
    send fr [ tss; reserved vdd (* FSS *); stream tx_symbols ~words:symbols; reserved gnd; reserved vdd (* FES *) ];
    drive txen high ]

let%process flexray_tx = [ send_frame; send_frame_hostcoded ]

(* ---------------- Receiver ---------------- *)

let%to_host rx_payload = bits 16 ~depth:127
let%to_host rx_frames = bits 26 (* crc ok, FES ok, header CRC (11), cycle (6), length (7) *)
let%to_host rx_headers = bits 16 (* reserved, ppi, nf, sync, startup, frame id *)
let%var h_id = bits 16 and h_len = bits 7 and h_crc = bits 11 and h_cyc = bits 6 and crc_ok = bits 1 and fes_ok = bits 1 and stops_ok = bits 1

(* channel idle: 11 bits high *)
let idle = stable (is rxd high) ~for_:(cycles (11 * p))

type st = Idle | Frame | Report

(* RX WORKAROUND (end): the FES low is read as the last character's stop
   bit. With [~ok] and no [~else_], a stop read as 0 only clears [stops_ok]
   and the frame goes on, so the crc's ok is stored and FES's high bit is
   read next. A good frame: crc_ok, stops_ok = 0 (that last stop), FES high.
   (With an [~else_] on the stop, the crc's ok is lost: the transfer ends
   at the stop bit before the crc result is stored.)
   GAP: a BSS error inside the frame also clears stops_ok; only the CRC
   tells it apart. *)
let%transaction receive_frames =
  [ machine Idle (function
      | Idle -> [ wait idle; wait (falls rxd) (* TSS *); wait (rises rxd) (* FSS *); goto Frame ]
      | Frame ->
          [ fes_ok := gnd;
            receive fr_rx
              [ chars ~stop:1 ~ok:stops_ok
                  [ frame_crc ~ok:crc_ok [ field h_id; field h_len; field h_crc; field h_cyc; stream rx_payload ~words:h_len ] ];
                expect vdd ~else_:[ goto Report ] (* FES high *) ];
            fes_ok := ~:stops_ok;
            goto Report ]
      | Report ->
          [ push rx_headers h_id;
            push rx_frames (crc_ok @: fes_ok @: h_crc @: h_cyc @: h_len);
            goto Idle ]) ]

let%process flexray_rx = [ receive_frames ]

let%program flexray_board = chip [ place flexray_tx [ txd => uo 0; txen => uo 1 ]; place flexray_rx [ rxd => ui 0 ] ]
let programs = [ ("flexray", flexray_board) ]
