(* PlayStation controller, the console's (host's) side: a poll.

   There is no public Sony document. Spec: nocash "PSX Specifications"
   (psx-spx, psx-spx.consoledev.net), sections "Controller and Memory Card
   Signals", "Controllers - Communication Sequence", "Controllers -
   Standard Digital/Analog Controllers":
   - signals: /SEL (ATT, select, low active), CLK, CMD (TX, console ->
     pad), DAT (RX, pad -> console, open collector with a pull-up), /ACK
     (pad -> console, low active);
   - "~250 kHz" (the kernel's standard rate): 4 us a bit, 2 us low, 2 us
     high; CLK high when idle; each bit is output on a falling edge and
     sampled on the following rising edge (SPI mode 3); "All bytes are sent
     LSB first";
   - after each byte but the last the pad pulls /ACK low for at least 2 us
     to request the next; the kernel times out if /ACK is not pulled low
     "within 100 us from the last SCK pulse" (and ignores /ACK in the first
     2-3 us after it);
   - poll: CMD 01 42 00 00 00 ..; reply Hi-Z, ID low byte, 5Ah, then the
     data. The ID's low nibble is the number of halfwords after the 2-byte
     header (01h..0Fh = 1..15, 00h = 16), its high nibble the type/mode:
     5A41h digital pad (1 halfword: the buttons), 5A73h analog (3), 5A79h
     DualShock2 with all inputs enabled (9), 5AF3h config mode (3).
   - in the poll, CMD bytes 3 and 4 are the DualShock's motor values
     (small, big) (psx-spx "Controllers - Vibration/Rumble Control"; spec
     caveat: the motor byte use is from memory, the page was not read that
     far).
   - the delay from /SEL's fall to the first clock is not given by psx-spx:
     20 us here (spec caveat, a value common in host implementations).
   1 cycle = 16.67 ns: 2 us = 120 cycles. *)
open Protodsl.Proto

type error = No_controller | Bad_reply

let%pin att = output and clk = output and cmd = output and dat = input and ack = input

(* SPI mode 3: [clocked ~sample:Rise ~idle:high] (proto.mli Timings: mode
   3); a bit is the low phase (CMD changes at the fall), then the high one,
   read at the rise. CMD idles high. *)
let psx = line ~tx:cmd ~rx:dat ~idle:high ~bit_order:Lsb_first (Timing.clocked ~sample:Rise ~idle:high clk ~t_low:(us 2) ~t_high:(us 2))

(* WORKAROUND: an output rests low when a transaction ends (proto.mli
   Pins), but /SEL must rest high (deselected), also after a [fail]. Made
   the tx of a line that idles high, so it rests high; the poll's end
   deselects it with a 1-bit send of a 1 (2 us). Direct form: a pin's own
   rest level ([let%pin att = output ~rest:high]). *)
let sel = line ~tx:att ~idle:high (Timing.period (us 2))

let%param motor_s = bits 8 and motor_l = bits 8
let%result id = bits 8 and nbytes = bits 6
let%to_host pad = bits 8 ~depth:32
let%var tx = bits 8 and b = bits 8 and i = bits 6

(* /ACK within 100 us of the byte's last rise (psx-spx); a fall edge, so
   the level left low by a slow pad's previous /ACK does not count. The
   send ends with its last bit's high phase, 2 us after that rise, so the
   timeout is 98 us. *)
let ack_or_fail = wait ~timeout:(us 98) ~else_:[ fail No_controller ] (falls ack)

type st = Data

let%transaction poll =
  [ drive att low;
    hold (us 20);
    send psx [ reserved (of_int ~width:8 0x01) ] (* the reply byte is Hi-Z *);
    ack_or_fail;
    tx := of_int ~width:8 0x42;
    send psx [ field tx ~into:id ];
    ack_or_fail;
    tx := zero 8;
    send psx [ field tx ~into:b ];
    branch (b <>: of_int ~width:8 0x5A) [ fail Bad_reply ];
    push pad id;
    (* halfwords: the ID's low nibble, 0 = 16; bytes = 2 x halfwords *)
    nbytes := mux2 (id.:[3, 0] ==: zero 4) (of_int ~width:6 32) (zero 1 @: id.:[3, 0] @: zero 1);
    i := zero 6;
    machine Data (function
      | Data ->
          [ tx := mux2 (i ==: zero 6) motor_s (mux2 (i ==: of_int ~width:6 1) motor_l (zero 8));
            ack_or_fail;
            send psx [ field tx ~into:b ];
            push pad b;
            i := i +: of_int ~width:6 1;
            branch (i <>: nbytes) [ goto Data ] ]);
    send sel [ reserved vdd ] ]

let%process psx_host = [ poll ]
let%program psx_board = chip [ place psx_host [ att => uo 0; clk => uo 1; cmd => uo 2; dat => ui 0; ack => ui 1 ] ]
let programs = [ ("psx_board", psx_board) ]
