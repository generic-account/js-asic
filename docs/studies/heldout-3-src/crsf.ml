(* TBS Crossfire (CRSF): the TX module's side of the handset <-> module
   link: it takes the handset's RC frames and answers each with a
   telemetry frame in the gap before the next one.

   From the TBS CRSF specification (github.com/tbs-fpv/tbs-crsf-spec,
   "CRSF protocol"), as I recall it:
   - line: 420000 baud, 8N1, LSB first, one wire, half duplex (the
     handset drives its frame, then releases the wire; the module then
     answers); idle high;
   - frame: [sync/address] [len] [type] [payload] [CRC8]; len counts
     type + payload + CRC (2..62, a frame is at most 64 bytes); the CRC
     is CRC-8/DVB-S2 (poly 0xD5, init 0, MSB first over each byte's
     value) of type and payload;
   - addresses: EE the transmitter module (the handset's frames to it),
     EA the radio/handset (the module's answers), C8 the flight
     controller;
   - RC_CHANNELS_PACKED (type 16): 22 bytes, 16 channels x 11 bits;
     LINK_STATISTICS (type 14): 10 bytes;
   - timing: the handset sends an RC frame every packet period (4 ms at
     250 Hz, or as the module asks); the module's answer starts after the
     handset's frame and ends before the next one.
   Turnaround here: the answer's first start bit 20 us (8 bit times)
   after the RC frame's last stop bit; a frame of up to 64 bytes then
   ends 1.5 ms later, well inside a 4 ms period.

   420 kbaud is 142.86 cycles a bit at 60 MHz; the line runs at 143
   cycles (419.58 kbaud, -0.1 %, inside a UART's tolerance). *)
open Protodsl.Proto

(* WORKAROUND (barrel): the one wire on two chip pins, tied on the board:
   crsf_tx drives it (released when not sending; a pull-up idles it high),
   crsf_rx reads it. On one pin (tx and rx the same port) the barrel
   checker finds the answer's first item 225 cycles late after the
   receive (it counts the ops before the turnaround hold as after it);
   on two ports there is no junction. *)
let%pin crsf_tx = inout
let%pin crsf_rx = input

let l = line ~tx:crsf_tx ~rx:crsf_rx ~idle:released ~bit_order:Lsb_first (Timing.period (cycles 143))

(* The handset's frames to this module: the payload bytes to the host,
   then [type @: crc] on frames. The answer: its type, payload and CRC
   bytes from the host (plen: the payload's length). *)
let%to_host payload = bits 8 ~depth:64
let%to_host frames = bits 16
let%to_host status = bits 8
let%from_host reply = bits 8 ~depth:64
let%param plen = bits 8

let%var b = bits 8 and n = bits 8 and len = bits 8 and typ = bits 8

type ev = Other_frame | Framing | No_reply | Replied

let report e = push status (code e ~width:8)

(* GAP (G-CRCORDER): the CRC unit takes a frame's bits in wire order
   (here LSB first); CRSF's CRC-8 is MSB first over each byte's value, so
   [crc] cannot check it. In software it is 9 steps a byte; between two
   characters at 420 kbaud that is late (engine: 80 cycles of work, the
   next start bit due in 72; barrel: 865 cycles late), so WORKAROUND:
   the host checks the CRC (it gets type, payload and CRC) and sends the
   answer's CRC with the answer. *)

type st = Hunt | Bad

let module_side = function
  | Hunt ->
      [ n := plen +:. 2;
        (* a frame starts after the wire has been idle (the gap between
           frames: more than two characters) *)
        wait (stable (is crsf_rx high) ~for_:(us 50));
        receive l
          [ chars ~stop:1 ~else_:[ goto Bad ]
              [ expect (of_int ~width:8 0xEE) ~else_:[ report Other_frame; goto Hunt ];
                field len;
                field typ;
                (* len counts type + payload + CRC. GAP: a frame cannot leave
                   on a bad len (2..62) except by an item's else_; a len
                   under 2 wraps the count: the host sees a junk frame *)
                stream payload ~words:(len -:. 2);
                field b ] ];
        push frames (typ @: b);
        branch (typ <>:. 0x16) [ report Other_frame; goto Hunt ];
        branch (~:(has_data reply ~words:n)) [ report No_reply; goto Hunt ];
        seq
          [ (* the turnaround: 20 us after the frame's end. The CRC byte's
               receive ends about 1 us before the wire's end (its stop bit's
               read, and the runs since: measured 17.8 us with an 18.8 us hold) *)
            hold (ns 21_000);
            send l [ chars ~stop:1 [ reserved (of_int ~width:8 0xEA); field n; stream reply ~words:n ] ];
            report Replied ];
        goto Hunt ]
  | Bad -> [ report Framing; goto Hunt ]

let%transaction serve = [ machine Hunt module_side ]
let%process crsf_module = [ serve ]
let%program crsf_board = chip [ place crsf_module [ crsf_tx => uio 0; crsf_rx => ui 0 ] ]
let programs = [ ("crsf_board", crsf_board) ]
