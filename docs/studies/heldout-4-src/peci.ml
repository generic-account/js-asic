(* Intel PECI (Platform Environment Control Interface) originator.

   Spec: Intel's PECI 3.0 specification is not public (it is part of each
   processor's External Design Specification). Sources at hand:
   - [MCHP] Microchip DS00002372A "PECI Host Controller" data sheet
     (2017), Table 3-1 "PECI interface timings": tBIT 0.495..500 us
     (0.495..250 us driven by an originator); tH1 (high time of a 1)
     0.6..0.8 tBIT; tH0 (a 0) 0.2..0.4 tBIT; "tBIT limits apply equally to
     tBIT-A and tBIT-M" (the address and message timing negotiations);
     2.11.9: during the negotiation phases the host drives a "high pulse
     width" of tBIT/4 (PULSE = tBIT/4). 2.10: the client returns the FCS;
     the host checks it.
   - US patent 6 532 506 (Intel, "Communicating with devices over a bus
     and negotiating the transfer rate"): a self-clocked bus, every bit
     starting with a driven rising edge; in a negotiation pulse "both
     devices measure elapsed time from the start of the first pulse to the
     end of whichever pulse finishes last" (a slower client stretches it),
     and tBIT = 4 x that high time.
   - Linux drivers/peci (request.c): command codes and lengths, Ping
     (wl 0, rl 0), GetTemp 0x01 (wl 1, rl 2), WrPkgConfig 0xA5 (wl 6 +
     data, rl 1); controller/peci-aspeed.c: negotiation phases "1st bit
     of addr nego", "2nd bit of addr nego", "message nego".
   - The FCS: CRC-8 x^8 + x^2 + x + 1 (Intel's patent text as quoted by
     search results: "C(x) = x8 + x2 + x1 + 1").
   From memory (spec caveat, not confirmed in those sources): the
   message is ATN (two '0' bits), address (8 bits), MTN (one bit, the
   message timing negotiation), write length, read length, the write
   bytes (command first), the write FCS (driven by the client, over
   address, lengths and write bytes), the read bytes (driven by the
   client), the read FCS (over the read bytes); MSB first; the CRC
   initial value 0; the Assured Write FCS (AW FCS) is the CRC-8 of the
   bytes before it with its MSB inverted (crc xor 0x80), sent as the last
   write byte; a client that gets a bad AW FCS returns a bad write FCS
   ("aborts the FCS"); the bus idles low; client read bits: the
   originator drives each rising edge and the first quarter, the client
   keeps the bus high to 3/4 for a 1; a message ends with >= 2 tBIT of
   idle. CPU 0 is at address 0x30.

   WIRING (a workaround): PECI is active high and wired-OR (whoever
   drives high wins); the chip's pins are wired-AND (open drain, low
   wins). The chip pin [peci] is the PECI wire through an inverting
   open-drain level shifter (PECI runs at Vtt ~1 V anyway): chip low =
   PECI high. The language has no wired-OR (high-wins) pin kind.

   WORKAROUND (the probed feature): the bit time is a run-time value (a
   param, then the message timing negotiation's measurement), and a
   Timing.pulses symbol is constant segments only. So each PECI bit is
   4 NRZ bits of a quarter tBIT on a [period] line with a run-time
   period: a PECI 1 is chip 0001 (high 3/4), a 0 chip 0111 (high 1/4),
   bytes expanded by a 16-entry table; a client bit is the first quarter
   driven (chip 0), then the client's three quarters, read in the third
   (0.5 tBIT + 3 cycles: a by_receiver bit is read >= 3 cycles after its change). The FCS is a 256-entry table CRC in steps
   (the CRC of the PECI bits, not of the expanded wire bits).

   1 cycle = 16.67 ns. Quarter q >= 8 cycles: tBIT >= 32 cycles =
   0.533 us (1.875 MHz; the spec's fastest 0.495 us is 29.7 cycles). *)
open Protodsl.Proto

type err = Bad_write_fcs | Bad_read_fcs | Stuck_high

let%pin peci = open_drain (* through the inverting shifter: low = PECI high *)

let%param addr = bits 8 and wl = bits 8 and rl = bits 8
let%param q = bits 16 (* the originator's quarter bit time, cycles (>= 8) *)
let%param aw = bits 1 (* 1: the last write byte is the AW FCS, made here *)
let%from_host wr = bits 8 ~depth:16 (* command and data bytes (wl, or wl - 1 with aw) *)
let%to_host rd = bits 8 ~depth:16
let%result tbit_m = bits 18 (* the negotiated message bit time, cycles *)
let%result fcs_w = bits 8 (* the write FCS the client returned *)

let%var q3 = bits 18 and qm = bits 16 and th = bits 16 and w32 = bits 32 and wb = bits 32 and wc = bits 32
let%var nw = bits 5 and nr = bits 5 and b = bits 8 and b2 = bits 8 and crc = bits 8 and i = bits 8 and fb = bits 1 and rf = bits 8
let%var f0 = bits 1 and f1 = bits 1 and f2 = bits 1 and f3 = bits 1
let%var f4 = bits 1 and f5 = bits 1 and f6 = bits 1 and f7 = bits 1
let fs = [ f0; f1; f2; f3; f4; f5; f6; f7 ]

(* a nibble's 4 PECI bits (MSB first) as 16 chip bits: 1 -> 0001, 0 -> 0111 *)
let%table expand =
  table ~width:16
    (List.init 16 (fun n -> List.fold_left (fun a k -> (a lsl 4) lor (if (n lsr (3 - k)) land 1 = 1 then 0b0001 else 0b0111)) 0 [ 0; 1; 2; 3 ]))

(* the write bytes, expanded, and the read bytes: worked out before and
   after the message, since a run between two bytes has one quarter bit
   (less the read point) at the fastest rate *)
let%table warr = array ~len:16 (bits 32)
let%table rarr = array ~len:16 (bits 8)

(* crc := crc8(crc, x), MSB first, init 0, bit by bit (a 256-entry table
   lookup costs a 255-case mux, ~255 cycles a byte; this, ~40) *)
let crc_in x =
  seq
    [ b2 := x;
      loop (of_int ~width:4 8)
        [ fb := crc.:(7) ^: b2.:(7);
          crc := (crc.:[6, 0] @: gnd) ^: mux2 fb (of_int ~width:8 0x07) (zero 8);
          b2 := b2.:[6, 0] @: gnd ] ]

let expand_of x = expand.%(x.:[7, 4]) @: expand.%(x.:[3, 0])

let qmin = 52 (* the runs between bytes need ~40 cycles of a quarter (interpreter) *)
let line_of x = line ~tx:peci ~rx:peci (Timing.period ~sample:(cycles 3) (cycles_of ~min:(cycles qmin) x))
let la = line_of q (* the address part, at the originator's own rate *)
let lm = line_of qm (* after the message timing negotiation *)

(* a client-driven byte: per bit, the first quarter ours (chip 0 = high),
   then the client's: read in the third quarter (chip 0 = PECI 1) *)
let client_byte l = send l (List.concat_map (fun f -> [ reserved gnd; skip (of_int ~width:2 1); by_receiver [ field f ]; skip (of_int ~width:2 1) ]) fs)
let client_value = ~:(concat_msb fs)

type st = Header | Write | Wfcs | Read | Rfcs | Done

let%transaction message =
  [ (* before the message: the write bytes taken (a [peek] would leave
       them for a retry, but has no barrel lowering), the write FCS, the
       bytes expanded *)
    crc := zero 8;
    crc_in addr;
    crc_in wl;
    crc_in rl;
    (* at most 16 write and read bytes (the arrays; WrPkgConfig is 10,
       GetDIB reads 8): a 5-bit count keeps the loops short to time *)
    nw := mux2 (wl >:. 16) (of_int ~width:5 16) wl.:[4, 0];
    nr := mux2 (rl >:. 16) (of_int ~width:5 16) rl.:[4, 0];
    loop ~index:i nw
      [ branch ((aw ==: vdd) &: (i +:. 1 ==: wl)) [ b := crc ^: of_int ~width:8 0x80 ] ~else_:[ pop wr ~into:b ];
        crc_in b;
        warr.%(i) <- expand_of b ];
    w32 := expand_of addr;
    wb := expand_of wl;
    wc := expand_of rl;
    (* WORKAROUND (barrel): a hold between this work and the first send
       (the checker otherwise counts the work against the port's one
       queued item: set 3 gap 1) *)
    hold (cycles 2);
    (* ATN: two '0' bits; the address *)
    send la [ reserved (of_int ~width:8 0x77); field w32 ];
    (* MTN: we drive the first quarter high and let go; the client may
       hold it longer. th: from the send's end (its read point) to the
       bus seen low again *)
    send la [ reserved gnd ];
    wait (is peci high) ~elapsed:th ~timeout:(us 1000) ~else_:[ fail Stuck_high ];
    (* the high time is th - 1 (bench-calibrated: from the read point 3
       cycles in, the low seen 2 cycles late, the wait's own cycle); at
       least q *)
    qm := mux2 (th -:. 1 <: q) q (th -:. 1);
    tbit_m := qm @: zero 2;
    (* the MTN bit lasts 4 x the high time: the 3 quarters after it,
       less the run here (bench-calibrated) *)
    q3 := (uresize qm 17 @: gnd) +: uresize qm 18;
    q3 := q3 -:. 27;
    hold (cycles_of ~min:(cycles 4) q3);
    i := zero 8;
    machine Header (function
      | Header ->
          [ send lm [ field wb; field wc ]; goto Write ]
      | Write ->
          [ branch (i ==: wl) [ goto Wfcs ];
            w32 := warr.%(i);
            i := i +:. 1;
            send lm [ field w32 ];
            goto Write ]
      | Wfcs ->
          [ client_byte lm;
            branch (client_value <>: crc) [ fcs_w := client_value; fail Bad_write_fcs ];
            fcs_w := client_value;
            i := zero 8;
            goto Read ]
      | Read ->
          [ branch (i ==: rl) [ goto Rfcs ];
            client_byte lm;
            rarr.%(i) <- client_value;
            i := i +:. 1;
            goto Read ]
      | Rfcs -> [ branch (rl <>:. 0) [ client_byte lm; rf := client_value ]; goto Done ]
      | Done ->
          [ (* >= 2 tBIT idle before the next message; the read bytes go to the host, the read FCS
               is checked *)
            crc := zero 8;
            loop ~index:i nr [ b := rarr.%(i); push rd b; crc_in b ];
            branch ((rl <>:. 0) &: (rf <>: crc)) [ fail Bad_read_fcs ];
            hold (cycles_of (qm @: zero 3)) ]) ]

let%process peci_originator = [ message ]
let%program peci_board = chip [ place peci_originator [ peci => uio 0 ] ]
let programs = [ ("peci_board", peci_board) ]
