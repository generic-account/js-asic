(* Oregon Scientific 433.92 MHz weather sensors, protocol v2.1 (P. Ejeklint,
   "Oregon Scientific RF Protocol Description", v1.0 2007, sections
   "Version 2.1", "Message layout", "Checksum"; the rtl_433 decoder agrees):
   a transmitter (sensor) and a receiver, on one chip, at the OOK level
   (the RF module's data pin: high = carrier on).

   - Manchester at 1024 Hz: a Manchester bit is 1/1024 s = 976.5625 us =
     58593.75 cycles; here 58592 (-0.003 %): the barrel port times lines
     this slow in 16-cycle ticks (hw/src/tport.ml, the tick select), so a
     multiple of 16 is exact on the chip too.
   - every data bit is sent twice, first inverted, then as is: data b ->
     Manchester bits (~b, b). With the DSL's Manchester (IEEE: 1 = low then
     high) the preamble's Manchester bits read 0 1 0 1 ... and the sync
     nibble 1 0 0 1 1 0 0 1, i.e. the bytes 0x55.. 0x99 rtl_433 matches.
   - preamble: 16 data 1s (32 Manchester bits); sync nibble 0xA; then the
     message, in nibbles, each LSB first: sensor ID (4 nibbles), channel,
     rolling code (2), flags, the sensor's data nibbles (BCD, LSD first),
     then the checksum: the 8-bit sum of the nibbles after the sync, low
     nibble first.
   - the message length depends on the sensor ID; here a param.

   WORKAROUNDS (dsl-v4):
   - the doubled bits are written by hand: the sender expands each nibble
     into 8 Manchester bits (a concatenation of selects); the reader reads 8
     Manchester bits per nibble and picks the odd ones, checking the even
     ones are their complements in software.
   - the nibble sum is a software sum, per nibble, between transfers that
     continue the grid. *)
open Protodsl.Proto

let t_bit = cycles 58_592 (* 1/1024 s, in 16-cycle ticks *)

(* ---------------- Transmitter ---------------- *)

let%pin rf_out = output (* to the OOK transmitter: high = carrier on *)
let%param tx_len = bits 5 (* nibbles after the sync, checksum excluded *)
let%from_host tx_nibs = bits 4
let%var nib = bits 4 and sum = bits 8 and m8 = bits 8 and m16 = bits 16 and k = bits 5

let rf = line ~tx:rf_out ~idle:low ~bit_order:Lsb_first ~coding:Manchester (Timing.period t_bit)

(* a nibble's 8 Manchester bits, wire order from bit 0: ~n0 n0 ~n1 n1 ... *)
let dbl n = concat_msb (List.concat_map (fun i -> [ n.:(i); ~:(n.:(i)) ]) [ 3; 2; 1; 0 ])

type tx_state = Preamble | Nibble | Check

let%transaction send_msg =
  [ sum := zero 8;
    k := tx_len;
    machine Preamble (function
      | Preamble ->
          [ send rf
              [ reserved (of_int ~width:16 0xAAAA); reserved (of_int ~width:16 0xAAAA) (* 16 data 1s: Manchester 0 1 0 1 .. *);
                reserved (of_int ~width:8 0x99) (* sync 0xA: data 0 1 0 1 *) ];
            goto Nibble ]
      | Nibble ->
          (* only a run between: each send continues the grid *)
          [ pop tx_nibs ~into:nib;
            sum := sum +: uresize nib 8;
            m8 := dbl nib;
            send rf [ field m8 ];
            k := k -:. 1;
            branch (k ==:. 0) [ goto Check ];
            goto Nibble ]
      | Check -> [ m16 := dbl sum.:[7, 4] @: dbl sum.:[3, 0]; send rf [ field m16 ] ]) ]

let%process oregon_tx = [ send_msg ]

(* ---------------- Receiver ---------------- *)

let%pin rf_in = input (* from the OOK receiver *)
let%param rx_len = bits 5 (* nibbles after the sync, checksum included: 4 .. 18 *)
let%to_host rx_nibs = bits 8 ~depth:20 (* a whole message (pushed as it is decoded, at once); kind(2) 00 nib(4): kind 0 nibble, 1 end ok, 2 bad checksum, 3 bad doubling *)
let max_nibs = 18

let%var raw = bits (8 * max_nibs) and rbits = bits 8 and rn = bits 4 and re = bits 4 and rsum = bits 8 and csum = bits 8 and rlen2 = bits 5 and ri = bits 5

type rx_error = Bad_doubling

let rf_rx = line ~rx:rf_in ~bit_order:Lsb_first ~coding:Manchester (Timing.period t_bit)

(* the last 16 Manchester bits before the message: the preamble's last 4
   data 1s (0 1 0 1 0 1 0 1) and the sync (1 0 0 1 1 0 0 1), bit 0 first *)
let hunt = of_int ~width:16 0x99AA

(* WORKAROUND (barrel): the message is one frame of 8 Manchester bits a
   nibble, decoded after it ends. Per-nibble receives that continue the
   grid with the decoding between them build for the engine but not for
   the barrel (checker and compiler: "the first item after the transfer
   before on its port is 35 cycles late" at every slot count). The decoding
   loop shifts [raw] down a nibble a pass (a loop must take time: a 1-cycle
   hold). *)
type rx_state = Decode | Check

let%transaction receive_msg =
  [ rsum := zero 8;
    ri := zero 5;
    rbits := rx_len @: zero 3;
    rlen2 := rx_len -:. 2;
    receive ~hunt rf_rx [ field ~bits:rbits raw ];
    machine Decode (function
      | Decode ->
          [ rn := raw.:(7) @: raw.:(5) @: raw.:(3) @: raw.:(1);
            re := raw.:(6) @: raw.:(4) @: raw.:(2) @: raw.:(0) (* the inverted copies *);
            branch ((rn ^: re) <>:. 15) [ push rx_nibs (of_int ~width:4 0b1100 @: rn); fail Bad_doubling ];
            push rx_nibs (zero 4 @: rn);
            (* nibbles before the checksum are summed; the last two are it, low first *)
            branch (ri <: rlen2) [ rsum := rsum +: uresize rn 8 ] ~else_:[ csum := rn @: csum.:[7, 4] ];
            ri := ri +:. 1;
            raw := zero 8 @: raw.:[(8 * max_nibs) - 1, 8];
            branch (ri ==: rx_len) [ goto Check ];
            hold (cycles 1);
            goto Decode ]
      | Check -> [ branch (csum ==: rsum) [ push rx_nibs (of_int ~width:8 0x40) ] ~else_:[ push rx_nibs (of_int ~width:8 0x80) ] ]) ]

let%process oregon_rx = [ receive_msg ]

let%program oregon_board = chip [ place oregon_tx [ rf_out => uo 0 ]; place oregon_rx [ rf_in => ui 0 ] ]
let programs = [ ("oregon_board", oregon_board) ]
