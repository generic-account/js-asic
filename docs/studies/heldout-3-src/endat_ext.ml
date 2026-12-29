(* lang-ext variant (field ~order, line ~de, clocked ~read): see endat.ml
   for the standard; only the differences are commented here.

   EnDat 2.2 master (HEIDENHAIN "EnDat 2.2 - Bidirectional interface for
   position encoders", Technical Information; section names as recalled,
   not re-checked against the text). One encoder, point to point, through
   RS-485 transceivers: CLOCK from us (idles high), DATA half duplex (our
   transceiver's D, R and DE).

   Transmission cycle (section "Position values"):
     CLOCK ‾‾\_/‾\_/‾\_/ ... ‾\_/‾ ... ‾\_/‾\_/‾\_/‾\_/‾‾‾‾‾‾‾‾‾‾‾‾‾‾‾‾‾
     DATA     | 2T | M5..M0 |  t_cal (0s)  | S | F1 | F2 | L0 ... Ln | CRC5 |_ t_m _/‾
   - the first falling edge latches the position; after two clock periods
     (2T) the master sends the 6-bit mode command, MSB first: 3 bits and
     their complements (table "Mode commands": 000111 send position
     values, 001110 selection of memory area, 011100 receive parameters,
     100011 send parameters, 101010 receive reset, 010101 send test
     values, 110001 receive test command; EnDat 2.2 only: 111000 position
     with additional data, ...);
   - the encoder answers after t_cal (position: <= 5 us, table "Timing"):
     the clock keeps running, DATA low until the start bit S (1);
   - then F1 (1 = error) and, EnDat 2.2 mode, F2 (0 = error); the position
     LSB first; CRC5 over F1, F2 and the position;
   - the master then holds CLOCK high; the encoder holds DATA low for the
     recovery time t_m (EnDat 2.2, f_c >= 1 MHz: 1.25 .. 3.75 us; EnDat
     2.1: 10 .. 30 us) and then DATA goes high: ready.
   Data changes with CLOCK's rise and is read on its fall (both
   directions). Clock: 100 kHz .. 2 MHz without, up to 16 MHz with, delay
   compensation (section "Clock frequency and cable length").

   CRC5 (section "Cyclic redundancy check", as recalled from the
   reference code there): G(x) = x^5 + x^3 + x + 1, shift register
   preset to 1s, output inverted, x^4 first.

   Parameters (mode 100011, "encoder send parameters"): the master sends
   an 8-bit address (MRS code / parameter address) and 16 bits, all MSB
   first; after t_cal the encoder sends S, the address back, the 16-bit
   parameter and a CRC5 over both. *)
open Protodsl.Proto

type error = No_start | Crc_error | Encoder_error | Busy | Not_ready

let%pin clk = output and data_out = output and de = output
let%pin data_in = input

(* CLOCK = 60 MHz / (2 x half): 2 MHz is 15 (section "Clock frequency":
   2 MHz without delay compensation). *)
let%param half = bits 9
(* ENDAT_MIN_HALF (default 6, 5 MHz): the shortest half period the checks
   assume (the probe's speed search) *)
let min_half = match Sys.getenv_opt "ENDAT_MIN_HALF" with Some s -> int_of_string s | None -> 6
let t_half = cycles_of ~min:(cycles min_half) half

(* Data changes at the rise and is read at the fall: a bit is the high
   phase, then the low one. The position is LSB first, everything else
   MSB first. *)
(* lang-ext: [~read] (ENDAT_READ, cycles after the bit's rise; default:
   at the fall) reads DATA later than our fall, a fixed (build-time)
   delay compensation; it must be under the shortest bit (2 x min_half). *)
let read = Option.map (fun s -> cycles (int_of_string s)) (Sys.getenv_opt "ENDAT_READ")
let timing = Timing.clocked ~sample:Fall clk ~t_low:t_half ~t_high:t_half ~t_hold:(cycles 1) ?read
(* lang-ext: [~de] is high in the bits we drive (2T and the mode
   command, and a command's 24 bits) *)
let pos_line = line ~tx:data_out ~rx:data_in ~de ~idle:high ~bit_order:Lsb_first timing
let par_line = line ~tx:data_out ~rx:data_in ~de ~idle:high ~bit_order:Msb_first timing

let%param mode = bits 3 (* M2 M1 M0; the complements are sent after them *)
let%param pos_bits = bits 6 (* position bits, 1..48 *)
let%param endat22 = bits 1 (* F2 is sent (EnDat 2.2 command set) *)
let%param max_cal = bits 9 (* clock periods to wait for S: t_cal (5 us = 10 at 2 MHz) + cable *)

let%result position = bits 48
let%result f1 = bits 1
let%result f2 = bits 1
let%var crc_ok = bits 1

(* CRC5, x^5 + x^3 + x + 1, preset 1s, sent inverted *)
let crc5 items = crc ~width:5 ~poly:0x0B ~init:0x1F ~xor_out:0x1F ~ok:crc_ok items

let mode_msb = mode @: ~:mode
let%var mode_w = bits 6

(* The start of the answer: a 0 (t_cal), then S. In the line's bit
   order, the first read is the constant's bit 0. *)
let start_lsb = of_int ~width:2 0b10
let start_msb = of_int ~width:2 0b01

(* The encoder is ready: DATA high (after t_m). *)
let ready = wait (is data_in high) ~timeout:(us 50) ~else_:[ fail Busy ]

(* lang-ext: the mode command MSB first ([field ~order]) on the
   LSB-first line *)
let%transaction read_position =
  [ ready;
    mode_w := mode_msb;
    send pos_line [ reserved (zero 2) (* 2T *); field ~order:Msb_first mode_w ];
    receive pos_line ~hunt:start_lsb ~within:max_cal ~else_:[ fail No_start ]
      [ crc5 [ field f1; branch endat22 [ field f2 ]; field position ~bits:pos_bits ] ];
    branch (~:crc_ok) [ fail Crc_error ];
    branch (f1 |: (endat22 &: ~:f2)) [ fail Encoder_error ];
    (* t_m: DATA low, then high *)
    wait (is data_in high) ~timeout:(us 50) ~else_:[ fail Not_ready ] ]

(* Mode 100011 etc.: an address and 16 bits out, the address and a
   16-bit parameter back. *)
let%param address = bits 8
let%param value = bits 16
let%result rx_address = bits 8
let%result rx_value = bits 16

let%transaction command =
  [ ready;
    mode_w := mode_msb;
    send par_line [ reserved (zero 2); field mode_w; field address; field value ];
    receive par_line ~hunt:start_msb ~within:max_cal ~else_:[ fail No_start ]
      [ crc5 [ field rx_address; field rx_value ] ];
    branch (~:crc_ok) [ fail Crc_error ];
    wait (is data_in high) ~timeout:(us 50) ~else_:[ fail Not_ready ] ]

let%process endat_master = [ read_position; command ]

let%program endat_board = chip [ place endat_master [ clk => uo 0; data_out => uo 1; de => uo 2; data_in => ui 0 ] ]
let programs = [ ("endat_ext", endat_board) ]
