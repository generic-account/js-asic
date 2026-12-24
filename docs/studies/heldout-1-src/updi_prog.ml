(* AVR UPDI programmer (Microchip tinyAVR 0/1-series and AVR-Dx data
   sheets, "UPDI - Unified Program and Debug Interface"; instruction
   encodings as in the data sheet's instruction set summary).

   Physical layer: one pin, half duplex, open drain with a pull-up (both
   sides drive only low); asynchronous characters 8E2 (start, 8 data LSB
   first, even parity, 2 stop). The UPDI times its baud from the SYNC
   character 0x55 that starts every instruction. Default after enable up
   to 225 kbaud (UPDI clock 4 MHz); here a host divisor, 115.2 kbaud =
   520 cycles by default.
   - Enable: the programmer pulls the pin low for 200 ns..1 us; the UPDI
     answers by holding it low until it is ready, then releases; the
     programmer waits for high and sends the first SYNC.
   - BREAK: 12 bit times low or more; one of 24.6 ms works at any UPDI
     baud; two in a row (a "double BREAK") reset the physical layer.
   - Guard time: after the programmer's last stop bit the UPDI waits GT
     idle bits (2..128, CTRLA.GTVAL, default 128) before answering.
   Instructions (first byte after SYNC):
     LDS 000 0 aa bb   addr size aa (0 byte, 1 word, 2 3 bytes), data bb
     STS 010 0 aa bb   then addr; ACK (0x40); data; ACK
     LD  001 0 pp bb   pp: 0 *(ptr), 1 *(ptr++), 2 ptr
     ST  011 0 pp bb   pp = 2: write ptr (then ACK)
     LDCS 1000 cccc    -> one byte;  STCS 1100 cccc, value
     REPEAT 1010 00 bb, count - 1: the next instruction runs count times
     KEY 111 0 s 0 bb  s = 1: read the System Information Block (bb 1: 16
     bytes); s = 0: send a 64-bit key (bb 0), 8 bytes LSB first. *)
open Protodsl.Proto

type error = No_enable | No_response | Framing | Parity | Nack

let%pin updi = open_drain
let%param divisor = bits 16 (* cycles a bit; default 520: 115.2 kbaud *)
let%param timeout = bits 24 (* cycles without an answer before No_response (> the guard time) *)

let link = line ~tx:updi ~rx:updi ~bit_order:Lsb_first (Timing.period (cycles_of ~min:(cycles 32) divisor))
let ch ?ok ?else_ items = chars ~parity:`Even ~stop:2 ?ok ?else_ items
let byte v = of_int ~width:8 v
let sync = reserved (byte 0x55)
let instruction l = send link [ ch (sync :: l) ]

(* ---------------- Answers ---------------- *)

(* A receive waits for its start bit as long as it takes; a [stable] on a
   var restarted just before bounds it (the ~on is false as it starts). *)
let%var armed = bits 1 and ok = bits 1

type rstate = Answer | Silent

let answer items =
  seq
    [ armed := vdd;
      machine Answer ~on:[ (stable armed ~for_:(cycles_of timeout), Silent) ] (function
        | Answer -> [ receive link [ ch ~ok ~else_:[ fail Framing ] items ]; branch (~:ok) [ fail Parity ] ]
        | Silent -> [ fail No_response ]) ]

let%var r = bits 8

let ack = seq [ answer [ field r ]; branch (r <>:. 0x40) [ fail Nack ] ]

(* ---------------- Link control ---------------- *)

(* 24.6 ms low, twice, released in between *)
let break = seq [ drive updi low; hold (us 24_600); drive updi released; hold (us 50) ]

(* WORKAROUND (engine class): a process has at most 8 transactions, so the
   double BREAK is an option of [enable] rather than its own. *)
let%param reset_link = bits 1
let double_break = branch reset_link [ break; break; hold (us 100) ]

let%param cs = bits 4 and value = bits 8 and address = bits 16 and count = bits 9 (* 1..256 *)
let%param key = bits 64
let%result got = bits 8
let%to_host rx_bytes = bits 8 ~depth:256

let ldcs reg = seq [ instruction [ reserved (byte (0x80 lor reg)) ]; answer [ field r ] ]
let stcs reg v = instruction [ reserved (byte (0xC0 lor reg)); reserved (byte v) ]

let%transaction enable =
  [ double_break;
    drive updi low;
    hold (ns 800);
    drive updi released;
    hold (cycles 4) (* our release, seen *);
    (* the UPDI holds the pin low until it is ready *)
    wait (is updi low) ~timeout:(us 50);
    wait (is updi high) ~timeout:(ms 1) ~else_:[ fail No_enable ];
    hold (us 10);
    stcs 0x3 0x08 (* CTRLB: CCDETDIS, collision detection off *);
    stcs 0x2 0x80 (* CTRLA: IBDLY, an inter-byte delay on answers; GTVAL 0: 128 bits *);
    ldcs 0x0 (* STATUSA: UPDIREV *);
    got := r ]

(* ---------------- Instructions ---------------- *)

let%transaction load_cs = [ instruction [ field (of_int ~width:4 0x8 @: cs) ]; answer [ field r ]; got := r ]
let%transaction store_cs = [ instruction [ field (of_int ~width:4 0xC @: cs); field value ] ]

(* LDS / STS, 16-bit address, byte data *)
let%transaction load_byte = [ instruction [ reserved (byte 0x04); field address ]; answer [ field r ]; got := r ]

let%transaction store_byte =
  [ instruction [ reserved (byte 0x44); field address ]; ack; send link [ ch [ field value ] ] (* data: no SYNC *); ack ]

(* ST ptr <- address; REPEAT count - 1; LD *(ptr++): count bytes to the host *)
let%transaction read_block =
  [ instruction [ reserved (byte 0x69); field address ];
    ack;
    instruction [ reserved (byte 0xA0); field (uresize (count -:. 1) 8) ];
    instruction [ reserved (byte 0x24) ];
    answer [ stream rx_bytes ~words:count ] ]

(* KEY, SIB: 16 bytes (e.g. "megaAVR P:0D:1-3") to the host *)
let%transaction read_sib = [ instruction [ reserved (byte 0xE5) ]; answer [ stream rx_bytes ~words:(of_int ~width:9 16) ] ]

(* KEY, 64 bits (e.g. "NVMProg " for chip erase / NVM programming), LSB first *)
let%transaction send_key = [ instruction [ reserved (byte 0xE0); field key ] ]

let%process updi_programmer = [ enable; load_cs; store_cs; load_byte; store_byte; read_block; read_sib; send_key ]
let%program updi_prog_board = chip [ place updi_programmer [ updi => uio 0 ] ]
let programs = [ ("updi_prog", updi_prog_board) ]
