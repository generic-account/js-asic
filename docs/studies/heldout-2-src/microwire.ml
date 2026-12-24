(* Microwire controller for a 93C46 serial EEPROM, x16 organisation (ORG
   high: 64 words of 16 bits, 6 address bits). From the 93C46 data sheets
   (Atmel AT93C46, Microchip 93LC46B: instruction set, timing).

     CS high, then on SK rises:  1 (start)  OP(2)  A5..A0  [D15..D0]
       READ  10 A     -> DO: a dummy 0, then D15..D0, and (sequential read)
                         the next words while SK keeps running
       WRITE 01 A D   ERASE 11 A
       EWEN  00 11xxxx  ERAL 00 10xxxx  WRAL 00 01xxxx D  EWDS 00 00xxxx
     After WRITE/ERASE/ERAL/WRAL: CS low (>= tCS 250 ns) then high: DO is
     the READY/BUSY status (0 busy, 1 ready, valid tSV 250 ns after CS
     rises) until CS falls again (or a start bit).
   DI is sampled on SK rise; DO changes after SK rise (tPD <= 250 ns), so we
   read it at the next rise. SK idles low; 2 MHz (tSKH, tSKL >= 250 ns). *)
open Protodsl.Proto

type error = No_dummy_zero | Busy_timeout

let half = match Sys.getenv_opt "MW_HALF" with Some s -> int_of_string s | None -> 15 (* cycles: 250 ns *)

let%pin cs = output and sk = output and di = output
let%pin do_ = input

let mw = line ~tx:di ~rx:do_ ~idle:low (Timing.clocked ~sample:Rise sk ~t_low:(cycles half) ~t_high:(cycles half) ~t_hold:(cycles 1))

let%param addr = bits 6
let%param count = bits 7 (* words in a sequential read, 1..64 *)
let%param op = bits 8 (* OP(2) A(6) of a non-read instruction *)
let%param data = bits 16
let%param with_data = bits 1 (* WRITE, WRAL *)
let%param poll = bits 1 (* WRITE, ERASE, ERAL, WRAL: wait for READY *)
let%param timeout = bits 20 (* cycles to wait for READY; data sheets: tWC <= 10 ms *)
let%var dummy = bits 1
let%to_host words = bits 16 ~depth:64

let select = seq [ drive cs high; hold (ns 50) (* tCSS *) ]
let deselect = seq [ drive cs low; hold (ns 250) (* tCS: CS low between instructions *) ]

(* READ: the start bit, 10, A, then the EEPROM's dummy 0 and [count]
   words (sequential read: the address counts up inside the device). *)
let%transaction read =
  [ select;
    send mw
      [ reserved vdd;
        reserved (of_int ~width:2 0b10);
        field addr;
        (* the dummy 0 is checked after the frame: an [expect ~else_] here is
           a decision, and the first data word would be queued only after
           its test (barrel: SK pauses ~176 cycles) *)
        by_receiver [ field dummy; stream words ~words:count ] ];
    deselect;
    branch dummy [ fail No_dummy_zero ] (* DO high-Z, pulled up: no device *) ]

(* Any other instruction; with [poll], CS low then high and wait for DO
   high (READY), then CS low, which ends the status output. *)
let%transaction instr =
  [ select;
    send mw [ reserved vdd; field op; branch with_data [ field data ] ];
    deselect;
    branch poll
      [ drive cs high;
        hold (ns 250) (* tSV *);
        wait (is do_ high) ~timeout:(cycles_of timeout) ~else_:[ drive cs low; fail Busy_timeout ];
        deselect ] ]

let%process microwire_controller = [ read; instr ]

let%program microwire_board = chip [ place microwire_controller [ cs => uo 0; sk => uo 1; di => uo 2; do_ => ui 0 ] ]
let programs = [ ("microwire", microwire_board) ]
