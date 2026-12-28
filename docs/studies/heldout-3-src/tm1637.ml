(* TM1637 LED driver with key scan (Titan Micro TM1637 datasheet, V2.4):
   the microcontroller side.

   Interface (datasheet "Interface interpretation" and the timing figures):
   - two wires, CLK and DIO, open drain with pull-ups (the chip's DIO is
     an N-channel open drain). Not I2C: no address byte, and bytes go LSB
     first.
   - start: DIO falls while CLK is high; stop: DIO rises while CLK is high.
   - DIO changes while CLK is low; the TM1637 reads it on CLK's rise.
   - ACK: "at the falling edge of the 8th clock the chip outputs ACK (DIO
     low), and releases DIO at the end (falling edge) of the 9th clock"; we
     read it in the 9th clock's high phase.
   - commands (datasheet "Command" tables): data command 0x40 (write, auto
     address increment; 0x44 fixed address, 0x42 read key scan), address
     command 0xC0 | addr (GRID1..GRID6 = 0..5), display control 0x80 |
     0x08 (on) | pulse width 0..7.
   - timing (datasheet "Switching characteristics"): clock pulse width
     PWCLK >= 400 ns, DIO setup and hold >= 100 ns, fmax 500 kHz. We clock
     at 250 kHz (2 us phases: 120 cycles) to leave the 10 k pull-up's rise
     time inside the high phase (10 k * 100 pF = 1 us); [phase] below
     (the barrel numbers at 500 kHz are in results_tm1637.md). *)
open Protodsl.Proto

type error = Nack

let phase = us 2 (* t_low = t_high = 2 us: 250 kHz *)
let t_hold = ns 300 (* DIO changes 300 ns after CLK's fall: >= tHOLD 100 ns *)

let%pin clk = open_drain and dio = open_drain

(* We drive CLK: each bit is low (DIO changes [t_hold] in), then high (the
   TM1637 reads at the rise). Between transfers CLK stays low (its ~idle,
   the first phase); at rest it is released (high). *)
let tm = line ~tx:dio ~rx:dio ~bit_order:Lsb_first (Timing.clocked ~sample:Rise clk ~t_low:phase ~t_high:phase ~t_hold)

let%param brightness = bits 3 and display_on = bits 1 and n_digits = bits 3
let%from_host digits = bits 8 (* segment bytes for GRID1.. (bit 0 = a, bit 7 = dp/colon) *)
let%result keys = bits 8
let%var n = bits 3 and ctrl = bits 8

let release_clk = drive clk released
let start_condition = seq [ drive dio low; hold phase; drive clk low ]

(* after a transfer CLK is low (its idle); DIO is then ours to pull low
   (the ACK the chip held is released at that fall), CLK rises, DIO rises *)
let stop = seq [ hold t_hold; drive dio low; hold phase; release_clk; hold phase; drive dio released; hold phase ]
let ack = by_receiver [ expect gnd ~else_:[ stop; fail Nack ] ]
let byte c = reserved (of_int ~width:8 c)

type wstate = Cmd | Addr | Digit | Ctl

(* Write mode, auto increment: [40] P, [C0 d0 d1 .. dn-1] P, [88|b] P. *)
let%transaction show =
  [ ctrl := of_int ~width:4 0b1000 @: display_on @: brightness;
    n := n_digits;
    machine Cmd (function
      | Cmd -> [ start_condition; send tm [ byte 0x40; ack ]; stop; goto Addr ]
      | Addr ->
          [ start_condition;
            send tm [ byte 0xC0; ack ];
            branch (n ==:. 0) [ stop; goto Ctl ];
            goto Digit ]
      | Digit ->
          (* each byte continues the grid: only a run between *)
          [ send tm [ stream digits; ack ];
            n := n -:. 1;
            branch (n ==:. 0) [ stop; goto Ctl ];
            goto Digit ]
      | Ctl -> [ start_condition; send tm [ field ctrl; ack ]; stop ]) ]

(* Key scan: [42] then the chip's key byte (it changes DIO on CLK's falls,
   LSB first; 0xFF: no key), its ACK in the 9th clock, P. *)
let%transaction read_keys =
  [ start_condition;
    send tm [ byte 0x42; ack; by_receiver [ field keys ]; by_receiver [ reserved gnd ] ];
    stop ]

let%process tm1637_mcu = [ show; read_keys ]
let%program tm1637_board = chip [ place tm1637_mcu [ clk => uio 0; dio => uio 1 ] ]
let programs = [ ("tm1637_board", tm1637_board) ]
