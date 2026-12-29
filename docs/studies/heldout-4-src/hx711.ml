(* HX711 24-bit load-cell ADC: the reader (the MCU side).

   Spec: Avia Semiconductor, "HX711 24-Bit Analog-to-Digital Converter
   (ADC) for Weigh Scales", data sheet (the English edition), section
   "Serial Interface", Table 3 "Input Channel and Gain Selection",
   Fig. 2 "Data output, input and gain selection timing and control", the
   T1..T4 table under it, and section "Reset and Power-Down".
   - DOUT high: no data ready. DOUT falls: a conversion is ready (the
     "Serial Interface" section). The reader then gives PD_SCK pulses;
     each rising edge shifts out the next bit, MSB first (Fig. 2: "data
     shifted out ... at each PD_SCK rising edge"), 24 bits, 2's
     complement (800000h .. 7FFFFFh).
   - Table 3: the total number of PD_SCK pulses selects the channel and
     gain of the NEXT conversion: 25 = channel A gain 128, 26 = channel B
     gain 32, 27 = channel A gain 64. The 25th pulse pulls DOUT back high.
   - Fig. 2 timing table: T1 DOUT falling edge to PD_SCK rising edge
     >= 0.1 us; T2 PD_SCK rising edge to DOUT data ready <= 0.1 us;
     T3 PD_SCK high time 0.2 us min, 1 us typ, 50 us max; T4 PD_SCK low
     time 0.2 us min, 1 us typ.
   - "Reset and Power-Down": PD_SCK going high and staying high for longer
     than 60 us puts the chip in power-down; PD_SCK back low leaves it
     (the chip then resets to channel A gain 128).
   1 cycle = 16.67 ns: 0.1 us = 6 cycles, 1 us = 60, 60 us = 3600. *)
open Protodsl.Proto

let%pin sck = output and dout = input

(* 25, 26 or 27 pulses (Table 3): the extra pulses after the 24 data bits,
   1..3, the gain/channel of the next conversion. *)
let%param extra = bits 2
let%to_host samples = bits 24
let%var value = bits 24

(* Fig. 2: the bit is the high phase (DOUT changes within T2 = 0.1 us of
   the rise), then the low phase; we read at the fall (SPI mode 1:
   clocked ~sample:Fall ~idle:low). T3 = T4 = 1 us (the typical values). *)
let adc =
  line ~rx:dout (Timing.clocked ~sample:Fall ~idle:low sck ~t_low:(us 1) ~t_high:(us 1))

(* One conversion: wait for DOUT low, T1 (0.1 us) more, then 24 data bits
   and [extra] more pulses (skip: the clock keeps running, nobody drives). *)
let conversion =
  seq [ wait (is dout low); hold (ns 100); receive adc [ field value; skip extra ]; push samples value ]

let%transaction read_one = [ conversion ]
let%transaction stream_all = [ forever [ conversion ] ]

(* "Reset and Power-Down": PD_SCK high for more than 60 us. It stays high
   until the host stops the transaction: rest drives the clock idle (low),
   which wakes the chip (it then resets to channel A gain 128). *)
let%from_host wake = bits 1
let%var w = bits 1
let%transaction power_down = [ drive sck high; hold (us 61); pop wake ~into:w ]

let%process hx711_reader = [ read_one; stream_all; power_down ]
let%program hx711_board = chip [ place hx711_reader [ sck => uo 0; dout => ui 0 ] ]
let programs = [ ("hx711_board", hx711_board) ]
