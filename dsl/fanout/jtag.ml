(* JTAG TAP host (IEEE 1149.1-2013). The chip walks the TAP controller of a
   scan chain (clause 6, Figure 6-1) and shifts host-given lengths through
   its instruction or data register, capturing TDO.

   Every transaction starts and ends in Run-Test/Idle:
     reset:     (TRST* pulse) TMS 1 1 1 1 1 0             -> Run-Test/Idle
     scan_ir:   TMS 1 1 0 0, then [length] bits in Shift-IR, TMS 1 on the last;
                TMS 1 0 (Exit1-IR -> Update-IR -> Run-Test/Idle)
     scan_dr:   TMS 1 0 0, then the same through Shift-DR
     run_test:  [run_clocks] TCK cycles in Run-Test/Idle (e.g. RUNBIST)

   Scan data goes LSB first (the bit nearest TDO first, 4.3 and 4.4): the
   host pushes the bits for TDI as bytes, bit 0 first, and gets TDO back
   the same way; a last partial byte sits in the low bits. *)
open Protodsl.Proto

type error = Bad_length | Bad_ir_capture

let%pin tck = output and tms = output and tdi = output
let%pin tdo = input
let%pin trst_n = open_drain (* optional (4.6); the target pulls it up, so it rests released *)

(* TMS and TDI change after the fall. TDO changes on the fall (4.5)
   and is sampled on the rise. TCK can pause between bytes. *)
let%param half_period = bits 8
let%param length = bits 16 (* scan bits, host-given *)
let%param run_clocks = bits 16
let%from_host tdi_bytes = bits 8 ~depth:64
let%to_host tdo_bytes = bits 8 ~depth:64
let%var left = bits 16 and out_byte = bits 8 and in_byte = bits 8
let%var last = bits 3 and last_bit = bits 1 and last_out = bits 1 and capture_ok = bits 1

(* TDO, read at the rise, is seen 3 cycles after the engine issues it
   (Lines: pin time), and the next bit is due at the fall, a high phase
   after the rise: 5 - 3 cycles for the drive of TMS between the last two
   sends (see [final_byte]), so the high phase is at least 5 cycles and
   TCK at most 7.5 MHz. *)
let half = cycles_of ~min:(cycles 3) half_period
(* ~stretch (r4-fit): IEEE 1149.1 4.2.1 lets TCK stop indefinitely (the
   test logic keeps its state), so the controller may hold TCK between
   bits. The board accepts a phase up to 100 us *)
let clock = Timing.clocked ~sample:Rise tck ~t_low:half ~t_high:(cycles_of ~min:(cycles 5) half_period) ~t_hold:(cycles 2) ~stretch:(us 100)
let tap = line ~tx:tms ~idle:low clock
let scan = line ~tx:tdi ~rx:tdo ~bit_order:Lsb_first clock

let walk tms_bits = send tap [ reserved tms_bits ]
let to_shift_ir = of_int ~width:4 0b1100 (* Select-DR, Select-IR, Capture-IR, Shift-IR *)
let to_shift_dr = of_int ~width:3 0b100 (* Select-DR, Capture-DR, Shift-DR *)
let back_to_idle = of_int ~width:2 0b10 (* Exit1 -> Update, Update -> Run-Test/Idle *)

(* Only the last bit leaves Shift-IR/DR. TMS rises with that bit. Its TDI
   bit is picked before the first send: the steps between the two sends
   have the high phase after the last read (less 3: pin time). *)
let final_byte =
  seq
    [ last := left.:[2, 0] -:. 1;
      last_out := lsb (log_shift srl out_byte last) (* bit [last]: the engine's mux needs whole words *);
      branch (last ==:. 0) [ in_byte := zero 8 ]
        ~else_:[ send scan [ field out_byte ~bits:last ~into:in_byte ] ];
      drive tms high;
      send scan [ field last_out ~into:last_bit ];
      in_byte := in_byte |: log_shift sll (zero 7 @: last_bit) last ]

type shift_state = Byte

let shift =
  seq
    [ left := length;
      machine Byte (function
        | Byte ->
            [ pop tdi_bytes ~into:out_byte;
              wait (has_room tdo_bytes);
              branch (left >:. 8) [ send scan [ field out_byte ~into:in_byte ] ]
                ~else_:[ final_byte ];
              push tdo_bytes in_byte;
              (* Capture-IR loads 01 into the two bits nearest TDO (7.1.1). *)
              branch (left ==: length) [ capture_ok := in_byte.:[1, 0] ==:. 0b01 ];
              branch (left >:. 8) [ left := left -:. 8; goto Byte ] ]) ]

(* TRST* low for 1 us, then five TMS 1s, which reach Test-Logic-Reset from
   any state (6.1.1.1), and a 0 to Run-Test/Idle. *)
let%transaction reset =
  [ drive trst_n low;
    hold (us 1);
    drive trst_n released;
    hold (us 1);
    walk (of_int ~width:6 0b111110) ]

let%transaction scan_ir =
  [ branch (length <:. 2) [ fail Bad_length ] (* an instruction register has at least 2 bits (7.1.1) *);
    walk to_shift_ir;
    shift;
    walk back_to_idle;
    branch (~:capture_ok) [ fail Bad_ir_capture ] (* no TAP, a broken chain, or a stuck TDO *) ]

let%transaction scan_dr =
  [ branch (length ==:. 0) [ fail Bad_length ]; walk to_shift_dr; shift; walk back_to_idle ]

(* TMS idles low throughout Run-Test/Idle (6.1.1.2). *)
let%transaction run_test = [ branch (run_clocks <>:. 0) [ send tap [ skip run_clocks ] ] ]

let%process jtag_host = [ reset; scan_ir; scan_dr; run_test ]

let%program jtag_board =
  chip [ place jtag_host [ tck => uo 0; tms => uo 1; tdi => uo 2; tdo => ui 0; trst_n => uio 0 ] ]
