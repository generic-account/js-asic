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

(* TCK low and high times in cycles (at least 2); while shifting, the low
   time also has the loop's steps, up to 32 cycles. TMS and TDI change on
   the TCK fall, the TAP samples them on the rise; it changes TDO on the
   fall (4.5), and we read it on the rise. *)
let%param half_period = bits 8
let%param length = bits 16 (* scan bits, host-given *)
let%param run_clocks = bits 16
let%from_host tdi_bytes = bits 8 ~depth:64
let%to_host tdo_bytes = bits 8 ~depth:64
let%var left = bits 16 and k = bits 3 and out_byte = bits 8 and in_byte = bits 8
let%var first = bits 1 and capture_ok = bits 1

(* TMS walks are frames on a line whose tx is TMS. Written MSB first, so a
   constant reads left to right in time. *)
let tap =
  line ~tx:tms (Timing.clocked tck ~t_low:(cycles_of half_period) ~t_high:(cycles_of half_period) ~t_hold:(cycles 1))

let walk tms_bits = send tap [ reserved tms_bits ]
let to_shift_ir = of_int ~width:4 0b1100 (* Select-DR, Select-IR, Capture-IR, Shift-IR *)
let to_shift_dr = of_int ~width:3 0b100 (* Select-DR, Capture-DR, Shift-DR *)
let back_to_idle = of_int ~width:2 0b10 (* Exit1 -> Update, Update -> Run-Test/Idle *)

(* GAP: a bit of Shift-IR/DR drives TDI and TMS and reads TDO on one TCK
   rise. A line has one tx and one rx, and a frame's bits are either ours
   or the other side's, never both in one clock: no full duplex, and no
   second data pin. What we would write:
     let scan = line ~tx:tdi ~rx:tdo (Timing.clocked tck ...)
     send scan [ field out_bits ~bits:length ~back:in_bits ]   with TMS 1 on the last bit
   GAP: lengths are whole bytes ([~bytes]); a scan length is in bits.
   So the shift is bit-banged: one TCK cycle per loop, reading TDO as a
   condition at the end of the high phase (it changed on the last fall). *)
type shift_state = Load | Bit | Push

(* Bit k of a byte set, the rest 0. (Hardcaml's [binary_to_onehot k] is
   the same value but costs 42 cycles as a step; this costs 7.) *)
let bit_at k = mux k (List.init 8 (fun i -> of_int ~width:8 (1 lsl i)))

let shift =
  seq
    [ left := length;
      k := zero 3;
      first := vdd;
      machine Load (function
        | Load -> [ pop tdi_bytes ~into:out_byte; in_byte := zero 8; goto Bit ]
        | Bit ->
            [ branch (lsb out_byte) [ drive tdi high ] ~else_:[ drive tdi low ];
              branch (left ==:. 1) [ drive tms high (* the last bit leaves for Exit1 *) ] ~else_:[ drive tms low ];
              hold (cycles_of half_period);
              drive tck high;
              hold (cycles_of half_period);
              in_byte := in_byte |: mux2 (is tdo high) (bit_at k) (zero 8);
              drive tck low;
              out_byte := gnd @: out_byte.:[7, 1];
              left := left -:. 1;
              k := k +:. 1;
              branch ((left ==:. 0) |: (k ==:. 0)) [ goto Push ];
              goto Bit ]
        | Push ->
            [ (* 7.1.1: Capture-IR loads 01 into the two bits nearest TDO *)
              branch first [ capture_ok := in_byte.:[1, 0] ==:. 0b01; first := gnd ];
              (* GAP: no way to wait for room in a to_host FIFO; a full one drops the byte *)
              push tdo_bytes in_byte;
              branch (left <>:. 0) [ goto Load ] ]) ]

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

type idle_state = Clock

(* TMS 0 keeps the TAP in Run-Test/Idle (6.1.1.2). *)
let%transaction run_test =
  [ left := run_clocks;
    machine Clock (function
      | Clock -> [ branch (left <>:. 0) [ walk gnd; left := left -:. 1; goto Clock ] ]) ]

let%process jtag_host = [ reset; scan_ir; scan_dr; run_test ]

let%program jtag_board =
  chip [ place jtag_host [ tck => uo 0; tms => uo 1; tdi => uo 2; tdo => ui 0; trst_n => uio 0 ] ]
