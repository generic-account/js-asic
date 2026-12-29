(* TI HDQ host (bq27xxx and other bq gas gauges), HDQ8.

   Spec: TI SLUA408A "HDQ Communication Basics" (Dec 2006, rev. Sep 2008),
   section "Basic HDQ Protocol", "Break", "Basic Timing" (Figures 3a/4a
   and Table 1 "Timing Comparison", the updated timing methodology column),
   "Reading 16-Bit Words".
   - single wire, open drain, passive pull-up ("Basic HDQ Protocol");
   - a command byte: 7-bit register address then the R/W bit, LSB first
     ("The least-significant bit ... is transmitted first. The first 7
     bits of the command word are the register address and the last
     command bit transmitted is the read/write (R/W) bit");
     R/W = 1 for a write, 0 for a read: spec caveat, from the bq27xxx data
     sheets' "HDQ" section as remembered (SLUA408A does not give the value);
   - break: low >= t(B) = 190 us, then released >= t(BR) = 40 us
     (Table 1); "precede each communication with a break" ("Break");
   - host bit (Figure 3a): falls, low t(HW1) 0.5..50 us for a 1 (32 us min
     on bq2019/bq262x0) or t(HW0) 86..145 us for a 0 (100 us min on most),
     cycle t(CYCH) >= 190 us;
   - device bit (Figure 4a): low t(DW1) 32..50 us for a 1, t(DW0)
     80..145 us for a 0, cycle t(CYCD) 190..250 us;
   - response: t(RSPS) 190..320 us, "measured from the fall time of the
     command R/W bit to the fall time of the first data bit".
   1 cycle = 16.67 ns: 1 us = 60 cycles. *)
open Protodsl.Proto

type error = No_response

let%pin dq = open_drain

(* Host symbols, Table 1: a 1 low 40 us (t(HW1) 32..50, every part), a 0
   low 115 us (t(HW0) 100..145, every part), each 190 us long (t(CYCH)
   min). The break, t(B) 190 us low then t(BR) 40 us released, is a
   third symbol of the line's alphabet, so the command's first bit falls
   exactly 40 us after the break ends. *)
let hw1 = [ (low, us 40); (released, us 150) ]
let hw0 = [ (low, us 115); (released, us 75) ]
let brk = [ (low, us 190); (released, us 40) ]
let host = line ~tx:dq ~bit_order:Lsb_first (Timing.pulses ~zero:hw0 ~one:hw1 ~others:[ brk ] ())

(* The device's bits, read at 65 us after their fall: between t(DW1) max
   50 and t(DW0) min 80 (Table 1). The symbols' lengths are the shortest
   cycle t(CYCD) min 190; the reader then waits for the next fall. *)
let dev =
  line ~rx:dq ~bit_order:Lsb_first
    (Timing.pulses ~zero:[ (low, us 80); (released, us 110) ] ~one:[ (low, us 32); (released, us 158) ] ~read:(us 65) ())

let%param reg = bits 7 and wdata = bits 8
let%result value = bits 8 and word = bits 16
let%var h0 = bits 8 and l0 = bits 8 and h1 = bits 8 and l1 = bits 8
let%anchor cmd = anchor

(* The R/W bit falls 190 + 40 + 7 * 190 = 1560 us after the break's fall
   (the send's first change, [cmd]). t(RSPS) 190..320 us after that:
   the device's first fall is taken from 1560 + 130 us on (after our own
   R/W 0 pulse, low to 1560 + 115, has ended; 60 us before t(RSPS) min)
   and is due by 1560 + 320 us (t(RSPS) max), else No_response. *)
let rw_fall = 1560

(* The hold lets the device's last bit cycle end (read at 65 us, t(CYCD)
   max 250: 65 + 190 = 255 us) before anything else drives the line. *)
let cycle_end = hold (us 190)

let read_into addr x =
  seq
    [ send ~mark:cmd host [ sym brk; field addr; reserved gnd ];
      receive ~from:cmd ~at:(window (us (rw_fall + 130)) (us (rw_fall + 320))) ~else_:[ fail No_response ] dev [ field x ];
      cycle_end ]

let%transaction read = [ read_into reg value ]

let%transaction write = [ send host [ sym brk; field reg; reserved vdd; field wdata ] ]

(* SLUA408A "Reading 16-Bit Words": read the high byte H0 (reg + 1), the
   low byte L0 (reg), the high byte again H1; H1 = H0: H0:L0, else read
   the low byte again L1: H1:L1. Each read starts with a break. *)
let%transaction read_word =
  [ read_into (reg +: of_int ~width:7 1) h0;
    read_into reg l0;
    read_into (reg +: of_int ~width:7 1) h1;
    branch (h1 ==: h0) [ word := h0 @: l0 ] ~else_:[ read_into reg l1; word := h1 @: l1 ] ]

let%process hdq_host = [ read; write; read_word ]
let%program hdq_board = chip [ place hdq_host [ dq => uio 0 ] ]
let programs = [ ("hdq_board", hdq_board) ]
