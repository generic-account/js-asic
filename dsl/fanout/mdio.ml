(* MDIO controller, clause 22 (IEEE 802.3-2022 22.2.4.5, 22.3.4): the
   station management entity that reads and writes a PHY's registers.

     PRE(32 ones) ST(01) OP(10 read, 01 write) PHYAD(5) REGAD(5) TA(2) DATA(16) IDLE
     read:  TA = Z 0 (we release both bits; the PHY drives the second to 0)
     write: TA = 1 0 (ours)
   MSB first. MDIO idles high through a pull-up (IDLE, 22.2.4.5.1; the
   signal, 22.2.2).

   A third transaction polls a register on-chip until masked bits match,
   e.g. BMSR (register 1) bit 5, auto-negotiation complete. *)
open Protodsl.Proto

type error = No_response | Poll_timeout

let%pin mdc = output
let%pin mdio = inout

(* 22.3.4: MDC high and low at least 160 ns, period at least 400 ns; our
   MDIO set up 10 ns before and held 10 ns after the MDC rise. The PHY
   drives MDIO 0..300 ns after a rise; we read it at the next rise, 400 ns
   on. *)
(* ~stretch (r4-fit): IEEE 802.3 22.2.2.13 sets MDC's minimum high and low
   (160 ns) and period (400 ns), no maximum: the station management may
   run MDC slower or hold it (it is aperiodic). The board accepts a phase
   up to 100 us *)
let mdio_line = line ~tx:mdio ~rx:mdio (Timing.clocked ~sample:Rise mdc ~t_low:(ns 200) ~t_high:(ns 200) ~t_hold:(ns 20) ~stretch:(us 100))

let%param phy = bits 5 and register = bits 5 and wdata = bits 16
let%param no_preamble = bits 1 (* PRE, 22.2.4.5.2: only for PHYs that accept a suppressed preamble *)
let%param mask = bits 16 and want = bits 16 and interval = bits 24 (* cycles *) and tries = bits 8
let%result value = bits 16
let%var count = bits 8

let header op =
  seq
    [ branch (~:no_preamble) [ reserved (ones 32) ] (* PRE *);
      reserved (of_int ~width:2 0b01) (* ST *);
      reserved (of_int ~width:2 op) (* OP *);
      field phy;
      field register ]

(* TA (22.2.4.5.7): the PHY drives 0 in the second bit of a read; one
   that is absent leaves MDIO high there. *)
let read_frame =
  [ header 0b10;
    skip vdd (* TA, first bit: nobody drives *);
    by_receiver [ expect gnd ~else_:[ fail No_response ] (* TA, second bit *); field value ];
    skip vdd (* IDLE: one clock with MDIO released, so frames are apart without a preamble *) ]

let write_frame = [ header 0b01; reserved (of_int ~width:2 0b10) (* TA *); field wdata; skip vdd (* IDLE *) ]

let%transaction read = [ send mdio_line read_frame ]
let%transaction write = [ send mdio_line write_frame ]

type poll_state = Read | Matched

(* Read until (value & mask) = (want & mask), [tries] more times at most,
   [interval] cycles apart. The last value read is the result. *)
let%transaction poll =
  [ count := tries;
    machine Read (function
      | Read ->
          [ send mdio_line read_frame;
            branch ((value &: mask) ==: (want &: mask)) [ goto Matched ];
            branch (count ==:. 0) [ fail Poll_timeout ];
            count := count -:. 1;
            hold (cycles_of interval);
            goto Read ]
      | Matched -> []) ]

let%process mdio_controller = [ read; write; poll ]
let%program mdio_board = chip [ place mdio_controller [ mdc => uo 0; mdio => uio 0 ] ]
