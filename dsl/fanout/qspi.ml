(* Quad-SPI NOR flash controller: Fast Read Quad Output (0x6B, 1-1-4),
   SPI mode 0. The instruction, its wait states and the lanes follow
   JEDEC JESD216 (SFDP, Basic Flash Parameter Table: 1-1-4 Fast Read);
   times are a typical 3.3 V part's (Winbond W25Q128JV, 9.6 AC table).

     CS# low | 0x6B on IO0 (8 clocks) | address(24) on IO0 | 8 dummy clocks
             | data: 2 clocks a byte, IO3..IO0 = bits 7..4, then 3..0 | CS# high

   The flash changes its outputs on the SCK fall and we read them on the
   rise. [wait_ready] reads Status Register-1 (0x05) until WIP (bit 0) is
   0, before a read that follows a program or erase. *)
open Protodsl.Proto

type error = Bad_length | Busy_timeout

let%pin sck = output
let%pin io0 = inout and io1 = inout and io2 = inout and io3 = inout

(* CS# is active low, but an output rests low, which would select the
   flash whenever no transaction runs. So it is an inout with a pull-up:
   it rests released, that is high. *)
let%pin cs_n = inout

let t_half = cycles 4 (* SCK 7.5 MHz; fC is 104 MHz *)
let t_slch = ns 5 (* CS# low to the first SCK rise *)
let t_chsh = ns 5 (* the last SCK rise to CS# high *)
let t_shsl = ns 50 (* CS# high between commands *)

(* The 1-bit phases: IO0 is MOSI, IO1 is MISO. *)
let spi = line ~tx:io0 ~rx:io1 (Timing.clocked sck ~t_low:t_half ~t_high:t_half ~t_hold:(cycles 1))

let%param address = bits 24 and length = bits 16 (* bytes *) and max_polls = bits 16
let%to_host data = bits 8 ~depth:64
let%var left = bits 16 and byte = bits 8 and status = bits 8 and polls = bits 16

(* GAP: a line has one data pin each way; the data phase moves 4 bits a
   clock on IO3..IO0. What we would write:
     let quad = line ~rx:[ io3; io2; io1; io0 ] (Timing.clocked sck ...)
     receive quad [ stream data ~words:length ]
   So the data phase is bit-banged, one SCK cycle per nibble, read as
   conditions just before the rise (the flash drove them tCLQV = 7 ns
   after the fall). *)
let nibble = is io3 high @: is io2 high @: is io1 high @: is io0 high

let clock_in_nibble = seq [ hold t_half; byte := byte.:[3, 0] @: nibble; drive sck high; hold t_half; drive sck low ]

let select = seq [ drive cs_n low; hold t_slch ]
let deselect = seq [ hold t_chsh; drive cs_n high; hold t_shsl ] (* then it rests released: high *)

type read_state = Bytes

let%transaction fast_read_quad =
  [ branch (length ==:. 0) [ fail Bad_length ];
    left := length;
    (* IO2 and IO3 are WP# and HOLD# until the data phase (unless the part's
       QE bit is set): keep them high, and let go before the flash drives
       them on the fall after the last dummy clock *)
    drive io2 high;
    drive io3 high;
    select;
    send spi [ reserved (of_int ~width:8 0x6B); field address ];
    (* a drive between two transfers that continue a grid is a build error,
       even of pins not on the line: a hold breaks the grid *)
    hold (cycles 1);
    drive io2 released;
    drive io3 released;
    (* GAP: [skip] takes a build-time count; parts differ (SFDP gives the
       wait states), so a host-given dummy count would need [skip_bits n] *)
    send spi [ skip (of_int ~width:4 8) ];
    machine Bytes (function
      | Bytes ->
          [ clock_in_nibble;
            clock_in_nibble;
            (* GAP: no way to wait for room in a to_host FIFO; SCK could
               simply stop here, but a full FIFO drops the byte *)
            push data byte;
            left := left -:. 1;
            branch (left <>:. 0) [ goto Bytes ] ]);
    deselect ]

type poll_state = Poll

(* The status register repeats while CS# stays low, so one 0x05 and then
   byte after byte. *)
let%transaction wait_ready =
  [ polls := max_polls;
    select;
    send spi [ reserved (of_int ~width:8 0x05) ];
    machine Poll (function
      | Poll ->
          [ receive spi [ field status ];
            branch (lsb status) [ branch (polls ==:. 0) [ deselect; fail Busy_timeout ]; polls := polls -:. 1; goto Poll ] ]);
    deselect ]

let%process flash_reader = [ fast_read_quad; wait_ready ]

let%program qspi_board =
  chip
    [ place flash_reader
        [ sck => uo 0; cs_n => uio 0; io0 => uio 1; io1 => uio 2; io2 => uio 3; io3 => uio 4 ] ]
