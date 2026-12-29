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

(* A pull-up keeps CS# high while released. *)
let%pin cs_n = inout

let t_half = cycles 4 (* SCK 7.5 MHz; fC is 104 MHz *)
let t_slch = ns 5 (* CS# low to the first SCK rise *)
let t_chsh = ns 5 (* the last SCK rise to CS# high *)
let t_shsl = ns 50 (* CS# high between commands *)

(* ~stretch (r4-fit): a serial NOR flash is a static device; its data
   sheets give SCK a maximum frequency and minimum high / low times but no
   minimum frequency, so the controller may hold SCK between bits. The
   board accepts a phase up to 100 us *)
let clock = Timing.clocked ~sample:Rise sck ~t_low:t_half ~t_high:t_half ~t_hold:(cycles 1) ~stretch:(us 100)
let spi = line ~tx:io0 ~rx:io1 clock
let quad = line ~rx:(lanes [ io3; io2; io1; io0 ]) clock

let%param dummy = bits 8 (* SFDP wait states, normally 8 *)
let%param address = bits 24 and length = bits 16 (* bytes *)
let%param max_polls = bits 16 (* status bytes read before Busy_timeout; 0 reads one *)
let%to_host data = bits 8 ~depth:64
let%var left = bits 16 and status = bits 8 and polls = bits 16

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
    drive io2 released;
    drive io3 released;
    send spi [ skip dummy ];
    (* Pause SCK between bytes if the host falls behind. *)
    machine Bytes (function
      | Bytes ->
          [ wait (has_room data);
            receive quad [ stream data ];
            left := left -:. 1;
            branch (left <>:. 0) [ goto Bytes ] ]);
    deselect ]

type poll_state = Poll | Ready

(* The status register repeats while CS# stays low, so one 0x05 and then
   byte after byte. The tests between two bytes take longer than SCK's
   high phase, so SCK pauses (a hold) and the next byte starts fresh. *)
let%transaction wait_ready =
  [ polls := max_polls;
    select;
    send spi [ reserved (of_int ~width:8 0x05) ];
    machine Poll (function
      | Poll ->
          [ receive spi [ field status ];
            branch (~:(lsb status)) [ goto Ready ];
            branch (polls <:. 2) [ deselect; fail Busy_timeout ];
            polls := polls -:. 1;
            hold (cycles 1);
            goto Poll ]
      | Ready -> []);
    deselect ]

let%process flash_reader = [ fast_read_quad; wait_ready ]

(* IO0..IO3 on the chip's lane group uio 0..3 (io0 its leader, uio 0) *)
let%program qspi_board =
  chip
    [ place flash_reader
        [ sck => uo 0; cs_n => uio 4; io0 => uio 0; io1 => uio 1; io2 => uio 2; io3 => uio 3 ] ]
