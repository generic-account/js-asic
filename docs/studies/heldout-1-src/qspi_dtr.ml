(* Quad SPI NOR flash, Fast Read Quad I/O DTR (EDh), 1-4D-4D, SPI mode 0
   (Winbond W25Q128JV-DTR / W25Q256JV "Fast Read Quad I/O DTR"; JEDEC
   JESD216 SFDP calls it (1-4-4) DTR read):

     CS# low | EDh on IO0, SDR, 8 clocks
             | A23..A0 on IO3..IO0, both edges: 3 clocks (6 nibbles)
             | M7..M0, both edges: 1 clock
             | dummy clocks (SFDP; 7 here at fC <= 80 MHz)
             | data, both edges: 1 byte a clock, high nibble first;
               the flash changes its outputs after each edge, so a nibble
               is read at the edge after the one that launched it
             | CS# high

   GAP (DTR): a clocked line moves one bit time per clock: data changes
   once (t_hold after the first phase starts) and is read at one edge
   ([~sample:Rise] or [Fall]). There is no both-edges timing.
   WORKAROUND, three engines:
   - the controller sends EDh as SDR, then bit-bangs the 8 address/mode
     nibbles (drive the 4 IOs from the address bits, hold, toggle SCK),
     then runs SCK for the dummy and data clocks with a [skip] on a
     clock-only line;
   - two readers, [clocked_by] SCK, one sampling on the rise (high
     nibbles), one on the fall (low nibbles), each skipping the 12 +
     dummy edges before the data and streaming 2 nibbles a word; the host
     interleaves them (byte i = rise word nibble i, fall word nibble i).
   Costs: 2 extra engines, 4x the ports on IO0..3 (each reader reads all
   four), the address phase at bit-bang speed (~16 cycles a half clock),
   and the host merging two FIFOs. *)
open Protodsl.Proto

let half = match Sys.getenv_opt "HALF" with Some s -> int_of_string s | None -> 5

type error = Bad_length

let%pin sck = output
let%pin cs_n = inout (* pulled up *)
let%pin io0 = inout and io1 = inout and io2 = inout and io3 = inout

let%param address = bits 24 and mode = bits 8
let%param dummy = bits 8 and length = bits 16
let%var nclk = bits 16

let t_slch = ns 5 and t_chsh = ns 5 and t_shsl = ns 50

(* SDR command clock: 7.5 MHz *)
let spi = line ~tx:io0 (Timing.clocked ~sample:Rise sck ~t_low:(cycles 4) ~t_high:(cycles 4) ~t_hold:(cycles 1))

(* dummy and data clocks: SCK only (the IOs are the flash's) *)
let clock_only = line ~tx:io0 (Timing.clocked ~sample:Rise sck ~t_low:(cycles half) ~t_high:(cycles half))

let level b io = branch b [ drive io high ] ~else_:[ drive io low ]

(* nibble k (0 first) of the 32 address + mode bits, IO3 = its msb *)
let nibble am k =
  let bit j = select am (31 - (4 * k) - j) (31 - (4 * k) - j) in
  seq [ level (bit 0) io3; level (bit 1) io2; level (bit 2) io1; level (bit 3) io0 ]

let dtr_address =
  let am = address @: mode in
  seq
    (List.concat
       (List.init 8 (fun k ->
            [ nibble am k; hold (ns 10) (* setup *); drive sck (if k mod 2 = 0 then high else low); hold (ns 10) (* hold *) ])))

let%transaction fast_read_quad_dtr =
  [ branch (length ==:. 0) [ fail Bad_length ];
    nclk := uresize dummy 16 +: length;
    drive io2 high;
    drive io3 high (* WP#, HOLD# until the address *);
    drive cs_n low;
    hold t_slch;
    send spi [ reserved (of_int ~width:8 0xED) ];
    dtr_address;
    drive io0 released;
    drive io1 released;
    drive io2 released;
    drive io3 released;
    send clock_only [ skip nclk ];
    hold t_chsh;
    drive cs_n high;
    hold t_shsl ]

let%process dtr_controller = [ fast_read_quad_dtr ]

(* ---------------- readers ---------------- *)

let%pin r_sck = input and r_cs = input
let%pin r0 = input and r1 = input and r2 = input and r3 = input
let%param words = bits 16 (* bytes / 2 *)
(* the dummy clocks: SFDP says 7 for EDh at <= 80 MHz on this part; a
   run-time count is a skip loop on the barrel (6 ops an edge) *)
let r_dummy = match Sys.getenv_opt "RDUMMY" with Some s -> int_of_string s | None -> 7

let rx edge = line ~rx:(lanes [ r3; r2; r1; r0 ]) (Timing.clocked_by ~min_period:(cycles (2 * half)) ~sample:edge r_sck)
let%to_host hi_nibbles = bits 8 ~depth:64
let%to_host lo_nibbles = bits 8 ~depth:64

let reader edge fifo =
  [ wait (falls r_cs);
    (* on lanes a skip counts wire bits: 4 a clock edge *)
    receive (rx edge) [ skip (of_int ~width:8 (4 * (12 + r_dummy))); stream fifo ~words ] ]

let%transaction read_rises = reader Rise hi_nibbles
let%transaction read_falls = reader Fall lo_nibbles
let%process rise_reader = [ read_rises ]
let%process fall_reader = [ read_falls ]

(* three engines: the default chip has two *)
let%program qspi_dtr_board =
  chip ~engines:Chip.[ times 3 std ]
    [ place dtr_controller [ sck => uio 5; cs_n => uio 0; io0 => uio 1; io1 => uio 2; io2 => uio 3; io3 => uio 4 ];
      place rise_reader [ r_sck => uio 5; r_cs => uio 0; r0 => uio 1; r1 => uio 2; r2 => uio 3; r3 => uio 4 ];
      place fall_reader [ r_sck => uio 5; r_cs => uio 0; r0 => uio 1; r1 => uio 2; r2 => uio 3; r3 => uio 4 ] ]

let programs = [ ("qspi_dtr", qspi_dtr_board) ]
