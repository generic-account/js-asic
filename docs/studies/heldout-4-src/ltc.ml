(* SMPTE linear timecode (LTC) reader, and a generator as its partner
   (SMPTE ST 12-1:2008, "Time and Control Code", clause 9 "Linear time
   code" and its bit assignment table; IEC 60461 is the same code).

   SPEC CAVEAT: ST 12-1 was not at hand; the values below are from memory
   of it, marked [12-1 (mem)].

   - Code [12-1 (mem) 9.1]: 80 bits a frame, biphase mark: every bit
     starts with a transition, a 1 has another in its middle. Bit rate
     80 x the frame rate: 2400 bit/s at 30 fps (25000 cycles a bit at
     60 MHz), 2000 at 25 fps.
   - Bits [12-1 (mem), bit assignment table, 30-frame]: 0-3 frame units,
     4-7 binary group 1, 8-9 frame tens, 10 drop frame, 11 colour frame,
     12-15 BG2, 16-19 seconds units, 20-23 BG3, 24-26 seconds tens, 27
     biphase mark polarity correction, 28-31 BG4, 32-35 minutes units,
     36-39 BG5, 40-42 minutes tens, 43 BGF0, 44-47 BG6, 48-51 hours units,
     52-55 BG7, 56-57 hours tens, 58 BGF1 (reserved/clock), 59 BGF2, 60-63
     BG8, 64-79 the sync word 0011 1111 1111 1101 (bit 64 first). Each
     field is sent LSB first (bit 0 first).
   - Polarity correction [12-1 (mem)]: bit 27 makes the number of 0s in
     the 80 bits even, so every frame starts with the same edge.
   - Reading [12-1 (mem), the sync word's purpose]: the sync word gives
     the frame boundary and the direction: read forward it ends 0..01,
     read backwards (tape played in reverse) the bits come 79 first and
     the word reads 1011 1111 1111 1100. Readers must follow 1/10 to 10x
     play speed (shuttle); the standard asks the code to be readable
     over a wide speed range, the 0.1x-10x here is the probe's.

   The reader decodes edge to edge, not on a bit grid: each interval is a
   half or a whole bit by a threshold of 3/4 of the last whole bit, which
   follows the speed bit by bit (the language's Coding.biphase_mark reads
   on a fixed grid with no resync, so it cannot follow a speed change:
   see results). Two 80-bit shift registers hold the bits in each order;
   the sync word at the end of one says forward, at the start of the
   other backward, and a frame is pushed once 80 bits have come since the
   last sync word. *)
open Protodsl.Proto

let bit_1x = 25_000 (* 30 fps: 2400 bit/s [12-1 (mem)] *)

(* bits 64..79, bit 64 first [12-1 (mem)]: as a 16-bit value with bit k
   = frame bit 64 + k *)
let sync = 0xBFFC

(* ---------------- reader ---------------- *)

(* half a bit at 10x (30 fps) is 1250 cycles; the other side's promise
   (min_gap) lets the build check that the work between edges fits *)
let%pin ltc_in = min_gap (us 20) input

let%to_host frames = bits 64 ~depth:4 (* bits 0..63 of a frame, bit k at k, in either direction *)
let%to_host info = bits 19 ~depth:4 (* backward @ the last whole bit's length in cycles (the play speed) *)
let%var dt = bits 18 and thr = bits 18 and per = bits 18 and h1 = bits 18 and half = bits 1 and b = bits 1
let%var f = bits 80 (* newest bit at 79: forward order *)
let%var r = bits 80 (* newest bit at 0: backward order *)
let%var n = bits 7 (* bits since the last sync word, saturating at 127 *)

let shift_in =
  seq
    [ f := b @: f.:[79, 1];
      r := r.:[78, 0] @: b;
      branch (n <>:. 127) [ n := n +:. 1 ];
      branch (f.:[79, 64] ==:. sync)
        [ branch (n ==:. 80) [ push frames f.:[63, 0]; push info (gnd @: per) ]; n := zero 7 ]
        ~else_:[ branch (r.:[15, 0] ==:. sync) [ branch (n ==:. 80) [ push frames r.:[79, 16]; push info (vdd @: per) ]; n := zero 7 ] ] ]

let%transaction read_ltc =
  [ per := zero 18;
    half := gnd;
    n := zero 7;
    forever
      [ (* an edge: [dt] is the time since the last one; no edge for 5 ms
           (over a whole bit at 0.1x, 4.2 ms): signal lost *)
        wait ~elapsed:dt ~timeout:(ms 5) ~else_:[ per := zero 18; half := gnd; n := zero 7 ] (rises ltc_in |: falls ltc_in);
        thr := srl per 1;
        thr := thr +: srl per 2 (* 3/4 of the last whole bit *);
        branch (dt <: thr)
          [ (* half a bit: the second half of a 1 completes it *)
            branch half [ half := gnd; b := vdd; per := dt +: h1; shift_in ] ~else_:[ half := vdd; h1 := dt ] ]
          ~else_:
            [ (* a whole bit: a 0; after a lone half, the phase was lost *)
              branch half [ half := gnd; n := zero 7 ];
              b := gnd;
              per := dt;
              shift_in ] ] ]

let%process ltc_reader = [ read_ltc ]

let%program ltc_read_board = chip [ place ltc_reader [ ltc_in => ui 0 ] ]

(* ---------------- generator (the partner) ---------------- *)

(* At 1x, 30 fps, from the host's frames (bits 0..63, bit 27 set here). *)
let%pin ltc_out = output
(* Direct form: [~coding:Coding.biphase_mark] on a [bit_1x] period line
   and [send gen_line [ field d; reserved (of_int ~width:16 sync) ]]; it
   runs on the interpreter (an earlier version of this file passed the
   loop bench with it) but the barrel has no lowering for cell codings
   (Coding.cells), and a refused process stops the whole module from
   building for the barrel checker. Workaround: NRZI on half-bit cells, a
   bit b as the cells [0; not b] (a 0 cell changes the level), each data
   bit a 2-bit field. *)
let gen_line = line ~tx:ltc_out ~idle:low ~bit_order:Lsb_first ~coding:Nrzi (Timing.period (cycles (bit_1x / 2)))
let cells_of_byte v = List.fold_left (fun acc k -> acc lor ((1 - ((v lsr k) land 1)) lsl ((2 * k) + 1))) 0 (List.init 8 Fun.id)
let%table cells_t = table ~width:16 (List.init 256 cells_of_byte) (* a byte's 16 cells, LSB first: 0, not b *)
let cw = Array.init 8 (fun k -> Declare.var (Printf.sprintf "cw%d" k) (bits 16))
let sync_cells = List.fold_left (fun acc k -> acc lor ((1 - ((sync lsr k) land 1)) lsl ((2 * k) + 1))) 0 (List.init 16 Fun.id)
let%from_host tc = bits 64 ~depth:4
let%var d = bits 64 and x = bits 32

let%transaction generate =
  [ forever
      [ pop tc ~into:d;
        (* bit 27: the 63 others' parity, inverted (the sync word has 13
           1s, so the 64 data bits need an odd number for 80 - ones even) *)
        x := d.:[63, 32] ^: (d.:[31, 28] @: gnd @: d.:[26, 0]);
        x := zero 16 @: (x.:[31, 16] ^: x.:[15, 0]);
        x := zero 24 @: (x.:[15, 8] ^: x.:[7, 0]);
        x := zero 28 @: (x.:[7, 4] ^: x.:[3, 0]);
        x := zero 30 @: (x.:[3, 2] ^: x.:[1, 0]);
        d := d.:[63, 28] @: ~:(x.:(1) ^: x.:(0)) @: d.:[26, 0];
        (* the 128 cells of the 64 data bits, a byte at a time by a table *)
        seq (List.init 8 (fun k -> cw.(k) := cells_t.%(d.:[(8 * k) + 7, 8 * k])));
        send gen_line (Array.to_list (Array.map field cw) @ [ reserved (of_int ~width:32 sync_cells) ]) ] ]

let%process ltc_generator = [ generate ]

let%program ltc_loop_board = chip [ place ltc_generator [ ltc_out => uo 0 ]; place ltc_reader [ ltc_in => ui 0 ] ]

let programs = [ ("ltc_read_board", ltc_read_board); ("ltc_loop_board", ltc_loop_board) ]
