(* X10 powerline transmitter (the side a PL513/TW523 interface's host
   plays, here generating the 120 kHz carrier itself).

   Spec: X10 "Technical Note: X-10 Powerline Carrier (PLC) Technology"
   ("X-10 transmission theory") and the TW523/PL513 "Technical Note"
   (X-10 Inc.). Written from memory, without the documents at hand (spec
   caveat), with these numbers:
   - a binary 1 is a 1 ms burst of 120 kHz at a zero crossing of the AC
     line, a 0 is no burst; for 3-phase distribution the burst is repeated
     at 2.778 ms and 5.556 ms after the crossing (60 and 120 degrees of a
     60 Hz half cycle, the zero crossings of the other two phases);
   - every bit is sent true then complemented, on two consecutive half
     cycles, except the start code 1110, sent as is (4 half cycles);
   - a code is start code, house code (4 bits) and key code (5 bits: the
     unit or function code, D16 = 1 for a function), 22 half cycles = 11
     cycles of the line; every code is sent twice back to back, and "there
     must be 3 power line cycles between each group of 2 codes";
   - house codes A..P (H1 H2 H4 H8): A 0110 B 1110 C 0010 D 1010 E 0001
     F 1001 G 0101 H 1101 I 0111 J 1111 K 0011 L 1011 M 0000 N 1000 O 0100
     P 1100; unit codes use the same table with D16 = 0; functions: All
     Units Off 00001, All Lights On 00011, On 00101, Off 00111, Dim 01001,
     Bright 01011, ...;
   - the TW523 gives the zero crossing as a 60 Hz square wave (one edge per
     crossing); the transmission must start within 200 us of the crossing
     (TW523 note: "within 200 us of the zero crossing point" from memory).
   1 cycle = 16.67 ns: 120 kHz = 500 cycles a period, 1 ms = 60000 cycles =
   120 periods; 2.778 ms = 1/360 s = 166 667 cycles, 5.556 ms = 333 333. *)
open Protodsl.Proto

let%pin zc = input and tx = output

(* The carrier: Manchester (1 = low, then high) on a 500-cycle bit gives
   one 120 kHz period per 1 bit, so 120 ones are the 1 ms burst; tx idles
   low (no carrier). *)
let carrier = line ~tx ~idle:low ~coding:Manchester (Timing.period (cycles 500))
let burst = [ reserved (ones 120) ]

(* House code table, H1 first (the MSB here is H1, sent first). *)
let%table house = table ~width:4 [ 0b0110; 0b1110; 0b0010; 0b1010; 0b0001; 0b1001; 0b0101; 0b1101; 0b0111; 0b1111; 0b0011; 0b1011; 0b0000; 0b1000; 0b0100; 0b1100 ]

(* a command: bits 8..5 the house letter (0 = A .. 15 = P), bits 4..0 the
   key code D1 D2 D4 D8 D16, D1 the MSB (sent first) *)
let%from_host cmds = bits 9
let%param three_phase = bits 1
let%var c = bits 9 and code = bits 9 and pat = bits 22 and k = bits 5 and rep = bits 1 and gapn = bits 3
let%anchor zx = anchor

let crossing = rises zc |: falls zc

type st = Next | Half | Gap

let%transaction xmit =
  [ machine Next (function
      | Next ->
          [ pop cmds ~into:c;
            code := house.%(c.:[8, 5]) @: c.:[4, 0];
            (* start code 1110, then each bit and its complement *)
            pat := concat_msb (List.map (fun b -> if b then vdd else gnd) [ true; true; true; false ]
                   @ List.concat_map (fun i -> [ code.:[i, i]; ~:(code.:[i, i]) ]) [ 8; 7; 6; 5; 4; 3; 2; 1; 0 ]);
            k := of_int ~width:5 22;
            rep := gnd;
            goto Half ]
      | Half ->
          [ wait crossing;
            branch (msb pat)
              [ send ~mark:zx carrier burst;
                (* WORKAROUND: a 1-cycle hold before each anchored burst: a
                   send right after a send on its line continues its grid,
                   and ~at is for a fresh transfer only (a build error) *)
                branch three_phase
                  [ hold (cycles 1);
                    send ~from:zx ~at:(exactly (cycles 166_667)) carrier burst;
                    hold (cycles 1);
                    send ~from:zx ~at:(exactly (cycles 333_333)) carrier burst ] ];
            pat := pat.:[20, 0] @: gnd;
            k := k -: of_int ~width:5 1;
            branch (k <>: zero 5) [ goto Half ];
            (* the second copy, back to back *)
            branch (~:rep)
              [ rep := vdd;
                k := of_int ~width:5 22;
                pat := concat_msb (List.map (fun b -> if b then vdd else gnd) [ true; true; true; false ]
                       @ List.concat_map (fun i -> [ code.:[i, i]; ~:(code.:[i, i]) ]) [ 8; 7; 6; 5; 4; 3; 2; 1; 0 ]);
                goto Half ];
            gapn := of_int ~width:3 6;
            goto Gap ]
      | Gap ->
          (* 3 cycles of the line = 6 crossings without a burst *)
          [ wait crossing; gapn := gapn -: of_int ~width:3 1; branch (gapn <>: zero 3) [ goto Gap ] ~else_:[ goto Next ] ]) ]

let%process x10_tx = [ xmit ]
let%program x10_board = chip [ place x10_tx [ zc => ui 0; tx => uo 0 ] ]
let programs = [ ("x10_board", x10_board) ]
