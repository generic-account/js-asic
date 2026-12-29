(* ISO/IEC 7816-3 smart card reader (interface device), T = 0.

   Spec: ISO/IEC 7816-3:2006. SPEC CAVEAT: written from memory, the
   standard not at hand; the clause numbers are the 2006 edition's as I
   recall them:
   - 5.2.3 / 8.3 (Table 7): card clock f during the answer to reset 1 to
     5 MHz; here 60 MHz / 16 = 3.75 MHz (CLK, a 16-cycle period);
   - 7.1: etu = F / D clock cycles; default Fd = 372, Dd = 1: 372 clocks =
     5952 cycles at 60 MHz;
   - 6.2.2 (cold reset): VCC powered, I/O in reception (pulled up), CLK
     started, RST kept low for at least 400 clocks (tb) after CLK starts,
     then high; the card's answer starts between 400 and 40 000 clocks
     after the rise of RST (t1), else the reader deactivates;
   - 7.1: a character: a start bit (state A, low), 8 data bits, an even
     parity bit, 10 etu, the start bit's leading edge read at the fall,
     each bit read in the middle of its etu;
   - 7.2: the delay between the leading edges of two consecutive
     characters is at least 12 etu + the extra guard time (N etu, N = TC1;
     N = 255: 12 etu, for T = 0), and at least 16 etu between characters in
     opposite directions; the waiting time WT (initial 9600 etu) bounds the
     delay between a character's leading edge and the one before;
   - 7.3 (error signal and repetition, mandatory for T = 0): a receiver
     that finds a wrong parity drives I/O low from 10.5 +- 0.2 etu after the
     leading edge for 1 to 2 etu; the transmitter reads I/O at 11 +- 0.2
     etu and, if low, repeats the character at least 2 etu after the
     error signal;
   - 8.1 (TS): 0x3B direct convention (H = 1, LSB first), 0x3F inverse
     (L = 1, MSB first; read under direct rules as 0x03);
   - 8.2 (ATR): T0 (Y1 nibble: TA1 TB1 TC1 TD1 present; K historical
     bytes), TDi (Yi+1, T), K historical bytes, TCK (XOR of T0..TCK = 0)
     if any T other than 0 is indicated;
   - 10.3 (T = 0): the reader sends a 5-byte header CLA INS P1 P2 P3, then
     reads procedure bytes: 0x60 (NULL: wait), INS (all remaining data),
     INS xor 0xFF (one data byte), SW1 (0x6X except 0x60, 0x9X) then SW2.
     P3 is Lc (data to the card) or Le (from the card; 0 = 256).
   No PPS: Fi/Di stay at the default (TA1 is read and reported only).

   Feature probed: card clock output; etu = 372 clocks; ATR; parity error
   signal and character repetition; guard time.

   Pins: CLK, RST, VCC (outputs), I/O (open drain). CLK is its own
   process (a continuous 1010 pattern on an 8-cycle period line: a
   repeated send continues its grid, so CLK never stretches). The session
   (activation, ATR, then T = 0 commands from the host forever) is one
   transaction, because RST and VCC fall when a transaction ends (pins
   rest): deactivation is the host stopping it. *)
open Protodsl.Proto

let etu = 5952 (* 372 clocks of 16 cycles *)
let clk_div = 16
let e k = cycles (k * etu)

let%pin io = open_drain
let%pin clk = output
let%pin rst = output
let%pin vcc = output

(* ---------------- card clock ---------------- *)

let clk_line = line ~tx:clk ~idle:low (Timing.period (cycles (clk_div / 2)))
let%transaction run_clock = [ forever [ send clk_line [ reserved (of_int ~width:16 0xAAAA) ] ] ]
let%process card_clock = [ run_clock ]

(* ---------------- reader ---------------- *)

let dir_line = line ~tx:io ~rx:io ~bit_order:Lsb_first (Timing.period (cycles etu))
let inv_line = line ~tx:io ~rx:io ~bit_order:Msb_first (Timing.period (cycles etu))

let%from_host ctl = bits 1 ~depth:4 (* per command: 1 = data from the card (P3 = Le), 0 = to the card (P3 = Lc) *)
let%from_host hdr = bits 8 ~depth:16 (* CLA INS P1 P2 P3 per command *)
let%from_host tx_data = bits 8 ~depth:32
let%to_host atr = bits 8 ~depth:32 (* the ATR, TS as its logical value *)
let%to_host resp = bits 8 ~depth:32
let%to_host sw = bits 8 ~depth:8 (* SW1, SW2 per command *)

type err = No_atr | Bad_ts | Timeout | Parity | Bad_tck | Bad_proc

let%var inv = bits 1 and rb = bits 8 and tb = bits 8 and pok = bits 1
let%var y = bits 4 and k = bits 4 and tck = bits 1 and x = bits 8 and ph = bits 4 and lvl = bits 3
let%var nx = bits 8 and xg = bits 22 and tries = bits 3 and card_last = bits 1
let%var dir = bits 1 and hc = bits 3 and ins = bits 8 and rem = bits 9 and one = bits 1 and tp = bits 1
let%anchor rr = anchor (* RST's rise *)
let%anchor cs = anchor (* the leading edge of the last character, either way *)

let wt = window (cycles 0) (e 9600)
let char_even = chars ~parity:`Even ~ok:pok ~stop:1 [ field rb ]
let char_odd = chars ~parity:`Odd ~ok:pok ~stop:1 [ field rb ]

(* ph: 1 T0, 2 TA, 3 TB, 4 TC, 5 TD, 6 historical, 7 TCK, 8 procedure, 9 data from the card, 10 SW2 *)
type st = Rx | Got | Next | Atr_done | Cmd | Tx_next | Tx | Send | Tx_done

let%transaction session =
  [ drive vcc high;
    hold (us 100) (* VCC up; the host starts CLK in this time *);
    hold (cycles (512 * clk_div)) (* RST low for 512 clocks (>= 400) *);
    drive rst high;
    hold ~mark:rr (cycles 1);
    receive ~from:rr ~at:(window (cycles (400 * clk_div)) (cycles (40_000 * clk_div))) ~else_:[ fail No_atr ] ~mark:cs dir_line [ char_even ];
    branch (rb ==:. 0x3B) [] ~else_:[ branch (rb ==:. 0x03) [ inv := vdd ] ~else_:[ fail Bad_ts ] ];
    push atr (mux2 inv (of_int ~width:8 0x3F) (of_int ~width:8 0x3B));
    ph := of_int ~width:4 1;
    lvl := of_int ~width:3 1;
    card_last := vdd;
    machine Rx (function
      | Rx ->
          [ hold (cycles 1) (* a fresh receive: ~at is for a transfer that does not continue the grid *);
            branch inv
              [ receive ~mark:cs ~from:cs ~at:wt ~else_:[ fail Timeout ] inv_line [ char_odd ]; rb := ~:rb ]
              ~else_:[ receive ~mark:cs ~from:cs ~at:wt ~else_:[ fail Timeout ] dir_line [ char_even ] ];
            branch (~:pok)
              [ (* error signal: from 10.5 etu (the stop bit's read) to 12 etu *)
                drive io low;
                hold ~from:cs (e 12);
                drive io released;
                tries := tries +:. 1;
                branch (tries ==:. 4) [ fail Parity ];
                goto Rx ];
            tries := zero 3;
            card_last := vdd;
            goto Got ]
      | Got ->
          [ branch (ph <:. 8) [ x := x ^: rb; push atr rb ];
            branch (ph ==:. 1) [ y := rb.:[7, 4]; k := rb.:[3, 0]; goto Next ];
            branch (ph ==:. 4) [ branch (lvl ==:. 1) [ nx := rb ]; goto Next ];
            branch (ph ==:. 5) [ y := rb.:[7, 4]; branch (rb.:[3, 0] <>:. 0) [ tck := vdd ]; lvl := lvl +:. 1; goto Next ];
            branch (ph ==:. 6) [ k := k -:. 1; goto Next ];
            branch (ph ==:. 7) [ branch (x <>:. 0) [ fail Bad_tck ]; goto Atr_done ];
            branch (ph ==:. 8)
              [ branch (rb ==:. 0x60) [ goto Rx ];
                branch ((rb ==: ins) |: (rb ==: ~:ins))
                  [ one := rb ==: ~:ins; branch dir [ ph := of_int ~width:4 9; goto Rx ] ~else_:[ tp := vdd; goto Tx_next ] ];
                branch ((rb.:[7, 4] ==:. 6) |: (rb.:[7, 4] ==:. 9)) [ push sw rb; ph := of_int ~width:4 10; goto Rx ];
                fail Bad_proc ];
            branch (ph ==:. 9)
              [ push resp rb; rem := rem -:. 1; branch (one |: (rem ==:. 0)) [ ph := of_int ~width:4 8 ]; goto Rx ];
            branch (ph ==:. 10) [ push sw rb; goto Cmd ];
            goto Next (* TA, TB *) ]
      | Next ->
          [ branch (lsb y) [ y := y.:[3, 1] @: gnd; ph := of_int ~width:4 2; goto Rx ];
            branch (bit y 1) [ y := y.:[3, 2] @: zero 2; ph := of_int ~width:4 3; goto Rx ];
            branch (bit y 2) [ y := msb y @: zero 3; ph := of_int ~width:4 4; goto Rx ];
            branch (msb y) [ y := zero 4; ph := of_int ~width:4 5; goto Rx ];
            branch (k <>:. 0) [ ph := of_int ~width:4 6; goto Rx ];
            branch tck [ ph := of_int ~width:4 7; goto Rx ];
            goto Atr_done ]
      | Atr_done ->
          [ (* the extra guard time, N etu (N = 255: none, T = 0) *)
            xg := zero 22;
            branch (nx <>:. 255)
              [ xg := zero 2 @: nx @: zero 12;
                xg := xg +: (zero 4 @: nx @: zero 10);
                xg := xg +: (zero 5 @: nx @: zero 9);
                xg := xg +: (zero 6 @: nx @: zero 8);
                xg := xg +: (zero 8 @: nx @: zero 6) ];
            goto Cmd ]
      | Cmd -> [ pop ctl ~into:dir; hc := zero 3; tp := gnd; goto Tx_next ]
      | Tx_next ->
          [ branch tp
              [ branch (rem ==:. 0) [ ph := of_int ~width:4 8; goto Rx ]; pop tx_data ~into:tb; rem := rem -:. 1; goto Tx ]
              ~else_:
                [ pop hdr ~into:tb;
                  branch (hc ==:. 1) [ ins := tb ];
                  branch (hc ==:. 4) [ rem := gnd @: tb; branch (dir &: (tb ==:. 0)) [ rem := of_int ~width:9 256 ] ];
                  hc := hc +:. 1;
                  goto Tx ] ]
      | Tx ->
          [ (* guard time: 16 etu after the card's character, 12 + N after ours *)
            branch card_last [ hold ~from:cs (e 16) ] ~else_:[ hold ~from:cs (e 12) ];
            hold (cycles_of xg);
            goto Send ]
      | Send ->
          [ branch inv
              [ send ~mark:cs inv_line [ chars ~parity:`Odd ~stop:1 [ field (~:tb) ] ] ]
              ~else_:[ send ~mark:cs dir_line [ chars ~parity:`Even ~stop:1 [ field tb ] ] ];
            (* the send ends at 11 etu (its stop bit's end, as the
               interpreter times a chars send): the error signal is read
               there, 11 +- 0.2 etu; [hold ~from:cs (e 11)] here is a
               Timing_violation (it starts a cycle after its end) *)
            branch (is io low)
              [ (* the card's error signal: repeat 2 etu after it ends *)
                wait (is io high);
                hold (e 2);
                tries := tries +:. 1;
                branch (tries ==:. 4) [ fail Parity ];
                goto Send ];
            tries := zero 3;
            card_last := gnd;
            goto Tx_done ]
      | Tx_done ->
          [ branch tp
              [ branch (one |: (rem ==:. 0)) [ ph := of_int ~width:4 8; goto Rx ] ~else_:[ goto Tx_next ] ]
              ~else_:[ branch (hc ==:. 5) [ ph := of_int ~width:4 8; goto Rx ] ~else_:[ goto Tx_next ] ] ]) ]

let%process reader = [ session ]

let%program board =
  chip [ place card_clock [ clk => uo 0 ]; place reader [ rst => uo 1; vcc => uo 2; io => uio 0 ] ]

let programs = [ ("board", board) ]
