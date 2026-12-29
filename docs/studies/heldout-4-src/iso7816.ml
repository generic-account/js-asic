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
let%var dir = bits 1 and hc = bits 3 and ins = bits 8 and rem = bits 9 and one = bits 1 and tp = bits 1 and sig_seen = bits 1
let%anchor rr = anchor (* RST's rise *)
let%anchor cs = anchor (* the leading edge of the last character, either way *)

let wt = window (cycles 0) (e 9600)
let char_even () = chars ~parity:`Even ~ok:pok ~stop:1 [ field rb ]
let char_odd () = chars ~parity:`Odd ~ok:pok ~stop:1 [ field rb ]

(* ph: 1 T0, 2 TA, 3 TB, 4 TC, 5 TD, 6 historical, 7 TCK, 8 procedure, 9 data from the card, 10 SW2 *)
type st = Rx | Got | Next | Atr_done | Cmd | Tx_next | Tx | Send | Tx_done
type wst = Wait | Late

(* Two forms of the timing:
   - anchored (the direct form, interpreter only): the answer window from
     RST's rise ([receive ~from:rr ~at:(window 400 40000 clocks)]), WT
     from the last leading edge ([~from:cs ~at:(window 0 WT)]), the error
     signal's end, the guard times ([hold ~from:cs]). The barrel refuses
     anchors over 2^15 cycles (32 704; 12 etu is 71 424): "~at over 2^15
     cycles from its anchor".
   - chip form: the answer window's upper end as a [machine ~on] on
     [stable (is io high)] (from reset, so the activation's time is
     added; the 400-clock lower limit is not checked); WT not bounded
     (past the condition unit's reach, below); the
     guard times and the error signal as plain holds after the transfer
     (they are "at least" times: the run only adds). *)
let session_steps ~anchored =
  let rx_char ln invert =
    let ch () = if invert then char_odd () else char_even () in
    if anchored then [ receive ~mark:cs ~from:cs ~at:wt ~else_:[ fail Timeout ] ln [ ch () ] ] @ (if invert then [ rb := ~:rb ] else [])
    else
      (* WT is not bounded on the chip form: 9600 etu (57 139 200 cycles,
         952 ms) is past the condition unit's [stable] reach ("56 held
         entries chained (at most 4095 x 256 cycles each); the condition
         unit has 4 with a counter"); the host's stop (deactivation) is the
         timeout *)
      [ receive ln [ ch () ] ] @ (if invert then [ rb := ~:rb ] else [])
  in
  let after_rx t = if anchored then hold ~from:cs (e t) else hold (cycles ((t * etu) - (21 * etu / 2))) in
  let after_tx t = if anchored then hold ~from:cs (e t) else hold (cycles ((t - 11) * etu)) in
  [ drive vcc high;
    hold (us 100) (* VCC up; the host starts CLK in this time *);
    hold (cycles (512 * clk_div)) (* RST low for 512 clocks (>= 400) *);
    drive rst high;
    (if anchored then hold ~mark:rr (cycles 1) else hold (cycles 1));
    (if anchored then receive ~from:rr ~at:(window (cycles (400 * clk_div)) (cycles (40_000 * clk_div))) ~else_:[ fail No_atr ] ~mark:cs dir_line [ char_even () ]
     else
       machine Wait ~on:[ (stable (is io high) ~for_:(cycles ((40_000 * clk_div) + 6000 + (512 * clk_div))), Late) ] (function
         | Wait -> [ receive dir_line [ char_even () ] ]
         | Late -> [ fail No_atr ]));
    branch (rb ==:. 0x3B) [] ~else_:[ branch (rb ==:. 0x03) [ inv := vdd ] ~else_:[ fail Bad_ts ] ];
    push atr (mux2 inv (of_int ~width:8 0x3F) (of_int ~width:8 0x3B));
    ph := of_int ~width:4 1;
    lvl := of_int ~width:3 1;
    card_last := vdd;
    machine Rx (function
      | Rx ->
          [ hold (cycles 1) (* a fresh receive: ~at is for a transfer that does not continue the grid *);
            branch inv
              (rx_char inv_line true)
              ~else_:(rx_char dir_line false);
            branch (~:pok)
              [ (* error signal: from 10.5 etu (the stop bit's read) to 12 etu *)
                drive io low;
                after_rx 12;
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
            branch card_last [ after_rx 16 ] ~else_:[ after_tx 12 ];
            hold (cycles_of xg);
            goto Send ]
      | Send ->
          [ branch inv
              [ (if anchored then send ~mark:cs inv_line else send inv_line) [ chars ~parity:`Odd ~stop:1 [ field (~:tb) ] ] ]
              ~else_:[ (if anchored then send ~mark:cs dir_line else send dir_line) [ chars ~parity:`Even ~stop:1 [ field tb ] ] ];
            (* the card's error signal. Read at 11 etu ([hold ~from:cs (e 11);
               branch (is io low)]) it was a Timing_violation, and the
               branch right after the send (which ends at 11 etu, the stop
               bit's end) read I/O high although the card held it low from
               10.5 etu. Workaround: wait for I/O low up to half an etu
               after the send (to 11.5 etu). *)
            sig_seen := vdd;
            wait (is io low) ~timeout:(cycles (etu / 2)) ~else_:[ sig_seen := gnd ];
            branch sig_seen
              [ (* the card's error signal: repeat 2 etu after it ends (+ N) *)
                wait (is io high);
                hold (e 2);
                hold (cycles_of xg) (* and the guard time: 14 + N etu from the rejected one's start *);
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

let%transaction session = session_steps ~anchored:false
let%process reader = [ session ]

let%program board =
  chip [ place card_clock [ clk => uo 0 ]; place reader [ rst => uo 1; vcc => uo 2; io => uio 0 ] ]

(* the anchored form, declared on the neutral target only (the barrel
   checker refuses it as it is declared) *)
let neutral = match !target with Neutral -> true | Barrel _ -> false
let board_anchored =
  lazy
    (let session = Declare.transaction "session" (session_steps ~anchored:true) in
     let reader = Declare.process "reader" [ session ] in
     Declare.program "board_anchored" (chip [ place card_clock [ clk => uo 0 ]; place reader [ rst => uo 1; vcc => uo 2; io => uio 0 ] ]))

let programs = ("board", board) :: (if neutral then [ ("board_anchored", Lazy.force board_anchored) ] else [])
