(* Sony SIRC infrared remote: transmitter with its 40 kHz carrier, and a
   receiver behind an IR receiver module (demodulated, active low).

   SPEC CAVEAT: Sony has published no SIRC standard. Every value below is
   from the de-facto description (SB-Projects "Sony SIRC protocol", the
   usual reference), written from memory without it at hand:
   - carrier 40 kHz, duty 1/3 to 1/4 recommended (here 1/3: 500 of 1500
     cycles high, 40.000 kHz exactly);
   - unit T = 600 us. Header: a 4T burst (2.4 ms), then a 1T space. A bit
     is a burst then a 1T space: 1 = 2T (1.2 ms) of burst, 0 = 1T (600 us)
     (pulse-width code on the burst);
   - bits LSB first: a 7-bit command, then the address: 5 bits (12-bit
     frame), 8 bits (15-bit frame), or 5 bits + an 8-bit extended field
     (20-bit frame). The receiver tells the three apart by length;
   - a held key repeats the frame every 45 ms, start to start; a remote
     sends at least 3 frames (receivers want 3).

   Feature probed: the carrier on a pulse-width code; 12/15/20-bit frames
   told apart by length; the 45 ms frame period.

   Expression: the carrier is not a line feature (there is no carrier
   modifier on Timing.pulses). Two forms:
   - board (chip form): an NRZ period line of 500-cycle cells; a burst of
     kT is 24k carrier periods "100" sent as a constant (72 cells per T),
     a space 72 zero cells. The pulse-width code is the frame: per bit
     [burst T; branch bit [burst T]; space T].
   - board_cells (direct-ish form): Coding.cells ~n:3: one line bit is one
     carrier period, a 1 is the carrier "100", a 0 dark; a burst of kT is
     24k ones. Same frame. The coding has no barrel lowering (no port cell
     table), so this one is interpreter only.
   The direct form would be [Timing.pulses ~carrier:(cycles 1500, cycles 500)]
   with symbols zero = [(high, us 600); (low, us 600)], one = [(high,
   us 1200); (low, us 600)], a start symbol in ~others: not in the language.
   The 45 ms period: anchors, [send ~from:fs ~mark:fs ~at:(exactly (ms 45))]. *)
open Protodsl.Proto

let t_unit = 36_000 (* T = 600 us *)
let cell = 500 (* a third of a 40 kHz period: 1500 cycles = 40.000 kHz *)
let per_t = 24 (* carrier periods in T: 600 us * 40 kHz *)
let frame_period = ms 45

(* ---------------- transmitter ---------------- *)

let%pin ir_led = output

(* host interface: the code (LSB first on the wire: command bits 0..6,
   then the address and extended bits), the frame length (0: 12, 1: 15,
   2: 20 bits) and the number of frames (a held key: 3 or more) *)
let%param code = bits 20
let%param kind = bits 2
let%param frames = bits 4
let%var d = bits 20 and n = bits 5 and nb = bits 5 and left = bits 4
let%anchor fs = anchor (* the start of the frame's header burst *)

type tst = First | Bit | Next

(* the frame, over a burst of k units and a space of one, as items.
   ~anchored: the 45 ms period by an anchor (send ~from ~mark ~at); else
   the frame is padded with dark units to 75 T (= 45 ms) on its own grid:
   the barrel's anchors are 16 bits (at most 32 704 cycles), 45 ms is
   2 700 000. *)
let%var u = bits 7 (* units of T sent in this frame *)

let frame_steps ~anchored ~burst ~space ln =
  let setup = [ d := code; n := zero 5; u := of_int ~width:7 5 ] in
  let header = [ burst 4; space ] in
  let next_frame =
    if anchored then [ hold (cycles 1); send ~from:fs ~mark:fs ~at:(exactly frame_period) ln header; goto Bit ]
    else [ send ln header; goto Bit ]
  in
  machine First (function
    | First -> setup @ [ (if anchored then send ~mark:fs ln header else send ln header); goto Bit ]
    | Bit ->
        [ send ln [ burst 1; branch (lsb d) [ burst 1 ]; space ];
          u := u +: mux2 (lsb d) (of_int ~width:7 3) (of_int ~width:7 2);
          d := srl d 1;
          n := n +:. 1;
          branch (n ==: nb)
            [ left := left -:. 1; branch (left ==:. 0) [] ~else_:[ goto Next ] ]
            ~else_:[ goto Bit ] ]
    | Next ->
        if anchored then setup @ next_frame
        else
          [ (* dark units up to 75 T: the next header starts 45 ms after this one's *)
            branch (u ==:. 75) (setup @ next_frame) ~else_:[ send ln [ space ]; u := u +:. 1; goto Next ] ])

let prologue = [ left := frames; nb := mux kind [ of_int ~width:5 12; of_int ~width:5 15; of_int ~width:5 20; of_int ~width:5 20 ] ]

(* chip form: NRZ cells *)
let nrz_line = line ~tx:ir_led ~idle:low (Timing.period (cycles cell))
let carrier k = reserved (concat_msb (List.init (per_t * k) (fun _ -> of_int ~width:3 0b100)))
let dark = reserved (zero (3 * per_t))

let%transaction transmit = prologue @ [ frame_steps ~anchored:false ~burst:carrier ~space:dark nrz_line ]
let%process sirc_tx = [ transmit ]

(* direct-ish form: the carrier as a cell coding of one carrier period a bit *)
let carrier_coding = Coding.cells ~n:3 (fun ~bit ~state:_ -> ((if bit then [ true; false; false ] else [ false; false; false ]), 0))
let cells_line = line ~tx:ir_led ~idle:low ~coding:carrier_coding (Timing.period (cycles (3 * cell)))
let burst_c k = reserved (ones (per_t * k))
let dark_c = reserved (zero per_t)


(* ---------------- receiver ---------------- *)

(* The IR receiver module (TSOP-style) demodulates: low while a burst
   lasts. Bursts are measured with ~elapsed: over 1.8 ms a header (4T),
   over 900 us a 1 (2T), else a 0; no burst within 1.5 ms of a burst's end
   ends the frame (a bit's space is 1T = 600 us). *)
let%pin ir_in = input
let%to_host codes = bits 24 ~depth:8 (* kind (0: 12, 1: 15, 2: 20 bits) @ 00 @ code, LSB-aligned *)
let%to_host bad = bits 5 ~depth:4 (* the length of a frame of another length *)
let%var ml = bits 20 and rd = bits 20 and rn = bits 5

let header_min = 108_000 (* 1.8 ms: between 2T and 4T *)
let one_min = 54_000 (* 900 us: between T and 2T *)

type rst = Idle | Space | End

let%transaction receive_codes =
  [ machine Idle (function
      | Idle ->
          [ wait (is ir_in low);
            wait (is ir_in high) ~elapsed:ml;
            branch (ml >:. header_min) [ rd := zero 20; rn := zero 5; goto Space ] ~else_:[ goto Idle ] ]
      | Space ->
          [ wait (is ir_in low) ~timeout:(us 1500) ~else_:[ goto End ];
            wait (is ir_in high) ~elapsed:ml;
            branch (ml >:. header_min)
              [ rd := zero 20; rn := zero 5 ] (* a new header: start again *)
              ~else_:
                [ rd := mux2 (ml >:. one_min) vdd gnd @: rd.:[19, 1]; rn := rn +:. 1 ];
            goto Space ]
      | End ->
          [ branch (rn ==:. 12)
              [ push codes (of_int ~width:4 0 @: zero 8 @: rd.:[19, 8]) ]
              ~else_:
                [ branch (rn ==:. 15)
                    [ push codes (of_int ~width:4 4 @: zero 5 @: rd.:[19, 5]) ]
                    ~else_:[ branch (rn ==:. 20) [ push codes (of_int ~width:4 8 @: rd) ] ~else_:[ push bad rn ] ] ];
            goto Idle ]) ]

let%process sirc_rx = [ receive_codes ]

let%program board = chip [ place sirc_tx [ ir_led => uo 0 ]; place sirc_rx [ ir_in => ui 0 ] ]
(* The cells form is declared only on the neutral target: the barrel
   checker refuses a Coding.cells process as it is declared
   (Proto.Declare.process raises "not on the barrel target yet"), which
   would abort the whole module, the chip form's report included. *)
let board_cells =
  lazy
    (let transmit_c = Declare.transaction "transmit_c" (prologue @ [ frame_steps ~anchored:true ~burst:burst_c ~space:dark_c cells_line ]) in
     let sirc_tx_cells = Declare.process "sirc_tx_cells" [ transmit_c ] in
     Declare.program "board_cells" (chip [ place sirc_tx_cells [ ir_led => uo 0 ]; place sirc_rx [ ir_in => ui 0 ] ]))

let neutral = match !target with Neutral -> true | Barrel _ -> false
let programs = ("board", board) :: (if neutral then [ ("board_cells", Lazy.force board_cells) ] else [])
