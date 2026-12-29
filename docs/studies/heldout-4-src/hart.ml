(* HART FSK modem (Bell 202 tones) on digital pins: transmitter, period
   demodulator and character receiver.

   Spec: HCF_SPEC-54 (HART FSK Physical Layer Specification) and
   HCF_SPEC-81 (Data Link Layer). SPEC CAVEAT: written from memory, the
   documents not at hand:
   - bit rate 1200 bit/s +-1 % (SPEC-54 "signaling");
   - logic 1 (mark) 1200 Hz +-1 %, logic 0 (space) 2200 Hz +-1 %, the
     carrier phase-continuous across bit changes (SPEC-54, the FSK
     signal; Bell 202 tones);
   - a character: a start bit (0), 8 data bits LSB first, odd parity, a
     stop bit (1): 11 bits (SPEC-81 "character");
   - a message starts with a preamble of 5 to 20 0xFF characters
     (SPEC-81), then delimiter, address, command, byte count, data,
     check byte: the host pushes those bytes; the chip adds the preamble.
   On digital pins: the transmitter drives the carrier as a square wave
   (the analog filter and the 4-20 mA coupling are outside), the receiver
   reads a comparator's square wave (zero crossings).

   Feature probed: phase-continuous 1200/2200 Hz square-wave FSK
   generation; period-based demodulation; 1200 baud 8O1 framing.

   Phase-continuous FSK as a cell coding. The bit is 66 cells (so both
   tones' crossings fall on cell edges): over a bit the 1200 Hz carrier
   makes 2 half periods (33 cells each), the 2200 Hz one 3 2/3 (18 cells
   each). The phase at a bit edge is then a multiple of a third of a half
   period: the coding's state is (phase third 0..2, level), 6 states. A
   cell is 757 cycles, a bit 49 962 (1200.96 baud, 1200.96 / 2201.8 Hz:
   +0.08 %, inside +-1 %); 50 000 / 66 is not whole.
   - board_cells: Coding.cells ~n:66 ~states:6 (the direct form; [chars]
     is not for a Coding.cells line, so start, odd parity (a 1-bit crc)
     and stop are items). Interpreter only: no barrel lowering of cells.
   - board (chip form): an NRZ period line of 757 cycles, each HART bit a
     66-bit field chosen from the 12 (bit, state) patterns by a mux, the
     state kept in a var (the same table, built in OCaml). *)
open Protodsl.Proto

let cell = 757
let ncell = 66
let bit_tx = cell * ncell (* 49 962 *)
let bit_rx = 50_000 (* 1200 baud: the receiver's UART at the standard rate *)

(* the phase walk: a half period is 198 units; a cell adds 6 (1200 Hz) or
   11 (2200 Hz). State = third * 2 + level. *)
let wave ~bit ~state =
  let rec go c ph lv acc =
    if c = ncell then (List.rev acc, ((ph / 66) * 2) + if lv then 1 else 0)
    else
      let ph = ph + if bit then 6 else 11 in
      if ph >= 198 then go (c + 1) (ph - 198) (not lv) (lv :: acc) else go (c + 1) ph lv (lv :: acc)
  in
  go 0 (66 * (state / 2)) (state land 1 = 1) []

(* ---------------- transmitter ---------------- *)

let%pin fsk_out = output
let%from_host tx_bytes = bits 8 ~depth:32
let%param n_bytes = bits 6 (* message bytes (after the preamble) *)
let%param preamble = bits 5 (* 0xFF characters first: 5 to 20 *)
let%var tb = bits 8 and k = bits 6 and pre = bits 5

type tst = Pre | Data

let message char_send =
  [ pre := preamble;
    k := zero 6;
    machine Pre (function
      | Pre ->
          [ tb := of_int ~width:8 0xFF;
            pre := pre -:. 1;
            seq (char_send ());
            branch (pre ==:. 0) [ goto Data ] ~else_:[ goto Pre ] ]
      | Data ->
          [ branch (k ==: n_bytes) []
              ~else_:[ pop tx_bytes ~into:tb; k := k +:. 1; seq (char_send ()); goto Data ] ]) ]

(* direct form: the cell coding *)
let fsk_coding = Coding.cells ~n:ncell ~states:6 (fun ~bit ~state -> wave ~bit ~state)
let cells_line = line ~tx:fsk_out ~idle:low ~bit_order:Lsb_first ~coding:fsk_coding (Timing.period (cycles bit_tx))
let char_c () = [ send cells_line [ reserved gnd; crc ~width:1 ~poly:1 ~xor_out:1 [ field tb ]; reserved vdd ] ]


(* chip form: 66 NRZ cells a bit, MSB (the first cell) first *)
let nrz_line = line ~tx:fsk_out ~idle:low (Timing.period (cycles cell))
let%var st = bits 3 and sh = bits 11 and nb = bits 4 and wv = bits 66

let pattern ~bit ~state =
  let cells, _ = wave ~bit ~state in
  List.fold_left (fun a c -> (a lsl 1) lor if c then 1 else 0) 0 (List.filteri (fun i _ -> i < 62) cells),
  List.fold_left (fun a c -> (a lsl 1) lor if c then 1 else 0) 0 (List.filteri (fun i _ -> i >= 62) cells)

let const66 ~bit ~state =
  let hi, lo = pattern ~bit ~state in
  of_int ~width:62 hi @: of_int ~width:4 lo

(* selector: bit @ state (states 6, 7 unused) *)
let wave_mux sel = mux sel (List.init 16 (fun i -> let bit = i >= 8 and state = i land 7 in const66 ~bit ~state:(if state > 5 then 0 else state)))
let next_mux sel = mux sel (List.init 16 (fun i -> let bit = i >= 8 and state = i land 7 in of_int ~width:3 (snd (wave ~bit ~state:(if state > 5 then 0 else state)))))

type bst = B

let char_nrz () =
  [ (* start, data LSB first, odd parity, stop: LSB of sh first *)
    sh := vdd @: ~:(reduce ~f:( ^: ) (bits_lsb tb)) @: tb @: gnd;
    nb := zero 4;
    machine B (fun B ->
      [ wv := wave_mux (lsb sh @: st);
        st := next_mux (lsb sh @: st);
        send nrz_line [ field wv ];
        sh := srl sh 1;
        nb := nb +:. 1;
        branch (nb ==:. 11) [] ~else_:[ goto B ] ]) ]

let%transaction send_message = [ st := zero 3 ] @ message char_nrz
let%process hart_tx = [ send_message ]

(* ---------------- receiver ---------------- *)

(* Period demodulator: each zero crossing ends a half period. A half
   period that ends within 19 318 cycles (between 2200 Hz's 13 636 and
   1200 Hz's 25 000) is a space (0); one that has lasted 19 318 cycles is a
   mark (1), decided then (not at its end, which would make a mark late by
   up to a whole 1200 Hz half period: at -1 % the receiver then read a
   bit 7 as 0). No carrier (no crossing) stays a mark. The decided level
   goes out on a pin, which the character receiver reads (two engines on
   one uio pin). *)
let%pin fsk_in = min_gap (us 100) input
let%pin demod_out = output
let threshold = 19_318
let crossing = rises fsk_in |: falls fsk_in

type dst = Half | Long

let%transaction demodulate =
  [ machine Half (function
      | Half -> [ wait crossing ~timeout:(cycles threshold) ~else_:[ drive demod_out high; goto Long ]; drive demod_out low; goto Half ]
      | Long -> [ wait crossing; goto Half ]) ]

let%process hart_demod = [ demodulate ]

let%pin demod_in = input
let uart = line ~rx:demod_in ~bit_order:Lsb_first (Timing.period (cycles bit_rx))
let%to_host rx_bytes = bits 9 ~depth:32 (* parity/stop ok @ byte *)
let%var rb = bits 8 and pok = bits 1

let%transaction receive_bytes = [ forever [ receive uart [ chars ~parity:`Odd ~ok:pok ~stop:1 [ field rb ] ]; push rx_bytes (pok @: rb) ] ]
let%process hart_rx = [ receive_bytes ]

let%program board =
  chip [ place hart_tx [ fsk_out => uo 0 ]; place hart_demod [ fsk_in => ui 0; demod_out => uio 0 ]; place hart_rx [ demod_in => uio 0 ] ]

(* The cells form is declared only on the neutral target: the barrel
   checker refuses a Coding.cells process as it is declared
   (Proto.Declare.process raises "not on the barrel target yet"), which
   would abort the whole module, the chip form's report included. *)
let board_cells =
  lazy
    (let send_message_c = Declare.transaction "send_message_c" (message char_c) in
     let hart_tx_cells = Declare.process "hart_tx_cells" [ send_message_c ] in
     Declare.program "board_cells"
       (chip [ place hart_tx_cells [ fsk_out => uo 0 ]; place hart_demod [ fsk_in => ui 0; demod_out => uio 0 ]; place hart_rx [ demod_in => uio 0 ] ]))

let neutral = match !target with Neutral -> true | Barrel _ -> false
let programs = ("board", board) :: (if neutral then [ ("board_cells", Lazy.force board_cells) ] else [])
