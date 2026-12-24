(* KNX TP1 data link layer (KNX System Specification 3/2/2 "Communication
   Medium TP1", and 3/3/2 "Data Link Layer General"), as I remember them.

   Physical (TP1-64/256): 9600 bit/s, 104.17 us a bit. A logical 0 is an
   active pulse: the bus pulled down for 35 us, then an equalisation pulse
   for the rest of the bit. A logical 1 is no pulse. A 0 dominates (wired
   AND), so the bus is CSMA/CA: a transmitter that sends a 1 and reads a 0
   has lost and becomes a receiver. Digital side (a transceiver such as
   FZE1066 / NCN5120 in analog mode): TxD low for 35 us makes the pulse;
   RxD shows the bus low during every active pulse (own ones included).
   Here one open-drain pin is both (the bench's wired-AND net is the bus).

   Character: start (0), 8 data LSB first, even parity, stop (1); 2 bit
   times of idle (fill) between the characters of a frame: 13 bits.

   Standard data frame (octets):
     0 ctrl = 1 0 r 1 p p 0 0    (r: 1 = not repeated; pp priority,
                                   00 system, 10 alarm, 01 high, 11 low)
     1-2 source address, 3-4 destination, 5 = DAF hop(3) length(4),
     6 .. 6+length  TPDU, then the check octet.
   Extended frame: ctrl = 0 0 r 1 p p 0 0, 1 CTRLE = DAF hop(3) eff(4),
     2-3 source, 4-5 destination, 6 length(8), TPDU (length+1), check.
   Check octet: odd parity over each bit position of all octets
   (= NOT xor of the octets).

   Acknowledge: an addressed receiver sends one character 15 bit times
   after the end of the frame: ACK 0xCC, NAK 0x0C, BUSY 0xC0 (wired AND:
   BUSY beats ACK, NAK beats ACK). Bus access: the line idle for 50 bit
   times before a frame (and after a BUSY, 150 bit times). The sender
   repeats a frame not ACKed (no answer, NAK, BUSY) up to 3 times with
   r = 0. Arbitration is resolved within ctrl + source address (source
   addresses are unique); afterwards a difference is a collision/bit
   error.

   GAP (coding): a 0 is a 35 us pulse and a 1 is no pulse: return-to-zero.
   Timing.pulses needs both symbols to start with the same level, so it
   cannot express "0 = (low, 35 us)(released, 69 us), 1 = (released,
   104 us)"; and a period line is NRZ (a 0 would hold the bus low for the
   whole bit). Workaround: a period line of 3 cells a bit (2083 cycles,
   34.7 us; the bit 6249 cycles, 0.016 % fast), each bit sent as the cells
   (b, 1, 1), expanded in software through a 16-entry nibble table. The
   reader is a plain NRZ chars line sampling 17 us into each bit (inside
   the pulse), which is exact KNX reception. *)
open Protodsl.Proto

let%pin bus = open_drain

(* ---------------- Lines ---------------- *)

let cell = cycles 2083
let cell_line = line ~tx:bus ~rx:bus ~bit_order:Lsb_first (Timing.period cell)
let bit_cycles = 6250
let char_line = line ~rx:bus ~bit_order:Lsb_first (Timing.period ~sample:(cycles 1040) (cycles bit_cycles))
let bits_t n = n * bit_cycles

(* A byte as the 39 cells of a character with its 2 fill bits, wire
   (LSB) first: start (0,1,1), d0..d7, parity, stop, fill, fill. *)
let spread n = List.fold_left (fun acc k -> acc lor ((((n lsr k) land 1) lor 0b110) lsl (3 * k))) 0 [ 0; 1; 2; 3 ]
let table = List.init 16 (fun n -> of_int ~width:12 (spread n))
let parity8 b = reduce ~f:( ^: ) (bits_lsb b)
let cells_of b = concat_msb [ ones 9; vdd; vdd; parity8 b; mux b.:[7, 4] table; mux b.:[3, 0] table; of_int ~width:3 0b110 ]
let decode c = concat_msb (List.map (fun k -> select c (3 * k) (3 * k)) [ 8; 7; 6; 5; 4; 3; 2; 1 ])

(* ---------------- Device ---------------- *)

let%param my_ia = bits 16 (* individual address *)
let%param group0 = bits 16 and group1 = bits 16 and group2 = bits 16 and group3 = bits 16
let%param all_groups = bits 1 (* a router / monitor: ACK every group frame *)
let%param busy = bits 1 (* answer BUSY instead of ACK (the host is full) *)

(* octets 0..21 of a standard frame (octet 0 low), and their count (no check octet) *)
let%from_host tx_msg = bits 181
let%to_host tx_status = bits 2 (* per frame sent: 0 ACK, 1 NAK x4, 2 BUSY x4, 3 no ACK x4 / bit error *)
let%to_host rx_bytes = bits 8 ~depth:64 (* every octet of every frame on the bus *)
let%to_host rx_status = bits 4 (* per frame: for us, parity bad, check bad, broken *)

let%var msg = bits 176 and len = bits 5 and left = bits 5 and k = bits 5
let%var byte = bits 8 and cells = bits 39 and xr = bits 8 and pok = bits 1 and won = bits 1
let%var pending = bits 1 and tries = bits 3 and free_len = bits 20 and last = bits 2
let%var sent3 = bits 24 and replay = bits 1 and rp = bits 5 and lostb = bits 8
let%var n = bits 9 and total = bits 9 and ext = bits 1 and daf = bits 1 and dst = bits 16
let%var bad_par = bits 1 and rxing = bits 1 and ack_wait = bits 1 and for_us = bits 1 and repeated = bits 1

let bus_free = stable (is bus high) ~for_:(cycles_of free_len)
let rx_gap = stable (rxing &: is bus high) ~for_:(cycles (bits_t 4))
(* The ACK starts 15 bit times after the frame (13 after our send, which
   includes the 2 fill bits) and takes 11: give up 28 bits after the send.
   GAP: the window on the ACK's start bit (15 bits, with tolerance) cannot
   be checked without cutting off the character in progress; only this
   bound on its end is. *)
let ack_late = stable ack_wait ~for_:(cycles (bits_t 28))

type state =
  | Listen | Rx_char | Got | Rx_end | Replay
  | Tx | Rewind | Tx_start | Tx_char | Tx_check | Lost | Ack | Ack_rx | Retry | Broken | Bit_error | No_ack

let byte_ = of_int ~width:8
let rotate = seq [ lostb := msg.:[7, 0]; msg := lostb @: msg.:[175, 8] ]

(* the ACK/NAK/BUSY character, sent 15 bit times after the frame's stop bit:
   the receive ends at its read (1040 into it), the stop bit ends 5210 later *)
let send_ack b = seq [ byte := b; cells := cells_of byte; hold (cycles (5210 + bits_t 15)); send cell_line [ field cells ] ]

let%transaction device =
  [ free_len := of_int ~width:20 (bits_t 50);
    pending := gnd;
    machine Listen
      ~on:[ ((has_data tx_msg |: pending) &: bus_free &: ~:rxing, Tx); (rx_gap, Broken); (ack_late, No_ack) ]
      (function
      (* ---------------- receiving ---------------- *)
      | Listen ->
          [ rxing := gnd; ack_wait := gnd; replay := gnd;
            n := zero 9; total := ones 9; xr := zero 8; bad_par := gnd; ext := gnd; daf := gnd;
            goto Rx_char ]
      | Rx_char ->
          [ receive char_line [ chars ~parity:`Even ~stop:1 ~ok:pok [ field byte ] ];
            rxing := vdd (* restarts rx_gap *);
            goto Got ]
      | Got ->
          [ branch (~:pok) [ bad_par := vdd ];
            xr := xr ^: byte;
            push rx_bytes byte;
            branch (n ==:. 0) [ ext := ~:(msb byte) ];
            branch (ext &: (n ==:. 1)) [ daf := msb byte ];
            branch (~:ext &: (n ==:. 3)) [ dst := byte @: zero 8 ];
            branch (~:ext &: (n ==:. 4)) [ dst := dst.:[15, 8] @: byte ];
            branch (~:ext &: (n ==:. 5)) [ daf := msb byte; total := zero 5 @: (byte.:[3, 0] +:. 8) ];
            branch (ext &: (n ==:. 4)) [ dst := byte @: zero 8 ];
            branch (ext &: (n ==:. 5)) [ dst := dst.:[15, 8] @: byte ];
            branch (ext &: (n ==:. 6)) [ total := (gnd @: byte) +:. 9 ];
            n := n +:. 1;
            branch (n ==: total) [ goto Rx_end ];
            branch replay [ goto Replay ];
            goto Rx_char ]
      | Rx_end ->
          [ rxing := gnd;
            for_us :=
              mux2 daf
                ((dst ==:. 0) |: all_groups |: (dst ==: group0) |: (dst ==: group1) |: (dst ==: group2) |: (dst ==: group3))
                (dst ==: my_ia);
            push rx_status (concat_msb [ for_us; bad_par; xr <>:. 0xFF; gnd ]);
            branch (~:for_us) [ goto Listen ];
            branch (bad_par |: (xr <>:. 0xFF)) [ send_ack (byte_ 0x0C); goto Listen ];
            branch busy [ send_ack (byte_ 0xC0); goto Listen ];
            send_ack (byte_ 0xCC);
            goto Listen ]
      | Broken -> [ rxing := gnd; push rx_status (of_int ~width:4 1); goto Listen ]
      (* ---------------- sending ---------------- *)
      | Tx ->
          [ hold (cycles 12) (* the frame buffer: a take counts in the cycle before a run after a cut-off *);
            branch (~:pending) [ pop tx_msg ~into:(len @: msg); pending := vdd; tries := zero 3; k := of_int ~width:5 22; repeated := gnd ];
            free_len := of_int ~width:20 (bits_t 50);
            left := len;
            goto Rewind ]
      (* msg turns by an octet a character sent: back to octet 0 *)
      | Rewind -> [ branch (k ==:. 22) [ goto Tx_start ]; rotate; k := k +:. 1; hold (cycles 1); goto Rewind ]
      | Tx_start ->
          [ branch repeated [ msg := msg.:[175, 8] @: msg.:[7, 6] @: gnd @: msg.:[4, 0] ] (* a repetition: r = 0 *);
            sent3 := msg.:[23, 0];
            k := zero 5;
            xr := zero 8;
            goto Tx_char ]
      | Tx_char ->
          [ byte := msg.:[7, 0];
            cells := cells_of byte;
            (* arbitration in ctrl and the source address *)
            branch (k <:. 3) [ send cell_line [ arbitration ~won [ field cells ] ]; branch (~:won) [ goto Lost ] ]
              ~else_:[ send cell_line [ monitored ~else_:[ goto Bit_error ] [ field cells ] ] ];
            rotate (* k counts the turns *);
            xr := xr ^: byte;
            k := k +:. 1;
            left := left -:. 1;
            branch (left ==:. 0) [ goto Tx_check ];
            goto Tx_char ]
      | Tx_check ->
          [ byte := ~:xr;
            cells := cells_of byte;
            send cell_line [ monitored ~else_:[ goto Bit_error ] [ field cells ] ];
            ack_wait := vdd (* restarts ack_late *);
            goto Ack ]
      | Ack ->
          [ receive char_line [ chars ~parity:`Even ~stop:1 ~ok:pok [ field byte ] ];
            ack_wait := gnd;
            branch (pok &: (byte ==:. 0xCC)) [ push tx_status (of_int ~width:2 0); pending := gnd; goto Listen ];
            branch (pok &: (byte ==:. 0xC0)) [ last := of_int ~width:2 2; free_len := of_int ~width:20 (bits_t 150); goto Retry ];
            branch (pok &: (byte ==:. 0x0C)) [ last := of_int ~width:2 1; goto Retry ];
            last := of_int ~width:2 3;
            goto Retry ]
      | No_ack -> [ ack_wait := gnd; last := of_int ~width:2 3; goto Retry ]
      | Bit_error -> [ last := of_int ~width:2 3; goto Retry ]
      | Retry ->
          [ tries := tries +:. 1;
            branch (tries ==:. 4) [ push tx_status last; pending := gnd; goto Listen ];
            repeated := vdd;
            goto Listen ]
      (* lost arbitration in octet k: the winner's octets 0..k-1 are ours *)
      | Lost ->
          [ lostb := decode cells;
            pok := select cells 27 27 ==: parity8 (decode cells);
            rp := k;
            rxing := vdd;
            n := zero 9; total := ones 9; xr := zero 8; bad_par := gnd; ext := gnd; daf := gnd;
            replay := vdd;
            goto Replay ]
      | Replay ->
          [ branch (n.:[4, 0] ==: rp) [ byte := lostb; replay := gnd ]
              ~else_:[ pok := vdd; byte := sent3.:[7, 0]; sent3 := zero 8 @: sent3.:[23, 8] ];
            hold (cycles 1) (* a machine loop must take time *);
            goto Got ]) ]

let%process knx_device = [ device ]

(* two devices on one bus *)
let%program knx_board = chip ~engines:Chip.[ times 2 full ] [ place knx_device [ bus => uio 0 ]; place knx_device [ bus => uio 1 ] ]

let programs = [ ("knx", knx_board) ]
