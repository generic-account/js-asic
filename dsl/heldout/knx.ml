(* KNX TP1 data link layer (KNX System Specification 3/2/2 "Communication
   Medium TP1", and 3/3/2 "Data Link Layer General"), as I remember them;
   rewritten with the language extensions (docs/studies/lang-ext.md; v1:
   docs/studies/heldout-2-src/knx.ml).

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
   (= NOT xor of the octets: a [sum_acc ~op:`Xor ~init:0xFF]).

   Acknowledge: an addressed receiver sends one character 15 bit times
   after the end of the frame (a [send ~from ~at]): ACK 0xCC, NAK 0x0C,
   BUSY 0xC0 (wired AND: BUSY beats ACK, NAK beats ACK); the sender takes
   it in a window ([receive ~at]). Bus access: the line idle for 50 bit
   times before a frame (and after a BUSY, 150 bit times). The sender
   repeats a frame not ACKed (no answer, NAK, BUSY) up to 3 times with
   r = 0. Arbitration is resolved within ctrl + source address (source
   addresses are unique); afterwards a difference is a collision/bit
   error.

   The RZ bit is [Coding.cells ~n:3]: a 0 is the cells low, high, high
   (34.7 us of pulse: the bit is 6249 cycles, a multiple of 3, 0.016 %
   fast), a 1 all high; [chars] frames the octets over the coding, and a
   reader decodes the cells (a pattern in neither entry, e.g. a 0 held
   for the whole bit, is a code violation). The frame to send stays in
   the host FIFO until it is done ([peek ~at] per octet, a [loop] of
   [pop]s at the end), so a repetition reads it again. Group addresses
   are a host array searched with a [loop]. *)
open Protodsl.Proto

let%pin bus = open_drain

(* ---------------- Lines ---------------- *)

let bit = 6250
let bits_t n = cycles (n * bit)
let rz = Coding.cells ~n:3 (fun ~bit ~state:_ -> ([ bit; true; true ], 0))
let tx_line = line ~tx:bus ~rx:bus ~bit_order:Lsb_first ~coding:rz (Timing.period (cycles 6249))
(* The reader: a plain NRZ line sampled 17 us into each bit (inside the
   pulse), which is exact KNX reception, with [chars] (start bit resync).
   GAP (G-ONEDGE-CELLS): a [receive ~on_edge] on the Coding.cells line
   (Proto accepts it) does not wait for the edge in Interp (only the NRZ
   period bit does, interp.ml's edge_start), so a cells reader of
   characters started by the other side has no start-bit sync. *)
let rx_line = line ~rx:bus ~bit_order:Lsb_first (Timing.period ~sample:(cycles 1040) (cycles bit))

(* A character sent, by hand: [chars] is not for a Coding.cells line ("its
   start bit is a fall"; GAP G-CHARS-CELLS): start, the octet, its even
   parity, stop and the 2 fill bits (13 bits). The parity is software (a 1-bit [crc] around the octet is a
   region more: the process then has 11 item contexts, past every engine
   class's 8, which the interpreter's benches check). *)
let parity8 b = reduce ~f:( ^: ) (bits_lsb b)
let tx_char par octet = [ reserved gnd ] @ octet @ [ field par; reserved (ones 3) ]

(* ---------------- Device ---------------- *)

let%param my_ia = bits 16 (* individual address *)
let%table groups = array ~host:true ~len:16 (bits 16) (* group addresses (the host's table) *)
let%param n_groups = bits 5 (* how many of them *)
let%param all_groups = bits 1 (* a router / monitor: ACK every group frame *)
let%param busy = bits 1 (* answer BUSY instead of ACK (the host is full) *)

(* a frame to send: its octet count (no check octet), then the octets *)
let%from_host tx_len = bits 6
let%from_host tx_oct = bits 8 ~depth:64
let%to_host tx_status = bits 2 (* per frame sent: 0 ACK, 1 NAK x4, 2 BUSY x4, 3 no ACK x4 / bit error *)
let%to_host rx_bytes = bits 8 ~depth:64 (* every octet of every frame on the bus *)
let%to_host rx_status = bits 4 (* per frame: for us, parity bad, check bad, broken *)
let%acc xr = sum_acc ~width:8 ~op:`Xor ~init:0xFF () (* NOT xor: the check octet; 0 after it if good *)
let%anchor rm = anchor (* the start bit of the last octet on the bus *)
let%anchor tm = anchor (* the start bit of our check octet *)

let%var len = bits 6 and k = bits 6 and j = bits 6 and rp = bits 6 and gi = bits 5
let%var byte = bits 8 and rpar = bits 1 and lostb = bits 8 and pok = bits 1 and won = bits 1
let%var pending = bits 1 and tries = bits 3 and free_len = bits 20 and last = bits 2
let%var replay = bits 1 and hit = bits 1 and lost_ok = bits 1 and cur = bits 8 and cur_ok = bits 1
let%var n = bits 9 and total = bits 9 and ext = bits 1 and daf = bits 1 and dst = bits 16
let%var bad_par = bits 1 and rxing = bits 1 and for_us = bits 1 and repeated = bits 1

let bus_free = stable (is bus high) ~for_:(cycles_of free_len)

(* the next octet of a frame: its start bit within 15 bits of the last one's
   (13 bits a character, 2 to spare) *)
let next_octet = window (cycles 0) (bits_t 15)

(* the ACK: 15 bit times after the frame's last stop bit (11 bits after the
   check octet's start bit); the sender takes it within 2 bits either way *)
let ack_at = exactly (bits_t 26)
let ack_window = window (bits_t 24) (bits_t 28)

(* GAP (G-AT-CONT, as MDB): a receive right after another on its line
   continues its grid and may not have ~at; a 1-cycle hold makes the next
   one fresh. *)
let fresh = hold (cycles 1)

(* an octet on the bus (in [byte]; [ok]: its parity): to the host, and the
   header's fields *)
let octet ok =
  [ branch (~:ok) [ bad_par := vdd ];
    push rx_bytes byte;
    branch (n ==:. 0) [ ext := ~:(msb byte) ];
    branch (ext &: (n ==:. 1)) [ daf := msb byte ];
    branch (~:ext &: (n ==:. 3)) [ dst := byte @: zero 8 ];
    branch (~:ext &: (n ==:. 4)) [ dst := dst.:[15, 8] @: byte ];
    branch (~:ext &: (n ==:. 5)) [ daf := msb byte; total := zero 5 @: (byte.:[3, 0] +:. 8) ];
    branch (ext &: (n ==:. 4)) [ dst := byte @: zero 8 ];
    branch (ext &: (n ==:. 5)) [ dst := dst.:[15, 8] @: byte ];
    branch (ext &: (n ==:. 6)) [ total := (gnd @: byte) +:. 9 ];
    n := n +:. 1 ]

type state =
  | Listen | Rx_first | Rx_char | Got | Rx_end
  | Tx | Tx_char | Tx_check | Lost | Ack | Retry | Broken | Bit_error | Done_frame

let byte_ = of_int ~width:8
let send_ack b = send ~from:rm ~at:ack_at tx_line (tx_char (parity8 (byte_ b)) [ reserved (byte_ b) ])
let rx_octet = [ chars ~parity:`Even ~stop:1 ~ok:pok [ feed xr [ field byte ] ] ]

(* a repetition: r = 0 in ctrl *)
let ctrl_of b = mux2 repeated (b &: byte_ 0xDF) b

let%transaction device =
  [ free_len := of_int ~width:20 (50 * bit);
    pending := gnd;
    machine Listen ~on:[ ((has_data tx_len |: pending) &: bus_free &: ~:rxing, Tx) ] (function
      (* ---------------- receiving ---------------- *)
      | Listen ->
          [ rxing := gnd; replay := gnd;
            n := zero 9; total := ones 9; bad_par := gnd; ext := gnd; daf := gnd;
            reset xr;
            goto Rx_first ]
      | Rx_first -> [ fresh; receive ~mark:rm rx_line rx_octet; rxing := vdd; goto Got ]
      | Rx_char -> [ fresh; receive ~from:rm ~mark:rm ~at:next_octet ~else_:[ goto Broken ] rx_line rx_octet; goto Got ]
      | Got ->
          [ branch replay
              [ (* lost in octet rp: the octets before it were ours (from the
                   FIFO), then the one read; parsed now, in the 2.5 bits
                   before the next start bit, not between the lost octet
                   and this one (half a bit; a jittered run misses it) *)
                cur := byte;
                cur_ok := pok;
                loop ~index:j rp ([ peek ~at:j tx_oct ~into:byte; branch (j ==:. 0) [ byte := ctrl_of byte ] ] @ octet vdd);
                byte := lostb;
                seq (octet lost_ok);
                byte := cur;
                pok := cur_ok;
                replay := gnd ];
            seq (octet pok);
            branch (n ==: total) [ goto Rx_end ];
            goto Rx_char ]
      | Rx_end ->
          [ rxing := gnd;
            hit := (dst ==:. 0) |: all_groups;
            loop ~index:gi n_groups [ branch (groups.%(gi) ==: dst) [ hit := vdd ] ];
            for_us := mux2 daf hit (dst ==: my_ia);
            push rx_status (concat_msb [ for_us; bad_par; value xr <>:. 0; gnd ]);
            branch (~:for_us) [ goto Listen ];
            branch (bad_par |: (value xr <>:. 0)) [ send_ack 0x0C; goto Listen ];
            branch busy [ send_ack 0xC0; goto Listen ];
            send_ack 0xCC;
            goto Listen ]
      | Broken -> [ rxing := gnd; push rx_status (of_int ~width:4 1); goto Listen ]
      (* ---------------- sending ---------------- *)
      | Tx ->
          [ hold (cycles 12) (* the frame's FIFOs: a take counts in the cycle before a run after a cut-off *);
            branch (~:pending) [ pop tx_len ~into:len; pending := vdd; tries := zero 3; repeated := gnd ];
            free_len := of_int ~width:20 (50 * bit);
            k := zero 6;
            reset xr;
            goto Tx_char ]
      | Tx_char ->
          [ peek ~at:k tx_oct ~into:byte;
            branch (k ==:. 0) [ byte := ctrl_of byte ];
            rpar := parity8 byte (* read back into it after a loss *);
            (* arbitration in ctrl and the source address *)
            branch (k <:. 3)
              [ send ~mark:rm tx_line [ arbitration ~won (tx_char rpar [ feed xr [ field byte ] ]) ]; branch (~:won) [ goto Lost ] ]
              ~else_:[ send tx_line [ monitored ~else_:[ goto Bit_error ] (tx_char rpar [ feed xr [ field byte ] ]) ] ];
            k := k +:. 1;
            branch (k ==: len) [ goto Tx_check ];
            goto Tx_char ]
      | Tx_check ->
          [ rpar := parity8 (value xr);
            send ~mark:tm tx_line [ monitored ~else_:[ goto Bit_error ] (tx_char rpar [ checksum xr ]) ];
            goto Ack ]
      | Ack ->
          [ receive ~from:tm ~at:ack_window ~else_:[ last := of_int ~width:2 3; goto Retry ] rx_line
              [ chars ~parity:`Even ~stop:1 ~ok:pok [ field byte ] ];
            branch (pok &: (byte ==:. 0xCC)) [ push tx_status (of_int ~width:2 0); goto Done_frame ];
            branch (pok &: (byte ==:. 0xC0)) [ last := of_int ~width:2 2; free_len := of_int ~width:20 (150 * bit); goto Retry ];
            branch (pok &: (byte ==:. 0x0C)) [ last := of_int ~width:2 1; goto Retry ];
            last := of_int ~width:2 3;
            goto Retry ]
      | Bit_error -> [ last := of_int ~width:2 3; goto Retry ]
      | Retry ->
          [ tries := tries +:. 1;
            branch (tries ==:. 4) [ push tx_status last; goto Done_frame ];
            repeated := vdd;
            goto Listen ]
      | Done_frame (* the frame leaves the FIFO *) -> [ loop len [ pop tx_oct ~into:byte ]; pending := gnd; goto Listen ]
      (* lost arbitration in octet k: the winner's octets 0..k-1 are ours,
         and xr has every octet so far (fed as sent, then as read) *)
      | Lost ->
          [ lostb := byte;
            lost_ok := rpar ==: parity8 byte;
            rp := k;
            rxing := vdd;
            n := zero 9; total := ones 9; bad_par := gnd; ext := gnd; daf := gnd;
            replay := vdd;
            goto Rx_char ]) ]

let%process knx_device = [ device ]
