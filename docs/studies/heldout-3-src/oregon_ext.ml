(* lang-ext variant of oregon.ml (Oregon Scientific v2.1; see there for the
   protocol and its sources).

   lang-ext constructs:
   - [Coding.cells ~n:4]: a data bit b is the Manchester pair (~b, b), i.e.
     the four half-bit cells [b; ~b; ~b; b] (IEEE: x = (not x, x)); the
     items, the hunt and the sum see data bits. Removes the hand doubling.
   - [sum_acc ~width:8 ~word:4] + [feed] + [checksum]: the nibble sum,
     sent and checked as an 8-bit field LSB first (low nibble first).
     Removes the software sum.
   - the frame is [stream]s of 4-bit words: no per-nibble code.
   Cost: a cells reader samples each cell's middle on a fixed grid from the
   receive's start (no resync, unlike [Manchester]), so the sender's clock
   must be within ~0.1 % over a message (half a cell over ~100 data bits);
   see the bench. *)
open Protodsl.Proto

let cell = 29_296 (* half a Manchester bit: 1/2048 s, in 16-cycle ticks (oregon.ml) *)
let oregon_coding = Coding.cells ~n:4 (fun ~bit ~state:_ -> ([ bit; not bit; not bit; bit ], 0))

(* ---------------- Transmitter ---------------- *)

let%pin rf_out = output
let%param tx_len = bits 5 (* nibbles after the sync, checksum excluded *)
let%from_host tx_nibs = bits 4
let%acc tx_sum = sum_acc ~width:8 ~word:4 ()

let rf = line ~tx:rf_out ~idle:low ~bit_order:Lsb_first ~coding:oregon_coding (Timing.period (cycles (4 * cell)))

let%transaction send_msg =
  [ reset tx_sum;
    send rf
      [ reserved (of_int ~width:16 0xFFFF) (* preamble: 16 data 1s *);
        reserved (of_int ~width:4 0xA) (* sync *);
        feed tx_sum [ stream ~words:tx_len tx_nibs ];
        checksum tx_sum ] ]

let%process oregon_tx = [ send_msg ]

(* ---------------- Receiver ---------------- *)

let%pin rf_in = input
let%param rx_len = bits 5 (* nibbles after the sync, checksum included *)
let%to_host rx_nibs = bits 4
let%to_host rx_status = bits 2 (* 1 ok, 2 bad checksum *)
let%var dn = bits 5 and sum_ok = bits 1
let%acc rx_sum = sum_acc ~width:8 ~word:4 ()

let rf_rx = line ~rx:rf_in ~bit_order:Lsb_first ~coding:oregon_coding (Timing.period (cycles (4 * cell)))

(* the last 8 data bits before the message: preamble 1 1 1 1, sync 0 1 0 1 *)
let hunt = of_int ~width:8 0xAF

let%transaction receive_msg =
  [ reset rx_sum;
    dn := rx_len -:. 2;
    (* the first rise (carrier on) starts a data 1: the grid starts there
       (as the run after the wait ends: a few cycles of a 29297-cycle cell) *)
    wait (rises rf_in);
    receive ~hunt rf_rx [ feed rx_sum [ stream ~words:dn rx_nibs ]; checksum ~ok:sum_ok rx_sum ];
    branch sum_ok [ push rx_status (of_int ~width:2 1) ] ~else_:[ push rx_status (of_int ~width:2 2) ] ]

let%process oregon_rx = [ receive_msg ]

let%program oregon_board = chip [ place oregon_tx [ rf_out => uo 0 ]; place oregon_rx [ rf_in => ui 0 ] ]
let programs = [ ("oregon_board", oregon_board) ]
