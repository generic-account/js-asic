(* LocoNet node (Digitrax "LocoNet Personal Use Edition 1.0", 1997/1999).

   SPEC CAVEAT: the PE 1.0 document was not at hand; every value below is
   written from memory of it and marked [PE 1.0 (mem)].

   - Line [PE 1.0 (mem), "LocoNet physical layer"]: one open-collector
     wire, mark (1) = released/high, space (0) = pulled low; 16.66 kbaud,
     60 us a bit = 3600 cycles at 60 MHz, exactly. Characters: a 0 start
     bit, 8 data bits LSB first, a 1 stop bit (10 bit times).
   - Access [PE 1.0 (mem), "LocoNet Access: CSMA/CD"]: a node may start a
     message only after the line has been mark (idle) for the CARRIER
     DETECT backoff of 20 bit times (1.2 ms) plus its MASTER/PRIORITY
     delay (2..20 bit times for ordinary nodes, 0 for the master); any
     space bit restarts the count. The host writes the total, in cycles,
     into [backoff] (the bench: 20 + 6 bit times).
   - Collision detection [PE 1.0 (mem)]: the transmitter reads back every
     bit it drives at about the middle of the bit; a difference is a
     collision: it stops, drives a BREAK of 15 bit times of space (at
     least), releases the line and backs off as above before retrying.
     A receiver sees the BREAK as a framing error (a stop bit of 0) and
     drops the partial message.
   - Messages [PE 1.0 (mem), "Message format"]: an opcode byte (bit 7 = 1),
     data bytes (bit 7 = 0), a check byte. Opcode bits 6..5 give the
     length, check byte included: 00: 2 bytes, 01: 4, 10: 6, 11: the
     second byte is the count (all bytes, opcode and check included).
   - Checksum [PE 1.0 (mem)]: the check byte is the 1's complement of the
     XOR of all the other bytes (the XOR of a whole message is 0xFF).

   A node is two processes on the one wire (an open-drain pin they share):
   [loconet_rx] receives every message (its own too, as a LocoNet node's
   UART does), [loconet_tx] waits for the host's message, then for the
   backoff, and sends with the echo compare. The XOR checksum is a
   [sum_acc ~op:`Xor] with [~init:0xFF] (its value is the 1's
   complement). The echo compare is [monitored] around the characters
   (start and stop bits are read back too).

   Direct forms not taken (see results_loconet.md): one process with a
   [machine ~on:[ ((has_data tx_q |: pend) &: stable (is lnet high)
   ~for_:bk, Tx) ]] (the compiler takes a channel term only as a |: term);
   a receive per byte with the length worked out between (the barrel
   needs the next receive's first item before the last read of the one
   before), so the whole message is one frame and the count byte's
   [cnt - 3] data bytes are read as up to 7 streams of 2^k words. *)
open Protodsl.Proto

let bit = 3600 (* 16.66 kbaud: 60 us [PE 1.0 (mem)] *)
let break_bits = 15 (* BREAK after a collision [PE 1.0 (mem)] *)

let%pin lnet = open_drain
let ln = line ~tx:lnet ~rx:lnet ~bit_order:Lsb_first (Timing.period (cycles bit))

(* ---------------- receiver ---------------- *)

(* the data bytes (opcode, count and check byte excluded) to rx_data;
   then rx_status gets ok @ length (all bytes, check byte included, 7
   bits) @ opcode *)
let%to_host rx_data = bits 8 ~depth:32
let%to_host rx_status = bits 16 ~depth:8
let%var op = bits 8 and cnt = bits 8 and ckok = bits 1
let%acc racc = sum_acc ~init:0xFF ~op:`Xor ~width:8 ()

let code = op.:[6, 5]
let w n = of_int ~width:8 n

(* cnt - 3 data bytes, as streams of 64, 32, .., 1 words by its bits *)
let var_data = List.map (fun k -> branch (cnt.:[6, 0] -:. 3).:(k) [ stream ~words:(w (1 lsl k)) rx_data ]) [ 6; 5; 4; 3; 2; 1; 0 ]

type rst = Rx | Brk

let%transaction receive_loop =
  [ machine Rx (function
      | Rx ->
          [ reset racc;
            (* a timed step between messages (the stop bit is mark: at once),
               so the receive starts fresh *)
            wait (is lnet high);
            receive ln
              [ chars ~stop:1 ~else_:[ goto Brk ]
                  [ feed racc
                      [ field op;
                        branch op.:(7)
                          [ branch (code ==:. 1) [ stream ~words:(w 2) rx_data ];
                            branch (code ==:. 2) [ stream ~words:(w 4) rx_data ];
                            branch (code ==:. 3) ([ field cnt ] @ var_data) ] ];
                    branch op.:(7) [ checksum ~ok:ckok racc ] (* a data byte with no opcode: ignored *) ] ];
            branch op.:(7)
              [ branch (code <>:. 3) [ cnt := mux code [ w 2; w 4; w 6; w 0 ] ]; push rx_status (ckok @: cnt.:[6, 0] @: op) ];
            goto Rx ]
      | Brk (* a framing error (a BREAK, a collision): wait for mark, start over *) ->
          [ wait (is lnet high); goto Rx ]) ]

let%process loconet_rx = [ receive_loop ]

(* ---------------- transmitter ---------------- *)

(* the host pushes whole messages without the check byte; tx_done gets 1
   sent, 2 collision (BREAK sent, will retry) per attempt *)
let%param backoff = bits 20 (* CD backoff + priority delay, in cycles *)
let%from_host tx_q = bits 8 ~depth:32
let%to_host tx_done = bits 2 ~depth:8
let%var bk = bits 20 and op_t = bits 8 and cnt_t = bits 8 and rem_t = bits 8 and var_t = bits 1
let%acc tacc = sum_acc ~init:0xFF ~op:`Xor ~width:8 ()

type tst = Next | Try | Coll

let fixed_rem o = mux o.:[6, 5] [ w 0; w 2; w 4; w 0 ]

let%transaction transmit =
  [ bk := backoff;
    machine Next (function
      | Next ->
          [ pop tx_q ~into:op_t;
            var_t := op_t.:[6, 5] ==:. 3;
            rem_t := fixed_rem op_t;
            branch var_t [ pop tx_q ~into:cnt_t; rem_t := cnt_t -:. 3 ];
            goto Try ]
      | Try ->
          [ reset tacc;
            wait (stable (is lnet high) ~for_:(cycles_of bk)) (* CSMA: mark for the backoff *);
            send ln
              [ monitored ~else_:[ goto Coll ]
                  [ chars ~stop:1
                      [ feed tacc [ field op_t; branch var_t [ field cnt_t ]; branch (rem_t ==:. 0) [] ~else_:[ stream ~words:rem_t tx_q ] ];
                        checksum tacc ] ] ];
            push tx_done (of_int ~width:2 1);
            goto Next ]
      | Coll (* the echo differed: BREAK, then retry after the backoff *) ->
          [ drive lnet low; hold (cycles (break_bits * bit)); drive lnet released; push tx_done (of_int ~width:2 2); goto Try ]) ]

let%process loconet_tx = [ transmit ]

let%program loconet_board = chip [ place loconet_rx [ lnet => uio 0 ]; place loconet_tx [ lnet => uio 0 ] ]

let programs = [ ("loconet_board", loconet_board) ]
