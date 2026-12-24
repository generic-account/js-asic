(* S/PDIF receiver (IEC 60958-1), any rate up to 48 kHz (format: spdif_tx.ml).

   WORKAROUND (no biphase-mark reader): a Manchester reader on the slot
   boundaries. Every data slot starts with a transition and a 1's middle
   one comes half a slot later, under the reader's 3/4 bit, so the reader
   takes each slot start as a "bit middle" and reads L_k, the level of slot
   k's first half. Then b_k = ~(L_k xor L_k+1): 2 ops a word in software.
   The even parity over slots 4..31 telescopes to L_4 xor L_32, so "parity
   good" is "the next preamble starts at the level slot 4 did".
   A preamble is found by its 1.5-slot level (a [stable] over 25 cycles;
   data holds a level at most 1 slot, 19.5) and told apart by its half
   slots 4..7 (B 1000, W 0100, M 0010 relative to its first level), read on
   a 10-cycle NRZ line timed from the stable. The slot reader must start
   between M's last preamble edge (half 7) and slot 4's first: a window of
   one half slot that the steps' fixed costs place it in.
   HAZARD: the run after a subframe must end before the next preamble's
   stable holds (~20 cycles), or the wait ends at once and every later
   time is off; the checker does not see this (no "must start before"
   check). On the barrel the run's length is op counts, not these cycles.
   The Manchester line's rate
   only bounds the reader (3/4 of 19 cycles between middles): it follows
   the transmitter's clock, whatever it is. *)
open Protodsl.Proto

let%pin spdif_in = input

let slots_rx = line ~rx:spdif_in ~bit_order:Lsb_first ~coding:Manchester (Timing.period (cycles 19))
let halves_rx = line ~rx:spdif_in ~bit_order:Lsb_first (Timing.period (cycles 10))

let long_level = stable (is spdif_in high) ~for_:(cycles 25) |: stable (is spdif_in low) ~for_:(cycles 25)

let align = match Sys.getenv_opt "ALIGN" with Some s -> int_of_string s | None -> 3

(* to host: half slots 6..4, the first level, parity ok, C U V, audio 24 *)
let%to_host rx_subframes = bits 32
let%var pol = bits 1 and h = bits 4 and raw = bits 29 and parity_ok = bits 1

type state = Sync

let%transaction receive_audio =
  [ machine Sync (function
      | Sync ->
          [ wait long_level;
            (* every preamble's first level ends at 1.5 slots: time from that edge *)
            wait (rises spdif_in |: falls spdif_in);
            pol := is spdif_in low (* the first level was high *);
            hold (cycles align);
            (* half slots 4..7, then at once the slot starts: after M's
               last preamble edge (half 7), before slot 4's *)
            receive halves_rx [ field h ];
            receive slots_rx [ field raw ];
            parity_ok := lsb raw ==: msb raw;
            raw := raw ^: srl raw 1;
            (* WORKAROUND (time): the host tells the preamble from h and pol
               (h xnor pol: B 0001, W 0010, M 0100; any other is not one):
               this run must end before the next preamble's stable, ~22
               cycles, and checking it here takes 9 more *)
            push rx_subframes (h.:[2, 0] @: pol @: parity_ok @: ~:(raw.:[26, 0]));
            goto Sync ]) ]

let%process spdif_rx = [ receive_audio ]
let%program spdif_rx_board = chip [ place spdif_rx [ spdif_in => ui 0 ] ]
let programs = [ ("spdif_rx", spdif_rx_board) ]
