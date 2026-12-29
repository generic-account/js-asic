(* I2S TDM-8 slave (DSP / TDM mode as in codec data sheets, e.g. TI
   TLV320AIC3204 / ADI ADAU1761 "TDM mode": the cited timing is the common
   one, as recalled, not re-checked against one text):
     BCLK  from the codec. Data and FS change on its fall, are read on
           its rise.
     FS    a pulse one BCLK long (high for one bit), one bit before the
           MSB of slot 0 (a 1-bit delay, as I2S); so it is high in the
           LSB of the last slot of the frame before.
     SD    8 slots of 32 bits, MSB first. Each device transmits only in
           its slots and is high-Z in the others (one shared SD line).
   48 kHz x 8 x 32 = 12.288 MHz BCLK (81.4 ns, 4.88 cycles at 60 MHz).

     BCLK  _/‾\_/‾\_/‾\_/‾\_/‾ ... ‾\_/‾\_/‾\_/‾
     FS    ‾‾‾\___________________ ... _____/‾‾‾\___
     SD    s7.0| s0.31 s0.30 ...      s7.1 |s7.0| s0.31

   A receiver and a transmitter are separate processes (one engine or
   thread each), so both directions run at once; [rx_slots] and
   [tx_slots] say which slots each takes. *)
open Protodsl.Proto

let%pin bclk = input and fs = input and sd_in = input
let%pin sd_out = inout

let%param rx_slots = bits 8 (* bit i: receive slot i *)
let%param tx_slots = bits 8 (* bit i: transmit in slot i *)

(* TDM_P (default 20): the shortest BCLK period, in cycles, the checks
   assume (12.288 MHz would be 4.88). *)
let p = match Sys.getenv_opt "TDM_P" with Some s -> int_of_string s | None -> 20
(* TDM_P_MASKED (default TDM_P): the same for the slot-selecting
   processes, so a speed search of the fast board can go below theirs *)
let p_masked = match Sys.getenv_opt "TDM_P_MASKED" with Some s -> int_of_string s | None -> p
let clock p = Timing.clocked_by ~sample:Rise ~min_period:(cycles p) bclk
let rx_line = line ~rx:sd_in (clock p_masked)
let tx_line = line ~tx:sd_out ~idle:released (clock p_masked)
let rx_line_fast = line ~rx:sd_in (clock p)
let tx_line_fast = line ~tx:sd_out ~idle:released (clock p)

(* BCLK stopped for 20 us *)
let clock_stopped = stable (is bclk low) ~for_:(us 20) |: stable (is bclk high) ~for_:(us 20)

type sync = Sync | Frame | Lost

(* the 8 slots, unrolled: each slot ours (32 bits, two 16-bit words of a
   host FIFO) or skipped *)
let slots mask ours = List.init 8 (fun i -> branch mask.:[i, i] [ ours ] ~else_:[ skip (of_int ~width:6 32) ])

(* ---------------- Receiver ---------------- *)

let%var rx_mask = bits 8
let%to_host rx_data = bits 16 ~depth:64 (* per frame, each received slot's high then low half, slots in order *)
let%to_host rx_lost = bits 1 ~depth:2 (* lost the frame sync (or BCLK) *)

let%transaction receive_tdm =
  [ rx_mask := rx_slots;
    machine Sync ~on:[ (clock_stopped, Lost) ] (function
      | Sync ->
          [ wait (rises fs);
            (* the FS bit: the LSB of the last slot before *)
            receive rx_line [ reserved gnd ];
            goto Frame ]
      | Frame ->
          [ receive rx_line (slots rx_mask (stream rx_data ~words:(of_int ~width:2 2)));
            (* FS is high in the frame's last bit (just read) *)
            branch (is fs low) [ goto Lost ];
            goto Frame ]
      | Lost -> [ push rx_lost vdd; goto Sync ]) ]

let%process tdm_rx = [ receive_tdm ]

(* WORKAROUND (barrel speed): every slot, as one stream of 16-bit words
   from the first FS until BCLK stops; the host picks its slots (word 2s
   and 2s + 1 of each 16). No loop pass, so no per-frame work, but no FS
   check after the first either. *)
let%var n_words = bits 16
let%to_host rx_all = bits 16 ~depth:64

let%transaction receive_all =
  [ wait (rises fs);
    (* the FS bit: wait for its read edge rather than read it, so the
       stream is the transfer's only item (a 1-bit item before it is the
       barrel's tightest point) *)
    wait (rises bclk);
    receive rx_line_fast [ stream rx_all ~count:n_words ~until:clock_stopped ];
    push rx_lost vdd ]

let%process tdm_rx_all = [ receive_all ]

(* ---------------- Transmitter ---------------- *)

let%var tx_mask = bits 8
let%from_host tx_data = bits 16 ~depth:32 (* each transmitted slot's high then low half *)
let%to_host tx_lost = bits 1 ~depth:2

let%transaction send_tdm =
  [ tx_mask := tx_slots;
    machine Sync ~on:[ (clock_stopped, Lost) ] (function
      | Sync ->
          [ wait (rises fs);
            (* the FS bit (the LSB of the last slot) is not ours: wait for
               its read edge, so the fresh send's first bit (slot 0's MSB)
               changes at the next fall. WORKAROUND (barrel): a [skip 1]
               here, as the receiver has, is due at once (its change edge
               has passed) and the port item is 3 cycles late *)
            wait (rises bclk);
            goto Frame ]
      | Frame ->
          [ send tx_line (slots tx_mask (stream tx_data ~words:(of_int ~width:2 2)));
            branch (is fs low) [ goto Lost ];
            goto Frame ]
      | Lost -> [ push tx_lost vdd; goto Sync ]) ]

let%process tdm_tx = [ send_tdm ]

let%program tdm_board =
  chip [ place tdm_rx [ bclk => ui 0; fs => ui 1; sd_in => ui 2 ]; place tdm_tx [ bclk => ui 0; fs => ui 1; sd_out => uio 0 ] ]
(* WORKAROUND (barrel speed, TX): every slot, one stream of [tx_words]
   16-bit words from the first FS on, no loop pass. Valid only when the
   chip owns every slot (not a shared SD line). *)
let%param tx_words = bits 16
let%transaction send_all =
  [ wait (rises fs); wait (rises bclk); send tx_line_fast [ stream tx_data ~words:tx_words ] ]

let%process tdm_tx_all = [ send_all ]

let%program tdm_fast_board =
  chip [ place tdm_rx_all [ bclk => ui 0; fs => ui 1; sd_in => ui 2 ]; place tdm_tx_all [ bclk => ui 0; fs => ui 1; sd_out => uio 0 ] ]
let programs = [ ("i2s_tdm", tdm_board); ("i2s_tdm_fast", tdm_fast_board) ]
