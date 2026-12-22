(* I2S and TDM audio, 24-bit samples (Philips I2S bus specification,
   June 1996; TDM as in codec data sheets: a one-bit frame sync).

     SCK   bit clock. Data changes on its fall, is read on its rise.
     WS    word select (I2S: low = left, high = right) or frame sync (TDM:
           high for one bit). It changes on an SCK fall, one bit before the
           MSB of the slot it announces.
     SD    data, MSB first.

   Each slot is the sample's 24 bits, then 8 zeros if [padded] (32-bit
   slots, 64 bits per I2S frame), or nothing (24-bit slots). Seen from the
   WS edge, the first bit of a slot is the last bit of the one before.

     WS   ‾‾‾‾\_________________________________/‾‾‾‾‾‾‾‾‾‾‾‾‾‾‾‾‾
     SD    ... | x | L23 L22 ... L0 | 0 x 8      | R23 ...
                 ^ the bit after the WS edge belongs to the slot before

   A receiver and a transmitter are separate processes, so both directions
   run at once. Both are clock slaves: they read SCK and WS. As clock
   master, a third process drives SCK and WS, and the other two read them
   back from the same pins. *)

open Protodsl.Proto

let%pin sck = input and ws = input and sd_in = input
let%pin sd_out = output

let%param slots = bits 4 (* per frame: 2 for I2S; 1..15 for TDM *)
let%param tdm = bits 1 (* 0: I2S, WS 50 %; 1: TDM, a one-bit frame sync *)
let%param padded = bits 1 (* 1: 32-bit slots; 0: 24-bit slots *)

(* I2S "Serial data": the receiver latches on the rising (leading) edge;
   the transmitter may change on either edge, here t_hold after the fall. *)
(* Allow 10 cycles from the last sample to the next change: a phase of
   at least 20/2 - 1, then t_hold. *)
let clock = Timing.clocked_by ~sample:Rise ~t_hold:(cycles 1) ~min_period:(cycles 20) sck
let rx_bus = line ~rx:sd_in clock
let tx_bus = line ~tx:sd_out ~idle:low clock
let padding = branch padded [ reserved (zero 8) ]

(* The edge that starts a frame: WS falls (I2S, the left slot), or the
   frame sync rises (TDM, slot 0). A watched condition reads 1-bit vars,
   not params, so each process first copies [tdm] into its own [mode]. *)
let frame_starts mode = (falls ws &: ~:mode) |: (rises ws &: mode)

(* No SCK edge for 20 us (the slowest I2S here, 8 kHz x 64, has 2 us bits). *)
let clock_stopped = stable (is sck low) ~for_:(us 20) |: stable (is sck high) ~for_:(us 20)

(* GAP: [lanes] packs WS and SD together. A separate synchronous
   field for WS would allow checking it alongside each data bit. *)
(* After a slot's last bit is read, WS already shows the next slot (its
   change came half a bit earlier). [wrap]: the next slot is slot 0.
     I2S: WS must be low before slot 0, high before slot 1: WS = ~wrap.
     TDM: the frame sync is high only before slot 0: WS = wrap.
   So WS is out of place when (WS xor wrap) = tdm. *)
let ws_out_of_place wrap = (is ws high ^: wrap) ==: tdm

type sync = Sync | Slot | Lost

(* ---------------- Receiver ---------------- *)

let%var sample_hi = bits 16 and sample_lo = bits 8
let%var rx_last = bits 4 and rx_slot = bits 4 and next_slot = bits 4 and rx_wrap = bits 1 and rx_tdm = bits 1
let%to_host rx_samples = bits 28 ~depth:8 (* slot, sample; slot 15: lost sync, the next word is slot 0. A flop FIFO: a frame buffer's words have at most 16 bits *)

(* GAP: I2S lets word lengths differ: a receiver zero-fills a short word
   and drops the extra bits of a long one, the WS edge saying where the
   word ends. A frame item cut off by [~on] is not stored at all, so this
   needs fixed slots. A field that a condition can end early (keeping the
   bits read so far, MSB-aligned) would cover it. *)
let%transaction receive_audio =
  [ rx_last := slots -:. 1;
    rx_tdm := tdm;
    machine Sync ~on:[ (clock_stopped, Lost) ] (function
      | Sync ->
          [ wait (frame_starts rx_tdm);
            next_slot := zero 4;
            receive rx_bus [ reserved gnd (* the last bit of the slot before *) ];
            goto Slot ]
      | Slot ->
          [ (* Count between bytes to leave time for the WS check. *)
            receive rx_bus [ field sample_hi ];
            rx_slot := next_slot;
            rx_wrap := rx_slot ==: rx_last;
            next_slot := mux2 rx_wrap (zero 4) (rx_slot +:. 1);
            receive rx_bus [ field sample_lo; padding ];
            push rx_samples (concat_msb [ rx_slot; sample_hi; sample_lo ]);
            branch (ws_out_of_place rx_wrap) [ goto Lost ];
            goto Slot ]
      | Lost -> [ push rx_samples (ones 4 @: zero 24); goto Sync ]) ]

let%process audio_rx = [ receive_audio ]

(* ---------------- Transmitter ---------------- *)

(* One FIFO word per slot. Underrun sends a whole silent sample. *)
let%from_host tx_samples = bits 24 ~depth:8 (* a flop FIFO: a frame buffer's words have at most 16 bits *)
let%to_host tx_lost = bits 4 (* the slot where WS was out of place, or 15: SCK stopped *)
let%var tx_slot = bits 4 and tx_last = bits 4 and tx_wrap = bits 1

(* Between two slots the transmitter has 10 cycles, and the padding test
   after the stream takes one of them, so it runs I2S's machine or TDM's,
   each with [ws_out_of_place] for its mode built in (one op, not two). *)
let transmitter ~tdm_mode =
  let frame_start = if tdm_mode then rises ws else falls ws in
  let out_of_place wrap = if tdm_mode then is ws high ^: wrap else ~:(is ws high ^: wrap) in
  machine Sync ~on:[ (clock_stopped, Lost) ] (function
    | Sync ->
        [ wait frame_start;
          tx_slot := zero 4;
          send tx_bus [ reserved gnd (* the bit after the WS edge *) ];
          goto Slot ]
    | Slot ->
        [ send tx_bus [ stream tx_samples; padding ];
          tx_wrap := tx_slot ==: tx_last;
          branch (out_of_place tx_wrap) [ push tx_lost tx_slot; goto Sync ];
          tx_slot := mux2 tx_wrap (zero 4) (tx_slot +:. 1);
          goto Slot ]
    | Lost -> [ push tx_lost (ones 4); goto Sync ])

let%transaction send_audio =
  [ tx_last := slots -:. 1; branch tdm [ transmitter ~tdm_mode:true ] ~else_:[ transmitter ~tdm_mode:false ] ]

let%process audio_tx = [ send_audio ]

(* ---------------- Clock master ---------------- *)

(* SCK and WS, for the two processes above and for the other devices.
   WS is the data of a line clocked by SCK, so it changes [t_hold] into
   SCK's low phase, as I2S requires. SCK = 60 MHz / (2 x half_period).
   Start WS high for I2S and low for TDM so the first edge is visible. *)
(* GAP: bit times are whole cycles, and 60 MHz has no exact audio rate
   (48 kHz x 64 needs 19.53 cycles a bit). A fractional period (alternate
   19 and 20, as a fractional-N divider does) would give the right average
   rate. A codec's MCLK (256 fs) is not made here either. *)
let%pin sck_out = output and ws_out = output
let%param half_period = bits 8

let half = cycles_of ~min:(cycles 10) half_period
let clocks =
  line ~tx:ws_out ~idle:low
    (Timing.clocked ~sample:Rise sck_out ~t_low:half ~t_high:half ~t_hold:(cycles 1))

let%var k = bits 4 and ws_first = bits 1 and k_last = bits 4 and clk_tdm = bits 1

(* WS over slot k, counted from its first bit (the one after the edge):
   I2S: low for slot 0, high for slot 1. TDM: high in slot 0's first bit.
   The level after the first bit is worked out inside the first bit: the
   steps between two sends have only SCK's high phase and t_hold (11
   cycles; they take 10, with [tdm] and [slots - 1] in vars), so the
   padding test comes before the 23 bits, not after the frame's last. *)
let ws_level n = mux2 (lsb k &: ~:tdm) (ones n) (zero n)
let%transaction make_clocks =
  [ k := zero 4;
    k_last := slots -:. 1;
    clk_tdm := tdm;
    branch (~:tdm) [ drive ws_out high ];
    forever
      [ ws_first := mux2 clk_tdm (k ==:. 0) (lsb k);
        send clocks
          [ field ws_first;
            branch padded [ field (ws_level 23); field (ws_level 8) ] ~else_:[ field (ws_level 23) ] ];
        k := mux2 (k ==: k_last) (zero 4) (k +:. 1) ] ]

let%process audio_clocks = [ make_clocks ]

(* ---------------- Programs ---------------- *)

(* A codec drives SCK and WS. *)
let%program i2s_slave_board =
  chip
    [ place audio_rx [ sck => ui 0; ws => ui 1; sd_in => ui 2 ];
      place audio_tx [ sck => ui 0; ws => ui 1; sd_out => uo 0 ] ]

(* We drive SCK and WS on uio 0 and 1; the receiver and transmitter read
   them back there, like any other slave on the bus. *)
let%program i2s_master_board =
  chip ~engines:Chip.[ times 3 tiny ]
    [ place audio_clocks [ sck_out => uio 0; ws_out => uio 1 ];
      place audio_rx [ sck => uio 0; ws => uio 1; sd_in => ui 2 ];
      place audio_tx [ sck => uio 0; ws => uio 1; sd_out => uo 0 ] ]
