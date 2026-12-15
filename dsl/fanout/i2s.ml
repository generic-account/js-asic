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

(* GAP: a line carries one data pin each way, and a bit is either sent or
   read, never both. I2S needs three pins on one bit clock: WS (with SD,
   in the same bit), SD out and SD in (full duplex). So: WS is checked by
   a step between slots instead of being a frame item; duplex takes two
   engines; as master, a third engine drives WS. One engine could do all
   of it with a line of several pins and an item for both directions in
   the same bits. *)

(* Speed: an engine reads SCK through a 2-cycle synchroniser and does
   about 14 cycles of steps between slots, all inside one bit: SCK up to
   about 3 MHz (48 kHz x 64 bits is 3.07 MHz: just; TDM-8 at 48 kHz is
   not). The build checks this only on period and quanta lines: on a
   clocked_by line, late steps make the grid slip, and a bit is lost. *)
open Protodsl.Proto

let%pin sck = input and ws = input and sd_in = input
let%pin sd_out = output

let%param slots = bits 4 (* per frame: 2 for I2S; 1..15 for TDM *)
let%param tdm = bits 1 (* 0: I2S, WS 50 %; 1: TDM, a one-bit frame sync *)
let%param padded = bits 1 (* 1: 32-bit slots; 0: 24-bit slots *)

(* I2S "Serial data": the receiver latches on the rising (leading) edge;
   the transmitter may change on either edge, here t_hold after the fall. *)
let rx_bus = line ~rx:sd_in (Timing.clocked_by ~sample:Rise sck)
let tx_bus = line ~tx:sd_out (Timing.clocked_by ~sample:Rise sck)

(* The edge that starts a frame: WS falls (I2S, the left slot), or the
   frame sync rises (TDM, slot 0). *)
let frame_starts = (falls ws &: ~:tdm) |: (rises ws &: tdm)

(* No SCK edge for 20 us (the slowest I2S here, 8 kHz x 64, has 2 us bits). *)
let clock_stopped = stable (is sck low) ~for_:(us 20) |: stable (is sck high) ~for_:(us 20)

(* After a slot's last bit is read, WS already shows the next slot (its
   change came half a bit earlier). [wrap]: the next slot is slot 0.
     I2S: WS must be low before slot 0, high before slot 1: WS = ~wrap.
     TDM: the frame sync is high only before slot 0: WS = wrap.
   So WS is out of place when (WS xor wrap) = tdm. *)
let ws_out_of_place wrap = (is ws high ^: wrap) ==: tdm

(* GAP: [reserved] and [skip] have no run-time length (only [field] and
   [stream] take ~bytes), so a pad of 0 or 8 bits is a field on a var that
   is never assigned (0 at reset). *)
let pad x = field x ~bits:(padded @: zero 3)

type sync = Sync | Slot | Lost

(* ---------------- Receiver ---------------- *)

let%var rx_sample = bits 24 and rx_pad = bits 8 and rx_slot = bits 4 and rx_wrap = bits 1
let%to_host rx_samples = bits 28 ~depth:64 (* slot, sample; slot 15: lost sync, the next word is slot 0 *)

(* WS is checked between slots, by a step that reads the pin (first GAP
   above). A short or long slot shows up as WS out of place. *)
(* GAP: I2S lets word lengths differ: a receiver zero-fills a short word
   and drops the extra bits of a long one, the WS edge saying where the
   word ends. A frame item cut off by [~on] is not stored at all, so this
   needs fixed slots. A field that a condition can end early (keeping the
   bits read so far, MSB-aligned) would cover it. *)
let%transaction receive_audio =
  [ machine Sync ~on:[ (clock_stopped, Lost) ] (function
      | Sync ->
          [ wait frame_starts;
            rx_slot := zero 4;
            receive rx_bus [ reserved gnd (* the last bit of the slot before *) ];
            goto Slot ]
      | Slot ->
          [ receive rx_bus [ field rx_sample; pad rx_pad ];
            push rx_samples (rx_slot @: rx_sample);
            rx_wrap := rx_slot ==: slots -:. 1;
            rx_slot := mux2 rx_wrap (zero 4) (rx_slot +:. 1);
            branch (ws_out_of_place rx_wrap) [ goto Lost ];
            goto Slot ]
      | Lost -> [ push rx_samples (ones 4 @: zero 24); goto Sync ]) ]

let%process audio_rx = [ receive_audio ]

(* ---------------- Transmitter ---------------- *)

(* Samples as 3 bytes each, MSB first, slot 0 first. A missing byte goes
   out as 0s (silence) and sets the FIFO's underrun flag, so the bit grid
   never stops for the host. *)
(* GAP: a stream takes each byte when its first bit is due, so a slot that
   finds only some of its 3 bytes sends them, then 0s, and every later
   slot is a byte off. A whole word from a wider FIFO, or 0 if none
   (a [field] from a FIFO, or a [pop] that takes no time when [has_data]),
   would keep the channels aligned. [pop] itself takes time, which would
   break the bit grid between slots. *)
let%from_host tx_samples = bits 8 ~depth:96
let%to_host tx_lost = bits 4 (* the slot where WS was out of place, or 15: SCK stopped *)
let%var tx_pad = bits 8 and tx_slot = bits 4 and tx_wrap = bits 1

let%transaction send_audio =
  [ machine Sync ~on:[ (clock_stopped, Lost) ] (function
      | Sync ->
          [ wait frame_starts;
            tx_slot := zero 4;
            send tx_bus [ reserved gnd (* the bit after the WS edge *) ];
            goto Slot ]
      | Slot ->
          [ send tx_bus [ stream tx_samples ~words:(of_int ~width:2 3); pad tx_pad ];
            tx_wrap := tx_slot ==: slots -:. 1;
            branch (ws_out_of_place tx_wrap) [ push tx_lost tx_slot; goto Sync ];
            tx_slot := mux2 tx_wrap (zero 4) (tx_slot +:. 1);
            goto Slot ]
      | Lost -> [ push tx_lost (ones 4); goto Sync ]) ]

let%process audio_tx = [ send_audio ]

(* ---------------- Clock master ---------------- *)

(* SCK and WS, for the two processes above and for the other devices.
   WS is the data of a line clocked by SCK, so it changes [t_hold] into
   SCK's low phase, as I2S requires. SCK = 60 MHz / (2 x half_period).
   The ~13 cycles of steps between slots run in SCK's high phase; if
   half_period is shorter, SCK stays low longer at each slot boundary. *)
(* GAP: bit times are whole cycles, and 60 MHz has no exact audio rate
   (48 kHz x 64 needs 19.53 cycles a bit). A fractional period (alternate
   19 and 20, as a fractional-N divider does) would give the right average
   rate. A codec's MCLK (256 fs) is not made here either. *)
let%pin sck_out = output and ws_out = output
let%param half_period = bits 8

let clocks = line ~tx:ws_out (Timing.clocked sck_out ~t_low:(cycles_of half_period) ~t_high:(cycles_of half_period) ~t_hold:(cycles 1))

let%var k = bits 4 and ws_first = bits 1 and ws_level = bits 1

(* WS over slot k, counted from its first bit (the one after the edge):
   I2S: low for slot 0, high for slot 1. TDM: high in slot 0's first bit. *)
(* GAP: an output line idles high (no ~idle level), so a TDM frame sync
   goes high when the transaction starts, the first frame has no rising
   edge, and slaves (ours too) start at the second frame. *)
type each = Each_slot

let%transaction make_clocks =
  [ k := zero 4;
    machine Each_slot (function
      | Each_slot ->
          [ ws_first := mux2 tdm (k ==:. 0) (lsb k);
            ws_level := lsb k &: ~:tdm;
            send clocks [ field ws_first; field (repeat ws_level 23); field (repeat ws_level 8) ~bits:(padded @: zero 3) ];
            k := mux2 (k ==: slots -:. 1) (zero 4) (k +:. 1);
            goto Each_slot ]) ]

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
  chip
    [ place audio_clocks [ sck_out => uio 0; ws_out => uio 1 ];
      place audio_rx [ sck => uio 0; ws => uio 1; sd_in => ui 2 ];
      place audio_tx [ sck => uio 0; ws => uio 1; sd_out => uo 0 ] ]
