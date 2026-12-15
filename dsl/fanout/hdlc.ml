(* HDLC / SDLC framing on a synchronous serial line (ISO/IEC 13239; clause
   numbers below are ITU-T X.25 (10/96) 2.2, which restates them), as a DTE:
   the modem (DCE) drives both clocks, we change TxD after TxC falls and it
   reads on the rise (V.24 circuits 103/114, 104/115).

     flag 7E | address  control  information... | FCS(16) | flag 7E

   Each octet goes LSB first (2.2.8); the FCS goes x^15 first (2.2.7).
   Between flags the sender inserts a 0 after any five 1s (2.2.5), so six
   1s only ever appear in a flag; seven or more are an abort (2.2.10). The
   chip moves whole frames: address and control are the host's first bytes. *)
open Protodsl.Proto

let%pin txc = input and rxc = input
let%pin txd = output
let%pin rxd = input

let flag = of_int ~width:8 0x7E

(* 2.2.7: CRC-CCITT, preset to ones, sent inverted. *)
let fcs16 items = crc ~width:16 ~poly:0x1021 ~init:0xFFFF ~xor_out:0xFFFF items

(* ---------------- Transmit ---------------- *)

let hdlc_tx = line ~tx:txd ~bit_order:Lsb_first (Timing.clocked_by ~sample:Rise txc)

(* Per frame the host pushes its bytes (address, control, information),
   then their number, so a frame never runs out of bytes. Pushing to
   [abort_request] aborts the frame being sent and drops its bytes. *)
type tx_error = Bad_length

let%from_host tx_bytes = bits 8 ~depth:512 and tx_length = bits 16
let%from_host abort_request = bits 1
let%var length = bits 16 and dropped = bits 8 and request = bits 1

type tx_state = Fill | Frame | Abort | Drop

let%transaction transmit =
  [ machine Fill ~on:[ (has_data abort_request, Abort) ] (function
      | Fill (* 2.2.11: flags between frames *) ->
          [ branch (has_data tx_length) [ goto Frame ]; send hdlc_tx [ reserved flag ]; goto Fill ]
      | Frame ->
          [ pop tx_length ~into:length;
            (* 2.2.9: at least 32 bits between flags, with the FCS *)
            branch ((length <:. 2) |: (length >:. 512)) [ fail Bad_length ];
            send hdlc_tx
              [ reserved flag;
                (* GAP: [stuffed] inserts a complement bit after [after] equal
                   bits of either value. HDLC inserts a 0 only after five 1s
                   (2.2.5); five 0s go out as they are. As written this also
                   sends a 1 after five 0s, which no HDLC receiver removes.
                   Missing: the value of the runs, e.g. [stuffed ~ones:true]
                   (USB too: a 0 after six 1s). *)
                stuffed ~after:5 ~else_:[] (* only a reader runs it *) [ fcs16 [ stream tx_bytes ~bytes:length ] ];
                reserved flag ];
            length := zero 16;
            goto Fill ]
      | Abort (* 2.2.10: seven or more 1s, no 0 inserted; tx idles at 1 once cut off *) ->
          [ pop abort_request ~into:request; send hdlc_tx [ reserved (ones 8) ]; goto Drop ]
      | Drop (* the cut-off frame's bytes stay in the FIFO *) ->
          [ branch (length ==:. 0) [ goto Fill ];
            pop tx_bytes ~into:dropped;
            length := length -:. 1;
            goto Drop ]) ]
(* GAP: if the host is late after all, a [stream] underrun sends 0s and an
   inverted FCS; HDLC aborts the frame instead (2.2.10). Missing: a way to
   act on the underrun, e.g. an [~else_] on [stream]. *)

(* ---------------- Receive ---------------- *)

(* GAP: the frame would be one receive,

     receive hdlc_rx ~hunt:flag
       [ stuffed ~ones:true ~after:5 ~else_:[ .. ]
           [ fcs16 ~ok [ stream_until rx_bytes ~count (* the closing flag *) ] ] ]

   but (1) [stuffed] cannot be ones-only (above); (2) the end is a bit
   pattern on the line itself, the closing flag, and [stream_until] stops
   only on a watched condition (pins, edges, timers, vars); (3) a
   [stream_until] cannot sit inside [stuffed] (only alone or in a crc); and
   (4) [stuffed]'s six equal bits are always an error, here they end the
   frame (then a 0) or abort it (a 7th 1). Missing, smallest: [stuffed]
   with a run value, and [stream_until] stopping on a constant pattern
   read from the line, as [~hunt] starts on one (with the pattern's bits
   not delivered and checked before destuffing).

   So the receiver works bit by bit in steps: destuffing, flag and abort
   detection, and the FCS in the ALU. Each received bit runs up to about
   30 cycles (see the build's summary), so RxC is at most about 1.8 MHz. *)

let hdlc_rx = line ~rx:rxd ~bit_order:Lsb_first (Timing.clocked_by ~sample:Rise rxc)

(* Per frame: its bytes, FCS included, then a status word: 2 bits and the
   number of bytes pushed. 0 good, 1 FCS error, 2 not whole octets or under
   32 bits (2.2.9), 3 aborted (2.2.10). Back-to-back flags are idle fill. *)
let%to_host rx_bytes = bits 8 ~depth:512 and rx_status = bits 18

let%var b = bits 1 and run = bits 3 (* 1s in a row *) and held = bits 3 and octet = bits 3 and f = bits 1
let%var window = bits 16 and fcs_reg = bits 16 and count = bits 16

type rx_state = Hunt | Opened | Bit | One | Zero | Flag | Aborted

let report status = seq [ push rx_status (of_int ~width:2 status @: count); goto Opened ]

(* Data bits shift into [window] from the top. The last 6 are held back:
   if a flag follows, they were its 0 and five 1s. An older bit is
   committed: into the FCS, and every 8th time a byte goes to the host. *)
let commit =
  seq
    [ f := window.:(9) ^: msb fcs_reg;
      fcs_reg := sll fcs_reg 1 ^: mux2 f (of_int ~width:16 0x1021) (zero 16);
      octet := octet +:. 1;
      branch (octet ==:. 0) [ push rx_bytes window.:[9, 2]; count := count +:. 1 ] ]

let data_bit = seq [ window := b @: window.:[15, 1]; branch (held ==:. 6) [ commit ] ~else_:[ held := held +:. 1 ] ]

let%transaction receive_frames =
  [ machine Hunt (function
      | Hunt (* a 0 and six 1s (first read is bit 0), then the flag's last 0 *) ->
          [ receive hdlc_rx ~hunt:(of_int ~width:7 0b1111110) [ expect gnd ~else_:[ goto Hunt ] ]; goto Opened ]
      | Opened ->
          [ run := zero 3;
            held := zero 3;
            octet := zero 3;
            count := zero 16;
            fcs_reg := ones 16;
            goto Bit ]
      | Bit -> [ receive hdlc_rx [ field b ]; branch b [ goto One ] ~else_:[ goto Zero ] ]
      | One ->
          [ run := run +:. 1;
            branch (run ==:. 7) [ goto Aborted ];
            branch (run ==:. 6) [ goto Bit ] (* a flag or an abort: not data *);
            data_bit;
            goto Bit ]
      | Zero ->
          [ branch (run ==:. 6) [ goto Flag ];
            branch (run ==:. 5) [ run := zero 3; goto Bit ] (* inserted by the sender: dropped *);
            run := zero 3;
            data_bit;
            goto Bit ]
      | Flag (* the 6 held bits were the flag's *) ->
          [ branch ((count ==:. 0) &: (octet ==:. 0)) [ goto Opened ];
            branch (octet <>:. 0) [ report 2 ];
            branch (count <:. 4) [ report 2 ];
            (* 2.2.7: over data and FCS the register ends at this constant
               (0xF0B8 bit-reversed, as this register runs x^15 first) *)
            branch (fcs_reg <>:. 0x1D0F) [ report 1 ];
            report 0 ]
      | Aborted (* the host drops [count] bytes *) ->
          [ branch (count <>:. 0) [ push rx_status (of_int ~width:2 3 @: count) ]; goto Hunt ]) ]

let%process hdlc_transmitter = [ transmit ]
let%process hdlc_receiver = [ receive_frames ]

let%program hdlc_board =
  chip
    [ place hdlc_transmitter [ txc => ui 0; txd => uo 0 ];
      place hdlc_receiver [ rxc => ui 1; rxd => ui 2 ] ]
