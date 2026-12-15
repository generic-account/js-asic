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
let fcs16 ?ok items = crc ~width:16 ~poly:0x1021 ~init:0xFFFF ~xor_out:0xFFFF ?ok items

(* 2.2.5: a 0 after five 1s. *)
let zero_insertion ?else_ items = stuffed ~value:vdd ~after:5 ?else_ items

(* ---------------- Transmit ---------------- *)

let hdlc_tx = line ~tx:txd ~bit_order:Lsb_first (Timing.clocked_by ~sample:Rise ~min_period:(ns 500) txc)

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
            send hdlc_tx [ reserved flag; zero_insertion [ fcs16 [ stream tx_bytes ~words:length ] ]; reserved flag ];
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
   inverted FCS; HDLC aborts the frame instead (2.2.10). Smallest fix: an
   [~else_] on a sending [stream] that runs on underrun (here: [goto Abort]). *)

(* ---------------- Receive ---------------- *)

(* At most 2 MHz: the Closing steps fit in half a bit (the build checks). *)
let hdlc_rx = line ~rx:rxd ~bit_order:Lsb_first (Timing.clocked_by ~sample:Rise ~min_period:(ns 500) rxc)

(* Per frame: its bytes, FCS included, then a status word: 2 bits and the
   number of bytes pushed. 0 good, 1 FCS error, 2 under 32 bits (2.2.9),
   3 aborted (2.2.10). Back-to-back flags are idle fill.
   GAP: a frame that is not whole octets (2.2.9) is reported as an FCS
   error: [stream_until] drops a partial last word without saying how
   many bits it had (6, the flag's 0 and five 1s, when whole). Smallest
   fix: [stream_until ?rest:v], the bits of the dropped word into [v]. *)
let%to_host rx_bytes = bits 8 ~depth:512 and rx_status = bits 18

let%var count = bits 16 and fcs_ok = bits 1 and seventh = bits 1

type rx_state = Hunt | Opened | Closing

(* Between flags: bytes until the sixth 1 in a row, a stuffing error;
   only that ends it. *)
let frame =
  [ zero_insertion ~else_:[ goto Closing ] [ fcs16 ~ok:fcs_ok [ stream_until rx_bytes gnd ~count ] ] ]

let report status = seq [ push rx_status (of_int ~width:2 status @: count); goto Opened ]

let%transaction receive_frames =
  [ machine Hunt (function
      | Hunt -> [ receive hdlc_rx ~hunt:flag frame (* goes to Closing *) ]
      | Opened -> [ receive hdlc_rx frame (* goes to Closing *) ]
      | Closing (* six 1s: a 0 makes them a flag, a 1 an abort *) ->
          [ receive hdlc_rx [ field seventh ];
            branch (seventh &: (count ==:. 0)) [ goto Hunt ] (* idle 1s *);
            branch seventh [ push rx_status (of_int ~width:2 3 @: count); goto Hunt ] (* the host drops [count] bytes *);
            branch (count ==:. 0) [ goto Opened ];
            branch (count <:. 4) [ report 2 ];
            branch (~:fcs_ok) [ report 1 ];
            report 0 ]) ]

let%process hdlc_transmitter = [ transmit ]
let%process hdlc_receiver = [ receive_frames ]

let%program hdlc_board =
  chip
    [ place hdlc_transmitter [ txc => ui 0; txd => uo 0 ];
      place hdlc_receiver [ rxc => ui 1; rxd => ui 2 ] ]
