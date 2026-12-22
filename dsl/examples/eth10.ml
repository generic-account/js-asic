(* 10BASE-T Ethernet MAC on raw pins (IEEE 802.3 clauses 3, 4, 14), half
   duplex: carrier sense, collision detection, jam and backoff (4.2.3.2).
   td / td_en: data and enable of a twisted-pair driver (disabled = idle);
   rd: the output of a receive comparator.

   preamble 7 x 55 | SFD D5 | dst(6) src(6) type(2) payload(46..1500) | FCS(4)

   The chip moves the MAC frame as bytes, each bit 0 first; the host
   builds and parses its header. *)
open Protodsl.Proto

let%pin td = output and td_en = output
let%pin rd = input

let eth = line ~tx:td ~rx:rd ~coding:Manchester ~bit_order:Lsb_first (Timing.period (ns 100))
let fcs ?ok items = crc ~width:32 ~poly:0x04C11DB7 ~init:0xFFFFFFFF ~xor_out:0xFFFFFFFF ?ok items

(* No transition for 2 bit times: the frame is over. *)
let carrier_lost = stable (is rd high) ~for_:(ns 200) |: stable (is rd low) ~for_:(ns 200)

(* ---------------- Transmit ---------------- *)

(* Per frame the host pushes its length (60..1514 bytes, without the FCS),
   then its bytes; a frame starts once it is all queued, so it never runs
   dry, and tx_bytes holds it whole, so a collision can send it again. An error ends the transaction; the host then empties
   tx_length and tx_bytes and starts it again. *)
type tx_error = Bad_length | Excessive_collisions

let%from_host tx_length = bits 16 and tx_bytes = bits 8 ~depth:1514 (* the longest frame *)
let%param seed = bits 16 (* not 0; different on every node, e.g. from the MAC address *)
let%var length = bits 16 and collided = bits 1 and attempts = bits 5 and mask = bits 10 and random = bits 16
let%var slots = bits 10 and elapsed = bits 10
let%var rest = bits 16 (* the bytes after the first *)

(* Someone else on the wire: activity longer than a link pulse. While we
   send, that is a collision (we do not hear ourselves). *)
let busy = stable (~:carrier_lost) ~for_:(ns 450)
let quiet = stable carrier_lost ~for_:(ns 9600) (* and for the inter-packet gap *)
let clear = stable (~:busy) ~for_:(ns 6400) (* no collision during the preamble *)

let preamble = of_int ~width:8 0xD5 @: of_int ~width:56 0x55555555555555 (* bit 0 goes first *)
let link_pulse = seq [ drive td_en high; hold (ns 100); drive td_en low ] (* td idles high *)

type tx_state = Idle | Sending | Backoff | Slots
type frame_state = Frame | Collided

let%transaction transmit =
  [ random := seed;
    machine Idle (function
      | Idle ->
          [ wait (has_data tx_length) ~timeout:(ms 16) ~else_:[ link_pulse; goto Idle ];
            pop tx_length ~into:length;
            branch ((length <:. 60) |: (length >:. 1514)) [ fail Bad_length ];
            wait (has_data tx_bytes ~words:length);
            rest := length -:. 1;
            attempts := zero 5;
            mask := zero 10;
            goto Sending ]
      | Sending ->
          [ wait quiet ~timeout:(ms 16) ~else_:[ link_pulse; goto Sending ];
            collided := gnd;
            drive td_en high;
            send eth [ reserved preamble ] (* finished even after a collision (4.2.3.2.4) *);
            machine Frame ~on:[ (busy &: ~:collided, Collided) ] (function
              | Frame ->
                  [ (* ~on catches a collision still going; clear catches one that ended during the preamble *)
                    branch (~:clear) [ goto Collided ];
                    (* the first byte apart: a stream of run-time length may
                       have no words, and then the CRC's word would issue in
                       the same bit as the branch *)
                    send eth [ fcs [ stream tx_bytes; stream tx_bytes ~words:rest ] ] ]
              | Collided ->
                  [ collided := vdd;
                    hold (cycles 1) (* the jam starts its own bit grid *);
                    send eth [ reserved (ones 32) ] ]);
            hold (ns 250) (* TP_IDL (14.3.1.2.1): td idles high *);
            drive td_en low;
            hold (ns 9600) (* inter-packet gap *);
            branch collided [ goto Backoff ];
            goto Idle ]
      | Backoff (* 4.2.3.2.5: wait r slots of 512 bits, r random below 2^min(attempts, 10) *) ->
          [ attempts := attempts +:. 1;
            branch (attempts ==:. 16) [ fail Excessive_collisions ];
            mask := mux2 (msb mask) mask (mask.:[8, 0] @: vdd);
            (* 11 LFSR steps at once (taps 16, 14, 13, 11): every bit of r is new *)
            random := random.:[4, 0] @: (random.:[15, 5] ^: random.:[13, 3] ^: random.:[12, 2] ^: random.:[10, 0]);
            slots := random.:[9, 0] &: mask;
            elapsed := zero 10;
            goto Slots ]
      | Slots (* link pulses go on meanwhile: one every 256 slots, about 13 ms *) ->
          [ branch (elapsed ==: slots) [ goto Sending ];
            hold (ns 51200) (* a slot: 512 bits *);
            elapsed := elapsed +:. 1;
            branch ((elapsed.:[7, 0] ==:. 0) &: (elapsed <>: slots)) [ link_pulse ];
            goto Slots ]) ]

(* ---------------- Receive ---------------- *)

type rx_status = Ok | Short | Long | Bad_fcs

let%var rx_length = bits 16 and rx_fcs_ok = bits 1
let%to_host rx_bytes = bits 8
let%to_host rx_status = bits 18 (* rx_status(2), length with the FCS *)

let status =
  mux2 (rx_length >:. 1518) (code Long ~width:2)
    (mux2 (rx_length <:. 64) (code Short ~width:2)
       (mux2 (~:rx_fcs_ok) (code Bad_fcs ~width:2) (code Ok ~width:2)))

(* Clock recovery may eat the first preamble bits, so the receiver hunts
   for the last preamble octet and the SFD. A link pulse ends the receive
   before any SFD. A fragment ends it wherever it stops, and is reported
   as short. The bytes pushed include the FCS. *)
let%transaction receive_frames =
  [ forever
      [ wait (~:carrier_lost);
        receive eth ~hunt:(of_int ~width:16 0xD555)
          [ fcs ~ok:rx_fcs_ok [ stream rx_bytes ~until:carrier_lost ~count:rx_length ] ];
        branch (rx_length <>:. 0) (* 0 = a link pulse or noise: no SFD *)
          [ push rx_status (status @: rx_length) ] ] ]

let%process eth_tx = [ transmit ]
let%process eth_rx = [ receive_frames ]
