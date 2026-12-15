(* 10BASE-T Ethernet MAC on raw pins (IEEE 802.3 clauses 3, 4, 14).
   td / td_en: data and enable of a twisted-pair driver (disabled = idle);
   rd: the output of a receive comparator.

   preamble 7 x 55 | SFD D5 | dst(6) src(6) type(2) | payload 46..1500 | FCS(4)

   Octets go LSB first; multi-byte header fields most significant byte
   first. The FCS goes x^31 first: the [crc]'s own bit_order. *)
open Protodsl.Proto

let%pin td = output and td_en = output
let%pin rd = input

let eth = line ~tx:td ~rx:rd ~coding:Manchester ~bit_order:Lsb_first (Timing.period (ns 100))

(* No transition for 2 bit times: the frame is over. *)
let carrier_lost = stable (is rd high) ~for_:(ns 200) |: stable (is rd low) ~for_:(ns 200)

(* [start]: the preamble and SFD, which differ by side. *)
let mac_frame ~start ~ok ~dst ~src ~ethertype payload =
  [ start;
    crc ~width:32 ~poly:0x04C11DB7 ~init:0xFFFFFFFF ~xor_out:0xFFFFFFFF ~bit_order:Msb_first ~ok
      [ field dst; field src; field ethertype; payload ] ]

(* ---------------- Transmit ---------------- *)

(* Per frame the host pushes a header (length, dst, src, type), then the
   payload. A header with a bad length ends the transaction with
   Bad_length; the host then empties tx_payload and starts it again. *)
type tx_error = Bad_length

let%from_host tx_header = bits 128 and tx_payload = bits 8
let%fields header_fields = { length = bits 16; dst = bits 48; src = bits 48; ethertype = bits 16 }
let%var h = header_fields and tx_fcs_ok = bits 1

let preamble = of_int ~width:56 0x55555555555555 @: of_int ~width:8 0xD5
let link_pulse = seq [ drive td_en high; drive td high; hold (ns 100); drive td_en low ]

type tx_state = Idle | Sending

let%transaction transmit =
  [ machine Idle (function
      | Idle -> [ wait (has_data tx_header) ~timeout:(ms 16) ~else_:[ link_pulse; goto Idle ]; goto Sending ]
      | Sending ->
          [ pop tx_header ~into:(concat_msb [ h.length; h.dst; h.src; h.ethertype ]);
            branch ((h.length <:. 46) |: (h.length >:. 1500)) [ fail Bad_length ];
            drive td_en high;
            send eth
              (mac_frame ~start:(reserved preamble) ~ok:tx_fcs_ok ~dst:h.dst ~src:h.src ~ethertype:h.ethertype
                 (stream tx_payload (Bytes h.length) ~max_bytes:1500));
            drive td high (* TP_IDL, roughly *);
            hold (ns 250);
            drive td_en low;
            hold (ns 9600) (* inter-packet gap *);
            goto Idle ]) ]

(* ---------------- Receive ---------------- *)

type rx_error = Runt | Giant | Crc_error

let%var rx = header_fields and rx_fcs_ok = bits 1
let%to_host rx_payload = bits 8
let%to_host rx_header = bits 114 (* status(2), dst, src, type; status 0 = good *)

let report status = push rx_header (concat_msb [ of_int ~width:2 status; rx.dst; rx.src; rx.ethertype ])

(* Clock recovery may eat the first preamble bits, so the receiver hunts
   for the last preamble octet and the SFD. [rx.length] counts the payload
   and the 4 FCS bytes, which also reach rx_payload. *)
type rx_state = Listening

let%transaction receive_frames =
  [ machine Listening (function
      | Listening ->
          [ wait (~:carrier_lost);
            catch
              [ receive eth
                  (mac_frame ~start:(hunt (of_int ~width:16 0x55D5)) ~ok:rx_fcs_ok ~dst:rx.dst ~src:rx.src
                     ~ethertype:rx.ethertype
                     (stream rx_payload (Until carrier_lost) ~max_bytes:1504 ~count:rx.length
                        ~else_:[ fail Giant ]));
                branch (rx.length <:. 50) [ fail Runt ];
                branch (~:rx_fcs_ok) [ fail Crc_error ];
                report 0 ]
              ~on_error:(function
                | Runt -> [ report 1 ]
                | Giant -> [ report 2; wait carrier_lost ]
                | Crc_error -> [ report 3 ]);
            goto Listening ]) ]

let%process eth_tx = [ transmit ]
let%process eth_rx = [ receive_frames ]
