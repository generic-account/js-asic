(* 10BASE-T Ethernet MAC on raw pins (IEEE 802.3 clauses 3, 4, 14).
   td / td_en: data and enable of a twisted-pair driver (disabled = idle);
   rd: the output of a receive comparator.

   preamble 7 x 55 | SFD D5 | dst(6) src(6) type(2) | payload 46..1500 | FCS(4)

   Octets go LSB first; multi-byte header fields most significant byte
   first. The FCS goes x^31 first: the [crc]'s own bit_order. *)
open Protodsl.Proto

type error = Bad_length | Runt | Giant | Crc_error

let%pin td = output and td_en = output
let%pin rd = input

(* The receiver's clock recovery may eat the first preamble bits, so it
   hunts for the last preamble octet and the SFD. *)
let eth =
  Line.create ~tx:td ~rx:rd ~start:(After (of_int ~width:16 0x55D5)) ~coding:Manchester ~bit_order:Lsb_first
    (Timing.bit_period (ns 100))

(* No transition for 2 bit times: the frame is over. *)
let carrier_lost = any [ stable (is rd high) ~for_:(ns 200); stable (is rd low) ~for_:(ns 200) ]

let mac_frame ?ok ~dst ~src ~ethertype payload =
  [ crc ~width:32 ~poly:0x04C11DB7 ~init:0xFFFFFFFF ~xor_out:0xFFFFFFFF ~bit_order:Msb_first ?ok
      [ field dst; field src; field ethertype; payload ] ]

(* ---------------- Transmit ---------------- *)

(* Per frame the host pushes a header (length, dst, src, type), then the payload. *)
let%from_host tx_header = bits 128 and tx_payload = bits 8
let%to_host tx_status = bits 2 (* 0 sent, 1 bad length *)
let%fields header_fields = { length = bits 16; dst = bits 48; src = bits 48; ethertype = bits 16 }
let%var h = header_fields

let link_pulse = seq [ drive td_en high; drive td high; hold (ns 100); drive td_en low ]

let%transaction transmit =
  [ forever
      [ wait (has_data tx_header) ~timeout:(ms 16);
        branch (has_data tx_header)
          [ catch
              [ pop tx_header ~into:(concat_msb [ h.length; h.dst; h.src; h.ethertype ]);
                check (all [ h.length >=:. 46; h.length <=:. 1500 ]) ~else_:[ fail Bad_length ];
                drive td_en high;
                send eth
                  ([ field (of_int ~width:56 0x55555555555555); field (of_int ~width:8 0xD5) ]
                  @ mac_frame ~dst:h.dst ~src:h.src ~ethertype:h.ethertype
                      (stream tx_payload ~bytes:h.length ~max_bytes:1500));
                drive td high (* TP_IDL, roughly *);
                hold (ns 250);
                drive td_en low;
                push tx_status (zero 2);
                hold (ns 9600) (* inter-packet gap *) ]
              ~on_error:(fun _ -> [ push tx_status (of_int ~width:2 1) ]) ]
          ~else_:[ link_pulse (* 16 ms without a frame *) ] ] ]

(* ---------------- Receive ---------------- *)

let%var rx = header_fields and fcs_ok = bits 1
let%to_host rx_payload = bits 8
let%to_host rx_header = bits 114 (* status(2), dst, src, type; status 0 = good *)

let report status = push rx_header (concat_msb [ of_int ~width:2 status; rx.dst; rx.src; rx.ethertype ])

(* [length] counts payload and FCS bytes. *)
let%transaction receive_frames =
  [ forever
      [ catch
          [ receive eth
              (mac_frame ~ok:fcs_ok ~dst:rx.dst ~src:rx.src ~ethertype:rx.ethertype
                 (stream rx_payload ~until:carrier_lost ~max_bytes:1504 ~count:rx.length
                    ~else_:[ fail Giant ]));
            check (rx.length >=:. 50) ~else_:[ fail Runt ];
            check fcs_ok ~else_:[ fail Crc_error ];
            report 0 ]
          ~on_error:(function
            | Runt -> [ report 1 ]
            | Giant -> [ report 2; wait carrier_lost ]
            | Crc_error -> [ report 3 ]
            | Bad_length -> []) ] ]

let%process eth_tx = [ transmit ]
let%process eth_rx = [ receive_frames ]
