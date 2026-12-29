(* BACnet MS/TP master node (ANSI/ASHRAE 135, clause 9 "Data link/physical
   layers: master-slave/token-passing (MS/TP) LAN", and Annex G CRC).

   SPEC CAVEAT: Standard 135 was not at hand; the values below are from
   memory of it, marked [135 (mem) <clause>].

   - Physical [135 (mem) 9.2]: EIA-485, half duplex; 9.6 to 115.2 kbaud,
     here 76.8 kbaud: 781.25 cycles a bit, written 781 (+0.03 %). 8 data
     bits LSB first, no parity, 1 stop bit. Here tx on uo 0, driver
     enable on uo 1 ([line ~de]), rx on ui 0.
   - Frame [135 (mem) 9.3]: preamble 0x55 0xFF, frame type, destination,
     source, length (2 octets, high first), header CRC, then if length >
     0 the data and the data CRC (2 octets, low first). Types: 0 Token,
     1 Poll For Master, 2 Reply To Poll For Master, 3 Test_Request,
     4 Test_Response, 5 BACnet Data Expecting Reply, 6 BACnet Data Not
     Expecting Reply, 7 Reply Postponed. 0xFF is the broadcast address.
   - CRCs [135 (mem) Annex G.1, G.2]: header CRC-8 x^8 + x^7 + 1, data
     CRC-16 x^16 + x^12 + x^5 + 1 (CCITT), both on the octets LSB first,
     preset to all 1s, sent as the ones' complement. On the wire bit
     order these are the [crc] item with [~poly:0x81 ~init:0xFF
     ~xor_out:0xFF] and [~poly:0x1021 ~init:0xFFFF ~xor_out:0xFFFF] (the
     bench checks them against Annex G's octet algorithms).
   - Timing [135 (mem) 9.5.3, Table 9-x "timing parameters"]:
     T_turnaround 40 bit times (a node waits that long after the last
     stop bit it received before driving); T_usage_delay 15 ms (the most
     a node may wait after receiving the token or a PFM before it
     transmits); T_usage_timeout 20 ms (the least a node waits for the
     token's or PFM's recipient to start using it, here exactly 20 ms);
     T_reply_delay 250 ms (the most a node may take to answer a Data
     Expecting Reply or PFM); T_no_token 500 ms; T_slot 10 ms (NO_TOKEN:
     a node generates the token after T_no_token + T_slot x TS of
     silence). N_poll 50, N_retry_token 1, N_max_info_frames 1 here.
   - Master node state machine [135 (mem) 9.5.6]: IDLE, USE_TOKEN,
     DONE_WITH_TOKEN, PASS_TOKEN, NO_TOKEN, POLL_FOR_MASTER, ANSWER (a
     Reply To Poll For Master). Written: token use (one Data Not
     Expecting Reply frame from the host per token), N_poll polling of
     the next address (PS) every 50 tokens, the PASS_TOKEN retry and the
     successor search, NO_TOKEN, sole master. Not written (simplified):
     Data Expecting Reply / WAIT_FOR_REPLY / Reply Postponed (received
     ones go to the host; the node sends only DNER), Test_Request, the
     T_frame_abort inter-octet timeout (a chars receive has none: gap),
     the optional 0xFF pad.

   Max_Master is the param [max_master] (the BACnet object property,
   default 127), so a bench can use a small one. *)
open Protodsl.Proto

let bit = 781 (* 76.8 kbaud [135 (mem) 9.2] *)
let ms n = cycles (n * 60_000)
(* 40 bit times from the last stop bit's end; the anchor (a receive's
   end) is at that stop bit's read, half a bit earlier *)
let t_turnaround = cycles ((40 * bit) + (bit / 2) + 1)
let t_usage_delay = ms 15
let t_usage_timeout = ms 20
let t_reply_delay = ms 250
let t_no_token = ms 500
let n_poll = 50
let n_retry_token = 1

let%pin tx = output
let%pin de = output
let%pin rx = input
let bus = line ~tx ~rx ~de ~bit_order:Lsb_first (Timing.period (cycles bit))

let%param ts = bits 7 (* This Station *)
let%param max_master = bits 7
let%param slot_wait = bits 27 (* T_slot x TS, in cycles (the host works it out) *)

(* the host's frames to send (Data Not Expecting Reply): destination,
   length high, length low, then the data octets *)
let%from_host tx_q = bits 8 ~depth:64
(* received data frames for us or broadcast: their data octets, then
   rx_hdr: data CRC ok @ type (3) @ source @ length low *)
let%to_host rx_data = bits 8 ~depth:64
let%to_host rx_hdr = bits 20 ~depth:8
(* events for the bench / host: 1 token got, 2 token passed, 3 PFM sent,
   4 RPFM sent, 5 data frame sent, 6 sole master, 7 no token: generating *)
let%to_host events = bits 3 ~depth:16

let%var ft = bits 8 and da = bits 8 and sa = bits 8 and lh = bits 8 and ll = bits 8 and hok = bits 1 and dok = bits 1
let%var tft = bits 8 and tda = bits 8 and tlh = bits 8 and tll = bits 8 and tlen = bits 16
let%var ns = bits 7 and ps = bits 7 and tc = bits 6 and rc = bits 2 and sole = bits 1

let b8 n = of_int ~width:8 n
let ev n = push events (of_int ~width:3 n)
let for_me = (da ==: (gnd @: ts)) |: (da ==:. 0xFF)
let next a = mux2 (a ==: max_master) (zero 7) (a +:. 1)

(* the octets [len] (lh @ ll, at most 511) counts, as streams of 2^k *)
let data_streams =
  List.map (fun k -> branch ll.:(k) [ stream ~words:(b8 (1 lsl k)) rx_data ]) [ 7; 6; 5; 4; 3; 2; 1; 0 ]
  @ [ branch lh.:(0) [ stream ~words:(of_int ~width:9 256) rx_data ] ]

(* A whole frame: the preamble, the header and its CRC; for us, the data
   and its CRC (others' data is not read: the next receive skips it as
   it hunts for 0x55 0xFF) *)
let frame_items bad =
  [ chars ~stop:1 ~else_:bad
      [ expect (b8 0x55) ~else_:bad;
        expect (b8 0xFF) ~else_:bad;
        crc ~width:8 ~poly:0x81 ~init:0xFF ~xor_out:0xFF ~ok:hok [ field ft; field da; field sa; field lh; field ll ];
        branch (for_me &: ((lh |: ll) <>:. 0))
          [ crc ~width:16 ~poly:0x1021 ~init:0xFFFF ~xor_out:0xFFFF ~ok:dok data_streams ] ] ]

let send_frame () =
  send bus
    [ chars ~stop:1
        [ reserved (b8 0x55);
          reserved (b8 0xFF);
          crc ~width:8 ~poly:0x81 ~init:0xFF ~xor_out:0xFF [ field tft; field tda; field (gnd @: ts); field tlh; field tll ];
          branch (tlen <>:. 0) [ crc ~width:16 ~poly:0x1021 ~init:0xFFFF ~xor_out:0xFFFF [ stream ~words:tlen tx_q ] ] ] ]

let header t d = seq [ tft := b8 t; tda := d; tlh := zero 8; tll := zero 8; tlen := zero 16 ]

(* A watch: a frame, or [t] of silence on the bus (the bus idle since its
   last edge: an [~on] on [stable]). Sets [timed_out] or [bad] (an
   invalid frame start). The direct form, [receive ~from:a ~at:(window 0
   t) ~else_], is refused on the barrel for these windows (an anchor is
   16 bits there, at most 32704 cycles; 20 ms is 1.2 M): see results. *)
type w = Wrx | Wto | Wbad

let%var timed_out = bits 1 and bad = bits 1 and nt = bits 28

let watch t =
  machine ~on:[ (stable (is rx high) ~for_:t, Wto) ] Wrx (function
    | Wrx -> [ timed_out := gnd; bad := gnd; receive bus (frame_items [ bad := vdd; goto Wbad ]) ]
    | Wto -> [ timed_out := vdd; hold (cycles 1) (* the build counts a watch as possibly taking no time *) ]
    | Wbad -> [])

(* a send T_turnaround after the frame before (received or sent): the
   frame's vars are set before the hold, so only the send follows it.
   The window's upper end (T_usage_delay, T_reply_delay) is not stated:
   [send ~from ~at:(window t_turnaround t_reply_delay)] is the direct
   form, refused on the barrel as above; the bench checks it. *)
let send_after_turnaround = seq [ hold t_turnaround; send_frame () ]

(* One watch for IDLE, PASS_TOKEN and POLL_FOR_MASTER (one copy of the
   frame's items: the program SRAM), its silence [wt] and [mode] (0 idle,
   1 the token passed, 2 a PFM sent) set by the state before. *)
let%var wt = bits 28 and mode = bits 2

type st = Watch | Got | Use_token | Done_with_token | Pass_token | Send_token | Poll

let t_usage_timeout_c = 20 * 60_000

let%transaction node =
  [ ns := ts;
    ps := ts;
    tc := of_int ~width:6 n_poll (* poll first [135 (mem) 9.5.6.1 INITIALIZE] *);
    sole := gnd;
    (* NO_TOKEN: T_no_token + T_slot x TS of silence, then this node
       generates the token by polling from TS + 1 *)
    nt := (gnd @: slot_wait) +:. (500 * 60_000);
    wt := nt;
    mode := zero 2;
    machine Watch (function
      | Watch ->
          [ hold (cycles 1) (* a machine step takes no time in the build's loop rule, so the loop needs one *);
            watch (cycles_of wt);
            branch timed_out
              [ branch (mode ==:. 1)
                  [ branch (rc <:. n_retry_token) [ rc := rc +:. 1; goto Send_token ];
                    (* find a new successor from NS + 1 *)
                    ps := next ns;
                    ns := ts;
                    goto Poll ];
                branch (mode ==:. 2)
                  [ branch (ns ==: ts) [ ps := next ps; goto Poll ] (* still looking *);
                    goto Pass_token (* the N_poll poll found nobody: pass on *) ];
                ev 7;
                ps := next ts;
                ns := ts;
                goto Poll ];
            wt := nt;
            branch bad [ mode := zero 2; goto Watch ];
            goto Got ]
      | Got ->
          [ branch (~:hok) [ mode := zero 2; goto Watch ];
            branch (mode ==:. 2)
              [ branch ((ft ==:. 2) &: (sa ==: (gnd @: ps))) [ ns := ps; sole := gnd; goto Pass_token ] ];
            mode := zero 2;
            branch for_me
              [ branch ((ft ==:. 5) |: (ft ==:. 6)) [ push rx_hdr (dok @: ft.:[2, 0] @: sa @: ll) ];
                branch (da ==: (gnd @: ts))
                  [ branch (ft ==:. 0) [ ev 1; sole := gnd; goto Use_token ];
                    branch (ft ==:. 1) [ header 2 sa; send_after_turnaround; ev 4 ] ] ];
            goto Watch ]
      | Use_token ->
          [ branch (has_data tx_q)
              [ pop tx_q ~into:tda;
                pop tx_q ~into:tlh;
                pop tx_q ~into:tll;
                tft := b8 6;
                tlen := tlh @: tll;
                send_after_turnaround;
                ev 5 ];
            goto Done_with_token ]
      | Done_with_token ->
          [ branch (tc <:. n_poll - 1)
              [ tc := tc +:. 1;
                branch sole [ hold (cycles bit) (* a loop takes time *); goto Use_token ] (* sole master: keeps the token *);
                goto Pass_token ];
            tc := zero 6;
            branch (next ps ==: ns) [ goto Pass_token ] (* no gap to poll *);
            ps := next ps;
            goto Poll ]
      | Pass_token -> [ rc := zero 2; goto Send_token ]
      | Send_token ->
          (* the successor must start within T_usage_timeout *)
          [ header 0 (gnd @: ns); send_after_turnaround; ev 2; mode := of_int ~width:2 1; wt := of_int ~width:28 t_usage_timeout_c; goto Watch ]
      | Poll ->
          [ branch (ps ==: ts) [ ev 6; sole := vdd; ns := ts; hold (cycles bit); goto Use_token ] (* round the ring: sole master *);
            header 1 (gnd @: ps);
            send_after_turnaround;
            ev 3;
            mode := of_int ~width:2 2;
            wt := of_int ~width:28 t_usage_timeout_c;
            goto Watch ]) ]

let%process mstp_master = [ node ]

let%program bacnet_board = chip [ place mstp_master [ tx => uo 0; de => uo 1; rx => ui 0 ] ]

let programs = [ ("bacnet_board", bacnet_board) ]
