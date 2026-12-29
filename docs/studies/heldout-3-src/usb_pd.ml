(* USB Power Delivery, BMC physical layer and the GoodCRC part of the
   protocol layer (USB PD Revision 3.1 V1.8, chapters 5 and 6; section and
   table numbers below are that document's).

   Bits (5.8.1, Table 5.19 BMC): 300 kbit/s nominal (fBitRate 270..330
   kbit/s, tUnitInterval 3.03..3.70 us). Biphase mark: every bit starts
   with a transition, a 1 has another in its middle. 300 kbit/s = 200
   cycles a bit at 60 MHz.
   Symbols (5.3, Table 5.1 4b5b): each 4-bit nibble goes as 5 bits, bit 0
   first (5.5: data least significant bit first, low nibble first).
   K-codes: Sync-1 11000, Sync-2 10001, RST-1 00111, RST-2 11001, EOP
   01101, Sync-3 00110 (Table 5.1, as written with bit 4 on the left; the
   values below are those numbers, sent bit 0 first).
   Packet (5.6, Figure 5.1): preamble (5.8.1: 64 bits alternating, starting
   with 0, ending with 1), SOP ordered set (5.4.1.1, Table 5.5: Sync-1,
   Sync-1, Sync-1, Sync-2), message header (16 bits, 6.2.1.1), data objects
   (32 bits each, Number of Data Objects in header bits 14..12), CRC (5.6.2:
   CRC-32, poly 04C11DB7, init FFFFFFFF, over header and data, the
   complement sent, least significant bit first, i.e. the reflected
   Ethernet CRC), EOP.
   End (5.8.1): after the last bit of the EOP the transmitter drives low
   for tHoldLowBMC (Table 5.19: 1 us min) and then releases (tEndDriveBMC
   23 us max).
   GoodCRC (6.2.1.1, 6.7.1): the receiver of a message with a good CRC
   answers a GoodCRC control message (type 00001, no data objects) with the
   received MessageID (header bits 11..9) within tTransmit (Table 6.68:
   195 us, from the end of the EOP to the start of the GoodCRC preamble),
   not before tInterFrameGap (Table 5.19: 25 us). The sender waits
   tReceive (Table 6.68: 0.9..1.1 ms) for it (CRCReceiveTimer, 6.6.1) and
   retries nRetryCount times (6.7.1.3; 2 in PD 3.x). A message with the
   stored MessageID is a retry: answered, then dropped (6.7.1.2).

   WORKAROUND (no biphase-mark coding): the line runs at half-bit cells
   (100 cycles) with NRZI (a 0 cell changes the level): a BMC bit b is the
   cells [0; not b]. A 5-bit symbol is a 10-cell word; the 4b5b tables give
   cell words directly. The receiver gets the 10 cells, checks that every
   even cell is a change (a bit's first half), and takes the odd ones.
   Partner clock tolerance (+-10 %): the cell grid resyncs on falling
   edges (Timing.period ~resync, the CAN rule: an edge after a high read).

   The CRC is worked out in steps, one nibble at a time (no crc over
   decoded 4b data: [crc] sees line bits, here 5b cells).

   One process: the CC wire is one pin (half duplex). *)
open Protodsl.Proto

let cell = try int_of_string (Sys.getenv "USB_PD_CELL") with Not_found -> 100 (* half a bit: 300 kbit/s *)

(* ---------------- Tables ---------------- *)

let enc = [ 0x1E; 0x09; 0x14; 0x15; 0x0A; 0x0B; 0x0E; 0x0F; 0x12; 0x13; 0x16; 0x17; 0x1A; 0x1B; 0x1C; 0x1D ] (* Table 5.1 *)
let sync1 = 0x18 and sync2 = 0x11 and eop = 0x0D

(* the cell word of a 5b symbol, wire order from bit 0: cells (0, not b) *)
let cells_of s = List.fold_left (fun a k -> if (s lsr k) land 1 = 0 then a lor (1 lsl ((2 * k) + 1)) else a) 0 [ 0; 1; 2; 3; 4 ]

(* 5b -> 4b, bit 4: not a data symbol *)
let dec = List.init 32 (fun s -> match List.find_index (( = ) s) enc with Some n -> n | None -> 0x10)

(* wire cells as a constant, first cell in bit 0 *)
let cst w l = of_int ~width:w l
let preamble = concat_lsb (List.init 8 (fun _ -> cst 16 0x2222)) (* bits 0,1,0,1..: cells 01 00 01 00 *)
let sop = concat_lsb (List.map (fun s -> cst 10 (cells_of s)) [ sync1; sync1; sync1; sync2 ])

(* Hunt: the last preamble bit (cells 00), Sync-1, the first 2 bits of the
   next Sync-1: 16 cells that the preamble's 0100 pattern never makes. The
   rest of the SOP (26 cells) is then checked. *)
let sop_cells = List.concat_map (fun s -> List.init 10 (fun i -> (cells_of s lsr i) land 1)) [ sync1; sync1; sync1; sync2 ]
let pattern = [ 0; 0 ] @ List.filteri (fun i _ -> i < 14) sop_cells
let rest = List.filteri (fun i _ -> i >= 14) sop_cells
let word l = List.fold_left (fun (a, k) b -> (a lor (b lsl k), k + 1)) (0, 0) l |> fst
let hunt_c = cst 16 (word pattern)
let rest_c = cst 26 (word rest)

(* ---------------- Lines ---------------- *)

let%pin cc = inout

(* receive: half-bit cells, NRZI, resync on falls of at most 40 cycles a
   cell (a 10 % slow or fast partner drifts 10 cycles a cell; BMC has a
   fall at least every 2 bits) *)
let rx_line = line ~tx:cc ~rx:cc ~bit_order:Lsb_first ~coding:Nrzi (Timing.period ~resync:(cycles 40) (cycles cell))

(* send: the same cells. WORKAROUND: ~sample at 2 cycles: our own bits are
   not read back, and the work before a cell word may start once the bit
   before is "read", so this leaves a whole cell for it. *)
let tx_sample = try int_of_string (Sys.getenv "USB_PD_TX_SAMPLE") with Not_found -> 2
let tx_line = line ~tx:cc ~bit_order:Lsb_first ~coding:Nrzi (Timing.period ~sample:(cycles tx_sample) (cycles cell))

(* ---------------- Host interface ---------------- *)

(* To send: data objects as 16-bit halves (low first) into tx_data, then
   the header into tx_hdr (its MessageID field is filled in here). *)
let%from_host tx_hdr = bits 16
let%from_host tx_data = bits 16 ~depth:14
let%to_host tx_status = bits 8 (* code(2) @ zero 3 @ MessageID(3) *)

(* Received: every byte (header, data objects, the 4 CRC bytes) as it is
   decoded, then a status word. *)
let%to_host rx_data = bits 8 ~depth:40
let%to_host rx_status = bits 16 (* code(3) @ zero 2 @ MessageID(3) @ bytes(8) *)

(* GoodCRC header without its MessageID: type 00001, our roles and spec
   revision (6.2.1.1) *)
let%param goodcrc_hdr = bits 16

type tx_code = Sent | No_goodcrc
type rx_code = Received | Duplicate | Crc_bad | Symbol_bad | Too_long

(* ---------------- State ---------------- *)

let%var c = bits 10 and cp = bits 2 and pn = bits 4 and pv = bits 1 and s5 = bits 5 and d = bits 5 and lo = bits 4 and have_lo = bits 1
let%var crc = bits 32 and f = bits 1 and n = bits 8 and hdr = bits 16
let%var w = bits 16 and k = bits 4 and words = bits 4 and nib = bits 4 and gc = bits 1
let%var awaiting = bits 1 and tx_id = bits 3 and rid = bits 3 and last_rid = bits 3 and seen = bits 1

let residue = 0xDEBB20E3 (* the reflected CRC-32 register after a good message and its CRC *)

(* reflected CRC-32, one data bit (LSB first) *)
let crc_bit b = seq [ f := b ^: lsb crc; crc := gnd @: crc.:[31, 1]; branch f [ crc := crc ^: cst 32 0xEDB88320 ] ]
let crc_nibble x = seq (List.init 4 (fun i -> crc_bit x.:[i, i]))

let%var data_id = bits 3
let rx_report code = push rx_status (concat_msb [ of_int ~width:3 (match code with Received -> 0 | Duplicate -> 1 | Crc_bad -> 2 | Symbol_bad -> 3 | Too_long -> 4); zero 2; hdr.:[11, 9]; n ])
let tx_report code = push tx_status (concat_msb [ (match code with Sent -> zero 2 | No_goodcrc -> of_int ~width:2 1); zero 3; tx_id ])

type st = Idle | Pick | Rx_start | Sym | Bad_sym | Eop | Bad | Ack | Tx | Tx_pre | Tx_nib | Tx_crc | Tx_cnib | Tx_eop | Timeout

(* tReceive: 1 ms from the end of our EOP *)
let t_receive = us 1000

let phy = function
  | Idle -> [ branch awaiting [ wait (falls cc) ] ~else_:[ wait (falls cc |: has_data tx_hdr) ]; goto Pick ]
  | Pick -> [ branch (is cc low) [ goto Rx_start ] ~else_:[ goto Tx ] ]
  (* ---- receive ---- *)
  | Rx_start ->
      [ n := zero 8;
        crc := ones 32;
        have_lo := gnd;
        pv := gnd;
        hdr := zero 16;
        receive rx_line ~hunt:hunt_c ~within:(of_int ~width:9 300) ~else_:[ goto Bad ] [ expect rest_c ~else_:[ goto Bad ] ];
        goto Sym ]
  | Sym ->
      (* One receive per BMC bit (2 cells), so the symbol's work spreads
         over 5 gaps of a cell each (60 cycles at the shortest resynced
         cell): the previous nibble's CRC in the first two, its byte in
         the third, this symbol's decode in the last. *)
      let take = seq [ branch (lsb cp) [ goto Bad_sym ] (* no transition at the bit's start *); s5 := ~:(msb cp) @: s5.:[4, 1] ] in
      [ receive rx_line [ field cp ];
        take;
        branch pv [ crc_bit pn.:[0, 0]; crc_bit pn.:[1, 1] ];
        receive rx_line [ field cp ];
        take;
        branch pv [ crc_bit pn.:[2, 2]; crc_bit pn.:[3, 3] ];
        receive rx_line [ field cp ];
        take;
        branch pv
          [ branch have_lo
              [ push rx_data (pn @: lo);
                branch (n <:. 2) [ hdr := (pn @: lo) @: hdr.:[15, 8] ];
                n := n +:. 1 ]
              ~else_:[ lo := pn ];
            have_lo := ~:have_lo ];
        receive rx_line [ field cp ];
        take;
        branch (n >:. 34) [ rx_report Too_long; goto Bad ];
        receive rx_line [ field cp ];
        take;
        branch (s5 ==:. eop) [ goto Eop ];
        branch (msb s5) [ d := mux (lsbs s5) (List.map (cst 5) (List.filteri (fun i _ -> i >= 16) dec)) ]
          ~else_:[ d := mux (lsbs s5) (List.map (cst 5) (List.filteri (fun i _ -> i < 16) dec)) ];
        branch (msb d) [ goto Bad_sym ];
        pn := lsbs d;
        pv := vdd;
        goto Sym ]
  | Bad_sym -> [ rx_report Symbol_bad; goto Bad ]
  | Eop ->
      [ branch (have_lo |: (crc <>:. residue)) [ rx_report Crc_bad; goto Idle ];
        rid := hdr.:[11, 9];
        branch ((hdr.:[4, 0] ==:. 1) &: (hdr.:[14, 12] ==:. 0))
          [ (* a GoodCRC *)
            branch (awaiting &: (rid ==: tx_id)) [ awaiting := gnd; tx_report Sent; tx_id := tx_id +:. 1 ];
            goto Idle ];
        goto Ack ]
  | Ack ->
      [ hold (us 28) (* tInterFrameGap 25 us, counted from our EOP read to the partner's release; some margin *);
        w := goodcrc_hdr.:[15, 12] @: rid @: goodcrc_hdr.:[8, 0];
        words := of_int ~width:4 1;
        gc := vdd;
        goto Tx_pre ]
  | Bad -> [ wait (stable (is cc high) ~for_:(us 12)) (* tTransitionWindow: the line idle *); goto Idle ]
  (* ---- send ---- *)
  | Tx ->
      [ pop tx_hdr ~into:w;
        w := w.:[15, 12] @: tx_id @: w.:[8, 0];
        words := (w.:[14, 12] @: gnd) +:. 1;
        gc := gnd;
        goto Tx_pre ]
  | Tx_pre -> [ crc := ones 32; k := of_int ~width:4 4; send tx_line [ reserved preamble; reserved sop ]; goto Tx_nib ]
  | Tx_nib ->
      [ nib := w.:[3, 0];
        w := zero 4 @: w.:[15, 4];
        crc_nibble nib;
        c := mux nib (List.map (fun s -> cst 10 (cells_of s)) enc);
        send tx_line [ field c ];
        k := k -:. 1;
        branch (k ==:. 0)
          [ words := words -:. 1;
            branch (words ==:. 0) [ goto Tx_crc ];
            pop tx_data ~into:w;
            k := of_int ~width:4 4 ];
        goto Tx_nib ]
  | Tx_crc -> [ crc := ~:crc; k := of_int ~width:4 8; goto Tx_cnib ]
  | Tx_cnib ->
      [ nib := crc.:[3, 0];
        crc := zero 4 @: crc.:[31, 4];
        c := mux nib (List.map (fun s -> cst 10 (cells_of s)) enc);
        send tx_line [ field c ];
        k := k -:. 1;
        branch (k <>:. 0) [ goto Tx_cnib ];
        goto Tx_eop ]
  | Tx_eop ->
      [ send tx_line [ reserved (cst 10 (cells_of eop)) ];
        drive cc low (* lands as the EOP's last cell ends *);
        hold (cycles 90) (* tHoldLowBMC >= 1 us *);
        drive cc released;
        branch gc [ (* the GoodCRC we answered with; then report what we got *)
                    branch (seen &: (rid ==: last_rid)) [ rx_report Duplicate ] ~else_:[ rx_report Received; last_rid := rid; seen := vdd ];
                    goto Idle ];
        awaiting := vdd (* CRCReceiveTimer *);
        goto Idle ]
  | Timeout -> [ awaiting := gnd; tx_report No_goodcrc (* GAP: no retry from the chip, see results *); goto Idle ]

let%transaction serve = [ awaiting := gnd; machine Idle ~on:[ (stable awaiting ~for_:t_receive, Timeout) ] phy ]

let%process pd_phy = [ serve ]

let%program usb_pd_board = chip ~engines:Chip.[ full ] [ place pd_phy [ cc => uio 0 ] ]

let programs = [ ("usb_pd_board", usb_pd_board) ]
