(* USB PD BMC PHY + GoodCRC, in the extended language (lang-ext F1-F3).
   The protocol, its sections and timing values: see usb_pd.ml (USB PD
   Revision 3.1 V1.8, chapters 5 and 6). What changes here:
   - Coding.biphase_mark: the line is BMC at 200 cycles a bit; no NRZI
     half-bit cells, no decode of cell words in steps;
   - tables (let%table) for 4b5b encode and decode;
   - send ~at:(window (us 25) (us 195)) from [previous] (the EOP receive):
     tInterFrameGap and tTransmit for the GoodCRC answer, checked by the
     build instead of a hold;
   - peek: the message stays in the FIFO until its GoodCRC, so the chip
     retries nRetryCount (2) times itself (6.7.1.3), within tRetry.
   Not changed: the CRC-32 is over the 4b data, which no line item sees
   (the line's data bits are the 5b symbols), so crc_acc/feed cannot do
   it; it stays per nibble in steps. Coding.cells lines take no ~resync:
   the reader's grid is fixed, so a +-10 % partner is not followed (see
   the bench). *)
open Protodsl.Proto

let bit = 200 (* 300 kbit/s, Table 5.19 *)
let enc_l = [ 0x1E; 0x09; 0x14; 0x15; 0x0A; 0x0B; 0x0E; 0x0F; 0x12; 0x13; 0x16; 0x17; 0x1A; 0x1B; 0x1C; 0x1D ] (* Table 5.1 *)
let enc = enc_l
let sync1 = 0x18 and sync2 = 0x11 and eop = 0x0D
let dec_l = List.init 32 (fun s -> match List.find_index (( = ) s) enc_l with Some n -> n | None -> 0x10)

let%table enc_t = table ~width:5 enc_l
let%table dec_t = table ~width:5 dec_l

let cst w l = of_int ~width:w l
let sym_word l = List.fold_left (fun (a, k) s -> (a lor (s lsl (5 * k)), k + 1)) (0, 0) l |> fst

(* 5.8.1: 64 bits 0,1,0,1,.. (first bit in bit 0) *)
let preamble = concat_lsb (List.init 4 (fun _ -> cst 16 0xAAAA))
let sop = cst 20 (sym_word [ sync1; sync1; sync1; sync2 ])

(* hunt: the preamble's last bit (1), then Sync-1 three times: 16 bits *)
let hunt_c = cst 16 (1 lor (sym_word [ sync1; sync1; sync1 ] lsl 1))

let%pin cc = inout
let pd = line ~tx:cc ~rx:cc ~bit_order:Lsb_first ~coding:Coding.biphase_mark (Timing.period (cycles bit))

let%from_host tx_hdr = bits 16
let%from_host tx_data = bits 16 ~depth:14
let%to_host tx_status = bits 8
let%to_host rx_data = bits 8 ~depth:40
let%to_host rx_status = bits 16
let%param goodcrc_hdr = bits 16

type rx_code = Received | Duplicate | Crc_bad | Symbol_bad | Too_long

let%var s5 = bits 5 and d = bits 5 and lo = bits 4 and have_lo = bits 1
let%var crc = bits 32 and f = bits 1 and n = bits 8 and hdr = bits 16
let%var w = bits 16 and k = bits 4 and words = bits 4 and wi = bits 4 and nib = bits 4 and gc = bits 1
let%var awaiting = bits 1 and tx_id = bits 3 and rid = bits 3 and last_rid = bits 3 and seen = bits 1 and tries = bits 2

let residue = 0xDEBB20E3
let crc_bit b = seq [ f := b ^: lsb crc; crc := gnd @: crc.:[31, 1]; branch f [ crc := crc ^: cst 32 0xEDB88320 ] ]
let crc_nibble x = seq (List.init 4 (fun i -> crc_bit x.:[i, i]))

let rx_report code =
  push rx_status (concat_msb [ of_int ~width:3 (match code with Received -> 0 | Duplicate -> 1 | Crc_bad -> 2 | Symbol_bad -> 3 | Too_long -> 4); zero 2; hdr.:[11, 9]; n ])

let tx_report sent = push tx_status (concat_msb [ (if sent then zero 2 else of_int ~width:2 1); zero 3; tx_id ])

type st = Idle | Pick | Rx_start | Sym | Bad_sym | Eop | Bad | Ack | Tx | Tx_pre | Tx_nib | Tx_crc | Tx_cnib | Tx_eop | Timeout | Drop

let t_receive = us 1000
let%anchor eop_end = anchor

let encode_send x = seq [ nib := x; s5 := enc_t.%(nib); send pd [ field s5 ] ]

let phy = function
  | Idle -> [ branch awaiting [ wait (falls cc) ] ~else_:[ wait (falls cc |: has_data tx_hdr) ]; goto Pick ]
  | Pick -> [ branch (is cc low) [ goto Rx_start ] ~else_:[ tries := zero 2; goto Tx ] ]
  | Rx_start ->
      [ n := zero 8;
        crc := ones 32;
        have_lo := gnd;
        hdr := zero 16;
        receive pd ~hunt:hunt_c ~within:(of_int ~width:9 120) ~else_:[ goto Bad ] [ expect (cst 5 sync2) ~else_:[ goto Bad ] ];
        goto Sym ]
  | Sym ->
      [ receive pd [ field s5 ];
        branch (s5 ==:. eop) [ goto Eop ];
        d := dec_t.%(s5);
        branch (msb d) [ goto Bad_sym ];
        crc_nibble d;
        branch have_lo
          [ push rx_data (d.:[3, 0] @: lo);
            branch (n <:. 2) [ hdr := (d.:[3, 0] @: lo) @: hdr.:[15, 8] ];
            n := n +:. 1;
            branch (n >:. 34) [ rx_report Too_long; goto Bad ] ]
          ~else_:[ lo := d.:[3, 0] ];
        have_lo := ~:have_lo;
        goto Sym ]
  | Bad_sym -> [ rx_report Symbol_bad; goto Bad ]
  | Eop ->
      [ branch (have_lo |: (crc <>:. residue)) [ rx_report Crc_bad; goto Idle ];
        rid := hdr.:[11, 9];
        branch ((hdr.:[4, 0] ==:. 1) &: (hdr.:[14, 12] ==:. 0))
          [ branch (awaiting &: (rid ==: tx_id)) [ awaiting := gnd; goto Drop ]; goto Idle ];
        goto Ack ]
  | Ack (* the GoodCRC: tInterFrameGap .. tTransmit after the EOP. A send
           right after the receive (only a run between) would continue its
           grid, so a 1-cycle hold marks the anchor (the EOP's end plus
           the run that checked it) and breaks the grid. *) ->
      [ hold ~mark:eop_end (cycles 1);
        w := goodcrc_hdr.:[15, 12] @: rid @: goodcrc_hdr.:[8, 0];
        words := of_int ~width:4 1;
        gc := vdd;
        crc := ones 32;
        k := of_int ~width:4 4;
        send pd ~from:eop_end ~at:(window (us 25) (us 195)) [ reserved preamble; reserved sop ];
        goto Tx_nib ]
  | Bad -> [ wait (stable (is cc high) ~for_:(us 12)); goto Idle ]
  | Tx ->
      [ peek tx_hdr ~into:w;
        w := w.:[15, 12] @: tx_id @: w.:[8, 0];
        words := (w.:[14, 12] @: gnd) +:. 1;
        wi := zero 4;
        gc := gnd;
        goto Tx_pre ]
  | Tx_pre -> [ crc := ones 32; k := of_int ~width:4 4; send pd [ reserved preamble; reserved sop ]; goto Tx_nib ]
  | Tx_nib ->
      [ crc_nibble w.:[3, 0];
        encode_send w.:[3, 0];
        w := zero 4 @: w.:[15, 4];
        k := k -:. 1;
        branch (k ==:. 0)
          [ words := words -:. 1;
            branch (words ==:. 0) [ goto Tx_crc ];
            peek tx_data ~at:wi ~into:w;
            wi := wi +:. 1;
            k := of_int ~width:4 4 ];
        goto Tx_nib ]
  | Tx_crc -> [ crc := ~:crc; k := of_int ~width:4 8; goto Tx_cnib ]
  | Tx_cnib -> [ encode_send crc.:[3, 0]; crc := zero 4 @: crc.:[31, 4]; k := k -:. 1; branch (k <>:. 0) [ goto Tx_cnib ]; goto Tx_eop ]
  | Tx_eop ->
      [ s5 := cst 5 eop;
        send pd [ field s5 ];
        drive cc low;
        hold (cycles 90) (* tHoldLowBMC *);
        drive cc released;
        branch gc
          [ branch (seen &: (rid ==: last_rid)) [ rx_report Duplicate ] ~else_:[ rx_report Received; last_rid := rid; seen := vdd ]; goto Idle ];
        awaiting := vdd;
        goto Idle ]
  | Timeout (* CRCReceiveTimer: retry, nRetryCount = 2 (6.7.1.3) *) ->
      [ awaiting := gnd; branch (tries ==:. 2) [ goto Drop ]; tries := tries +:. 1; goto Tx ]
  | Drop (* sent (GoodCRC) or given up: remove the message *) ->
      [ pop tx_hdr ~into:w;
        words := w.:[14, 12] @: gnd;
        loop ~index:wi words [ pop tx_data ~into:w ];
        branch (tries ==:. 2) [ tx_report false ] ~else_:[ tx_report true; tx_id := tx_id +:. 1 ];
        tries := zero 2;
        goto Idle ]

let%transaction serve = [ awaiting := gnd; machine Idle ~on:[ (stable awaiting ~for_:t_receive, Timeout) ] phy ]
let%process pd_phy = [ serve ]
let%program usb_pd_board = chip ~engines:Chip.[ full ] [ place pd_phy [ cc => uio 0 ] ]
let programs = [ ("usb_pd_board", usb_pd_board) ]
