(* Held-out set 1: FlexRay, channel A, 10 Mbit/s (6 cycles a bit)
   (docs/studies/heldout-1-src/flexray.ml, its spec notes) in the core.
   Host names: tx params hdr (40 bits) words symbols, FIFOs tx_payload
   tx_symbols, pins txd txen, transactions send_frame /
   send_frame_hostcoded; rx FIFOs rx_payload rx_frames (26 bits)
   rx_headers, pin rxd, transaction receive_frames.

   TX: each byte one 10-bit word, its BSS (1, 0) then the byte MSB first;
   TSS (9 low) + FSS one 10-bit word, FES (0, 1) a 2-bit one: the frame is
   FlexRay's bit for bit (the old chars framing's extra stop 1 is gone).
   The frame CRC-24 on chip (Crc, a register pair, state at the top), the
   header CRC the host's (spec 4.5.2). TxEN low At the frame's first
   cycle, high once the FES word's result (a read of TxD: its end) is
   taken. The FIFOs are 64 / 128 words (the data SRAM's 1024: the old
   127 / 262 do not fit), so a long frame needs the host to keep up.
   RX: TSS's fall, then 10-bit read words back to back from the first
   BSS's fall (start_on), each re-timed at every fall (resync: the BSS
   edge, FlexRay's bit synchronisation): BSS low, the byte, the next BSS
   high (the last byte's word 11 bits: FES low, high). The
   frame CRC is checked on chip (the residue over the frame and its CRC
   is 0); the header CRC pushed for the host, as the old one. *)
open Jscore
open Core
open Lib

let p = 6

let flexray_tx () =
  let txd = pin "txd" and txen = pin "txen" in
  proc "flexray_tx" [ (txd, `Out); (txen, `Out) ] (fun () ->
      let hdr = param "hdr" 16 and hdr1 = param (Host.name "hdr" 1) 16 and hdr2 = param (Host.name "hdr" 2) 8 in
      let words = param "words" 7 and symbols = param "symbols" 9 in
      let payload = chan ~to_host:false ~depth:64 "tx_payload" and syms = chan ~to_host:false ~depth:128 "tx_symbols" in
      let crl = var "crl" 16 and crh = var "crh" 16 and x = var "x" 16 and n = var "n" 9 and t = var "t" 16 in
      let spec = { width = 24; poly = 0x5D6DCB; lsb = false } in
      let fr = coder ~idle:High ~msb:true (rate (K (p / 2)) (K (p - (p / 2)))) in
      let put ?(last = false) v k = Put (txd, tx_word ~last v k, None) in
      let byte e = [ Crc (crl, Some crh, spec, e, 8); put (Op (Or, e, K 0x200)) 10 ] in
      let start = [ Config (txd, fr); Config (txen, Lib_clocked.seg_pin ~idle:High ()); Stamp t; Set (t, Op (Add, R t, K 64)); Put (txen, Seg { level = `Low; len = K 0 }, Some t); Put (txd, tx_word (K 0x001) 10, Some t) ] in
      (* FES, read too (its result is the frame's end: the read value is
         not used), then TxEN high *)
      let fin = [ Put (txd, Lib_clocked.xfer_word ~last:true (K 0b01) 2, None); Get (txd, x, 2); Put (txen, Seg { level = `High; len = K 0 }, None) ] in
      [ { tr_name = "send_frame";
          blocks =
            [ { name = "f:go";
                body =
                  start @ [ Set (crh, K 0xFEDC); Set (crl, K 0xBA00) ]
                  @ byte (R hdr2) @ byte (Ext (R hdr1, 8, 8)) @ byte (Ext (R hdr1, 0, 8)) @ byte (Ext (R hdr, 8, 8)) @ byte (Ext (R hdr, 0, 8))
                  @ [ Set (n, R words); If (Op (Eq, R n, K 0), [ Goto "f:crc" ], []) ] };
              { name = "f:pay"; body = (Pop (payload, x) :: byte (Ext (R x, 8, 8))) @ byte (Ext (R x, 0, 8)) @ [ Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 0), [ Goto "f:pay" ], []) ] };
              { name = "f:crc"; body = [ Set (x, R crh) ] @ [ put (Op (Or, Ext (R x, 8, 8), K 0x200)) 10; put (Op (Or, Ext (R x, 0, 8), K 0x200)) 10; put (Op (Or, Ext (R crl, 8, 8), K 0x200)) 10 ] @ fin } ] };
        { tr_name = "send_frame_hostcoded";
          blocks =
            [ { name = "h:go"; body = start @ [ Set (n, R symbols); If (Op (Eq, R n, K 0), [ Goto "h:end" ], []) ] };
              { name = "h:sym"; body = [ Pop (syms, x); put (R x) 10; Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 0), [ Goto "h:sym" ], []) ] };
              { name = "h:end"; body = fin } ] } ])

let flexray_rx () =
  let rxd = pin "rxd" in
  proc "flexray_rx" [ (rxd, `In) ] (fun () ->
      let payload = chan ~to_host:true ~depth:64 "rx_payload" and frames = chan ~to_host:true "rx_frames" and headers = chan ~to_host:true "rx_headers" in
      let w = var "w" 11 and x = var "x" 8 and prev = var "prev" 8 and k = var "k" 9 and total = var "total" 9 in
      let crl = var "crl" 16 and crh = var "crh" 16 and fes = var "fes" 1 in
      let hb = table "hb" (Array.make 5 0) in
      let spec = { width = 24; poly = 0x5D6DCB; lsb = false } in
      let idle = stable_for (is_high rxd) (11 * p) and tss = falls rxd in
      let fr = coder ~msb:true ~start_on:Fall ~resync:Fall (rate (K (p / 2)) (K (p - (p / 2)))) in
      let rd ?last n = Put (rxd, rx_word ?last n, None) in
      let h i = Idx (hb, K i) in
      [ { tr_name = "receive_frames";
          blocks =
            [ { name = "init"; body = [ Config (rxd, fr) ] };
              { name = "Idle"; body = [ Lib_misc.after_reset; Wait ([ (Level idle, None) ], None) ] @ wait_edge tss @ [ rd 10; rd 10; Set (k, K 0); Set (total, K 8); Set (crh, K 0xFEDC); Set (crl, K 0xBA00) ] };
              { name = "Byte";
                body =
                  [ Get (rxd, w, 10); Set (x, Ext (R w, 1, 8)); Crc (crl, Some crh, spec, R x, 8);
                    If (Op (Ltu, R k, K 5),
                      [ Store (hb, R k, R x); If (Op (Eq, R k, K 2), [ Set (total, Op (Add, Op (Shl, Ext (R x, 1, 7), K 1), K 8)) ], []) ],
                      [ If (Op (Ltu, R k, Op (Sub, R total, K 3)), [ If (Ext (R k, 0, 1), [ Set (prev, R x) ], [ Push (payload, Op (Or, Op (Shl, R prev, K 8), R x)) ]) ], []) ]);
                    Set (k, Op (Add, R k, K 1));
                    If (Op (Ltu, Op (Add, R k, K 2), R total), [ rd 10; Goto "Byte" ], []);
                    If (Op (Eq, Op (Add, R k, K 2), R total), [ rd ~last:true 11; Goto "Byte" ], []);
                    Goto "Last" ] };
              (* the last byte's word: 11 bits, FES (0, 1) its last two *)
              { name = "Last"; body = [ Get (rxd, w, 11); Set (x, Ext (R w, 2, 8)); Crc (crl, Some crh, spec, R x, 8) ] };
              { name = "Report";
                body =
                  [ (* FES: the last word's 10th bit low, then high *)
                    Set (fes, Op (Eq, Ext (R w, 0, 2), K 1));
                    Push (headers, Op (Or, Op (Shl, h 0, K 8), h 1));
                    (* crc ok, FES ok, hcrc (11), cycle (6), length (7) *)
                    Push (frames, Op (Or, Op (Or, Op (Shl, Ext (h 4, 0, 6), K 7), Ext (h 2, 1, 7)), Op (Or, Op (Shl, Ext (h 4, 6, 2), K 13), Op (Shl, Ext (h 3, 0, 1), K 15))));
                    Push (frames, Op (Or, Op (Or, Op (Shl, Ext (h 2, 0, 1), K 7), Ext (h 3, 1, 7)), Op (Or, Op (Shl, R fes, K 8), Op (Shl, Op (Eq, Op (Or, R crh, R crl), K 0), K 9))));
                    Goto "Idle" ] } ] } ])

let all = [ ("flexray_tx", flexray_tx, []); ("flexray_rx", flexray_rx, []) ]
