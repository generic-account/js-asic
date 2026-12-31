(* 10BASE-T in the core: dsl/examples/eth10.ml (benches t_examples.ml
   ethernet, ethernet_collision), with the old host names. 100 ns bits,
   6 cycles: Manchester cells of 3 (Rate 1 2), bit 0 first; package R5
   (the coder bank: Linecoder's eth_tx, eth_rx rows).

   Host: the frame's bytes are packed by the host driver (Host_bytes,
   docs/arch.md section 7 c): its length on tx_length, then its bytes
   two a word on tx_bytes (a 16-word ring; the host pushes as room
   allows). The thread copies the frame into a table (757 words: the
   longest frame) before it sends, so a collision sends it again. The
   receiver pushes a byte a word (rx_bytes, 64 words) and, per frame,
   its status: the length with the FCS, then the code (Ok 0, Short 1,
   Long 2, Bad_fcs 3), the old 18-bit value low word first.

   Carrier: [lost] (no transition for 2 bit times: rd equal to its
   previous level, held), [busy] (activity longer than a link pulse),
   [quiet] (the inter-packet gap): three entries with counters (the
   unit has 4). The receiver's [lost] is the same entry (the image
   shares equal entries).

   Transmit: the preamble (7 x 55, D5) as four words; at the SFD word's
   start a collision so far ([busy] fired since the preamble's Put)
   jams after it (the preamble is finished, 4.2.3.2.4); else an On
   [busy] cuts the frame at once and jams on a fresh grid. The data from
   the table and the FCS (CRC-32, reflected: the register's low / high halves
   inverted), then td high for TP_IDL (a 15-cycle segment) and td_en
   low, the inter-packet gap; after a collision the backoff (4.2.3.2.5)
   as the old board's (its LFSR, mask and slots, a link pulse every 256
   slots).

   Receive: a first word hunts the SFD's end in the code (eth_rx: two
   1s, cells 0101; clock recovery may eat preamble bits) and reads the
   first byte; then a repeating byte read, each result a byte, until
   [lost]'s level: a whole byte not taken yet, then the Abort (the next
   would be 48 cycles after the last, the carrier is lost 12 after it).
   Not [until lost]: [lost] is a held entry and the chip's until net is
   an entry's LUT output, before its hold (Core.net_ok: refused); a
   Plain "no edge now" net would end the read at its first read without
   an edge. Nor a marker item queued behind the read to see its end:
   the schedule check does not model the gated rule (a queued item ends
   a repeating word there).

   The old board is not this one's reference (core ref wins, as hdlc):
   it sends the bytes as they come, where this copies the frame first,
   so its jam and backoff fall elsewhere (the bench's trace compare,
   ethernet_collision uo0 #197), and beside the chip (E2E_REF=old) its
   host calls are the bytes, the chip's the packed words. *)
open Jscore
open Core
open Lib

let crc32 = { width = 32; poly = 0x04C11DB7; lsb = true }
let bit_cycles = 6

(* the carrier entries, the same in both processes (shared in the image) *)
(* no transition for 2 bit times: rd equal to its previous level, held *)
let carrier rd = entry (Spin rd) ~mode:(Held ((2 * bit_cycles) - 1)) (fun a a' _ _ -> a = a')

let link_pulse td_en = [ Put (td_en, Seg { level = `High; len = K bit_cycles }, None); Put (td_en, Seg { level = `Low; len = K 0 }, None) ]

let transmitter () =
  let td = pin "td" and td_en = pin "td_en" and rd = pin "rd" in
  proc "eth_tx" [ (td, `Out); (td_en, `Out); (rd, `In) ] (fun () ->
      let seed = param "seed" 16 in
      let length = var "length" 16 and collided = var "collided" 1 and attempts = result "attempts" 5 and mask = var "mask" 10 and random = var "random" 16 in
      let slots = var "slots" 10 and elapsed = var "elapsed" 10 in
      let k = var "k" 16 and nw = var "nw" 16 and w = var "w" 16 and crl = var "crl" 16 and crh = var "crh" 16 in
      let tx_length = chan ~to_host:false ~depth:4 "tx_length" and tx_bytes = chan ~to_host:false ~depth:16 "tx_bytes" in
      let frame = table "frame" (Array.make 757 0) in
      let lost = carrier rd in
      let busy = entry (Sentry lost.k) ~mode:(Held 26) (fun a _ _ _ -> not a) in
      let quiet = entry (Sentry lost.k) ~mode:(Held 575) (fun a _ _ _ -> a) in
      let eth = coder ~idle:High ~code:Linecoder.eth_tx (rate (K 1) (K 2)) in
      let en = coder ~idle:Low (rate (K 1) (K 1)) in
      let put it = Put (td, it, None) in
      let ms16 = 960_000 in
      let jam = [ put (tx_word (K 0xFFFF) 16); put (tx_word ~last:true (K 0xFFFF) 16) ] in
      [ { tr_name = "transmit";
          blocks =
            [ { name = "Start"; body = [ Config (td, eth); Config (td_en, en); Set (random, R seed) ] };
              { name = "Idle"; body = [ Wait ([ (Data tx_length, None) ], Some (Within ms16, Some "Idle_pulse")); Pop (tx_length, length);
                                        If (Op (Or, Op (Ltu, R length, K 60), Op (Ltu, K 1514, R length)), [ End (Some 0) ], []);
                                        Set (nw, Op (Shr, Op (Add, R length, K 1), K 1)); Set (k, K 0) ] };
              (* the frame into the table, as the host pushes it *)
              { name = "Copy"; body = [ Pop (tx_bytes, w); Store (frame, R k, R w); Set (k, Op (Add, R k, K 1)); If (Op (Ne, R k, R nw), [ Goto "Copy" ], []);
                                        Set (attempts, K 0); Set (mask, K 0) ] };
              { name = "Sending"; body = [ Wait ([ (Level quiet, None) ], Some (Within ms16, Some "Send_pulse")); Set (collided, K 0); Abort (`Cond busy);
                                           Put (td_en, Seg { level = `High; len = K 0 }, None);
                                           put (tx_word (K 0x5555) 16); put (tx_word (K 0x5555) 16); put (tx_word (K 0x5555) 16); put (tx_word (K 0xD555) 16);
                                           (* the SFD word running: a collision so far jams after it *)
                                           Wait ([ (Taken td, None) ], None);
                                           If (Ev (Fired busy), [ Set (collided, K 1) ] @ jam @ [ Goto "Tail" ], []);
                                           On [ (Level busy, "Collided") ];
                                           Set (crl, K 0xFFFF); Set (crh, K 0xFFFF); Set (k, K 0) ] };
              { name = "Data";
                body =
                  [ Set (w, Idx (frame, R k)); Set (k, Op (Add, R k, K 1));
                    If (Op (And, Op (Eq, R k, R nw), Ext (R length, 0, 1)), [ put (tx_word (R w) 8); Crc (crl, Some crh, crc32, R w, 8); Goto "Fcs" ], []);
                    put (tx_word (R w) 16); Crc (crl, Some crh, crc32, R w, 16); If (Op (Ne, R k, R nw), [ Goto "Data" ], []) ] };
              { name = "Fcs"; body = [ Set (crl, Op (Xor, R crl, K 0xFFFF)); Set (crh, Op (Xor, R crh, K 0xFFFF)); put (tx_word (R crl) 16); put (tx_word ~last:true (R crh) 16) ] };
              (* td high for TP_IDL (14.3.1.2.1), then td_en low; the gap *)
              { name = "Tail";
                body =
                  [ put (Seg { level = `High; len = K 15 }); put (Seg { level = `High; len = K 0 });
                    (* the frame's last word read: no collision from here on; the
                       segment's start (it leaves the queue then), its 15 cycles *)
                    On []; Wait ([ (Taken td, None) ], None); delay 15 ] };
              { name = "Gap"; body = [ Put (td_en, Seg { level = `Low; len = K 0 }, None); delay 576; If (R collided, [ Goto "Backoff" ], []); Goto "Idle" ] };
              (* the On: cut at once, the jam on its own grid *)
              { name = "Collided"; body = [ Set (collided, K 1); Abort (`Port td) ] @ jam @ [ Goto "Tail" ] };
              { name = "Backoff";
                body =
                  [ Set (attempts, Op (Add, R attempts, K 1)); If (Op (Eq, R attempts, K 16), [ End (Some 1) ], []);
                    If (Op (Eq, Ext (R mask, 9, 1), K 0), [ Set (mask, Op (Or, Op (Shl, R mask, K 1), K 1)) ], []);
                    (* 11 LFSR steps at once (taps 16, 14, 13, 11) *)
                    Set (w, Op (Xor, Op (Xor, Ext (R random, 5, 11), Ext (R random, 3, 11)), Op (Xor, Ext (R random, 2, 11), Ext (R random, 0, 11))));
                    Set (random, Op (Or, Op (Shl, Ext (R random, 0, 5), K 11), R w));
                    Set (slots, Op (And, R random, R mask)); Set (elapsed, K 0) ] };
              { name = "Slots";
                body =
                  [ If (Op (Eq, R elapsed, R slots), [ Goto "Sending" ], []); delay (512 * bit_cycles); Set (elapsed, Op (Add, R elapsed, K 1));
                    If (Op (And, Op (Eq, Ext (R elapsed, 0, 8), K 0), Op (Ne, R elapsed, R slots)), link_pulse td_en, []); Goto "Slots" ] };
              { name = "Idle_pulse"; body = link_pulse td_en @ [ Goto "Idle" ] };
              { name = "Send_pulse"; body = link_pulse td_en @ [ Goto "Sending" ] } ] } ])

let receiver () =
  let rd = pin "rd" in
  proc "eth_rx" [ (rd, `In) ] (fun () ->
      let rx_length = var "rx_length" 16 and v = var "v" 16 and crl = var "crl" 16 and crh = var "crh" 16 and st = var "st" 2 in
      let rx_bytes = chan ~to_host:true ~depth:64 "rx_bytes" and rx_status = chan ~to_host:true ~depth:4 "rx_status" in
      let lost = carrier rd in
      let line = coder ~resync:Both ~code:Linecoder.eth_rx (rate (K 1) (K 2)) in
      let put it = Put (rd, it, None) in
      let byte = [ Push (rx_bytes, R v); Crc (crl, Some crh, crc32, R v, 8); Set (rx_length, Op (Add, R rx_length, K 1)) ] in
      [ { tr_name = "receive_frames";
          blocks =
            [ { name = "Start"; body = [ Config (rd, line) ] };
              (* the hunting first word (from rd's next edge), the repeating one behind it *)
              { name = "Arm";
                body =
                  [ Abort (`Port rd); put (rx_word 8); put (rx_word ~rep:true 8); Set (rx_length, K 0); Set (crl, K 0xFFFF); Set (crh, K 0xFFFF);
                    Wait ([ (Result rd, None) ], None); Get (rd, v, 8) ] @ byte };
              { name = "Bytes";
                body = [ Wait ([ (Result rd, None); (Level lost, Some "End") ], None); Get (rd, v, 8) ] @ byte @ [ Goto "Bytes" ] };
              (* the carrier lost: a whole byte not taken yet, then the status *)
              { name = "End";
                body =
                  [ If (Ev (Result rd), Get (rd, v, 8) :: byte, []);
                    Set (st, K 0);
                    (* the residue of a good frame, its FCS included *)
                    If (Op (Or, Op (Ne, R crl, K 0x20E3), Op (Ne, R crh, K 0xDEBB)), [ Set (st, K 3) ], []);
                    If (Op (Ltu, R rx_length, K 64), [ Set (st, K 1) ], []);
                    If (Op (Ltu, K 1518, R rx_length), [ Set (st, K 2) ], []);
                    Push (rx_status, R rx_length); Push (rx_status, R st); Goto "Arm" ] } ] } ])
