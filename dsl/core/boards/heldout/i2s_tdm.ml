(* Held-out set 3: an I2S TDM-8 slave (docs/studies/heldout-3-src/i2s_tdm.ml,
   its notes) in the core. Host names: tdm_rx param rx_slots, FIFOs
   rx_data rx_lost, pins bclk fs sd_in, transaction receive_tdm; tdm_tx
   param tx_slots, FIFOs tx_data tx_lost, pins bclk fs sd_out,
   transaction send_tdm; the fast board's tdm_rx_all (FIFOs rx_all
   rx_lost, receive_all) and tdm_tx_all (param tx_words, FIFO tx_data,
   send_all).

   SD on BCLK (Clock_in: read at the rise, changed at the fall), MSB
   first; a frame is 8 slots of 32 bits, FS high in its last bit. Each
   slot is two 16-bit words, sent when the slot is ours, else a word
   that neither drives nor reads (it keeps the grid; the line released);
   the receiver reads every word and pushes its slots'. The frame's last word is read always (the receiver's
   frame end: its FS entry, BCLK rising while FS is high, must have
   fired by then; the sender's reads FS, read_from: its last bit is 1).
   The next frame's first word is queued before that result is taken,
   so the grid goes on across frames. BCLK stopped 20 us: lost. *)
open Jscore
open Core
open Lib

let p = match Sys.getenv_opt "TDM_P" with Some s -> int_of_string s | None -> 20
let p_masked = match Sys.getenv_opt "TDM_P_MASKED" with Some s -> int_of_string s | None -> p
(* BCLK with no edge for 20 us (1200 cycles): one held entry *)
let stopped bclk = entry (Spin bclk) ~mode:(Held 1199) (fun a a' _ _ -> a = a')

(* a frame's items: (slot, bits) in order: 2 words a slot *)
let items = List.concat (List.init 8 (fun s -> [ (s, 16); (s, 16) ]))
let wait_reset = delay 8 (* the pins' reset levels: an edge seen at 3 *)

let tdm_rx () =
  let bclk = pin "bclk" and fs = pin "fs" and sd_in = pin "sd_in" in
  proc "tdm_rx" [ (bclk, `In); (fs, `In); (sd_in, `In) ] (fun () ->
      let rx_slots = param "rx_slots" 8 in
      let rx_data = chan ~depth:64 ~to_host:true "rx_data" and rx_lost = chan ~depth:2 ~to_host:true "rx_lost" in
      let w = var "w" 16 and first = var "first" 1 in
      let fs_rise = rises fs and fs_seen = edge_while bclk ~rising:true fs ~level:true in
      let stop = stopped bclk in
      let ours s = Ext (R rx_slots, s, 1) in
      (* every word is read (the schedule check follows both ways of each
         branch: a Put and a Get under two branches on one mask bit would
         be a path with a Get and no read); ours pushed *)
      let put _ (_, n) = Put (sd_in, rx_word n, None) in
      (* the result of item k (taken after item k + 1 is put) *)
      let take k = let s, _ = List.nth items k in [ Get (sd_in, w, 16); If (ours s, [ Push (rx_data, R w) ], []) ] in
      (* the frame before's last word (or the FS bit): FS seen high at a read *)
      let last_word =
        [ If (R first, [ Get (sd_in, w, 1) ], [ Get (sd_in, w, 16) ]); Wait ([ (Fired fs_seen, None) ], Some (Within 4, Some "Lost")); Abort (`Cond fs_seen);
          If (Op (And, ours 7, Op (Xor, R first, K 1)), [ Push (rx_data, R w) ], []); Set (first, K 0) ]
      in
      [ { tr_name = "receive_tdm";
          blocks =
            [ { name = "init"; body = [ Config (sd_in, coder ~msb:true (Clock_in { clock = bclk; sample = Rise; hold = 0 })); wait_reset ] };
              { name = "Sync";
                body =
                  [ Abort (`Port sd_in); On [ (Fired stop, "Lost") ] ]
                  @ wait_edge fs_rise
                  (* the FS bit: the frame before's last *)
                  @ [ Abort (`Cond fs_seen); Put (sd_in, rx_word 1, None); put 0 (List.hd items); Set (first, K 1); Goto "Frame1" ] };
              { name = "Frame"; body = [ put 0 (List.hd items) ] };
              { name = "Frame1"; body = last_word @ List.concat (List.init 15 (fun k -> put (k + 1) (List.nth items (k + 1)) :: take k)) @ [ Goto "Frame" ] };
              { name = "Lost"; body = [ Push (rx_lost, K 1); Goto "Sync" ] } ] } ])

let tdm_tx () =
  let bclk = pin "bclk" and fs = pin "fs" and sd_out = pin "sd_out" in
  proc "tdm_tx" [ (bclk, `In); (fs, `In); (sd_out, `Io) ] (fun () ->
      let tx_slots = param "tx_slots" 8 in
      let tx_data = chan ~depth:32 ~to_host:false "tx_data" and tx_lost = chan ~depth:2 ~to_host:true "tx_lost" in
      let hi = var "hi" 16 and lo = var "lo" 16 and b = var "b" 16 and first = var "first" 1 in
      let fs_rise = rises fs and rise = rises bclk in
      let stop = stopped bclk in
      let ours s = Ext (R tx_slots, s, 1) in
      let word ~drive ~read v n = Word { v; n = K n; drive; read; check = `No; rep = false; last = false; raw = false; alt = false } in
      (* item k: slot s's word from hi, or one that neither drives nor
         reads; the frame's last word reads FS *)
      let put k s = let read = k = 15 in If (ours s, [ Put (sd_out, word ~drive:true ~read (R hi) 16, None) ], [ Put (sd_out, word ~drive:false ~read (K 0) 16, None) ]) in
      let frame =
        List.concat
          (List.mapi
             (fun k (s, _) ->
               (* a slot's two halves popped before its first word; the second sent from hi *)
               let pre = if k mod 2 = 0 then [ If (ours s, [ Pop (tx_data, hi); Pop (tx_data, lo) ], []) ] else [ Set (hi, R lo) ] in
               pre @ [ put k s ] @ if k = 0 then [ If (Op (Eq, R first, K 0), [ Get (sd_out, b, 16); If (Op (Eq, Ext (R b, 0, 1), K 0), [ Goto "Lost" ], []) ], []); Set (first, K 0) ] else [])
             items)
      in
      [ { tr_name = "send_tdm";
          blocks =
            [ { name = "init"; body = [ Config (sd_out, coder ~idle:Released ~msb:true ~read_from:fs (Clock_in { clock = bclk; sample = Rise; hold = 0 })); wait_reset ] };
              { name = "Sync"; body = ([ Abort (`Port sd_out); On [ (Fired stop, "Lost") ] ] @ wait_edge fs_rise @ wait_edge rise) @ [ Set (first, K 1) ] };
              { name = "Frame"; body = frame @ [ Goto "Frame" ] };
              { name = "Lost"; body = [ Push (tx_lost, K 1); Goto "Sync" ] } ] } ])

(* the fast board: every slot, one stream each way *)
let tdm_rx_all () =
  let bclk = pin "bclk" and fs = pin "fs" and sd_in = pin "sd_in" in
  proc "tdm_rx_all" [ (bclk, `In); (fs, `In); (sd_in, `In) ] (fun () ->
      let rx_all = chan ~depth:64 ~to_host:true "rx_all" and rx_lost = chan ~depth:2 ~to_host:true "rx_lost" in
      let w = var "w" 16 in
      let stop = stopped bclk in
      [ { tr_name = "receive_all";
          blocks =
            [ { name = "init"; body = [ Config (sd_in, coder ~msb:true (Clock_in { clock = bclk; sample = Rise; hold = 0 })); wait_reset ] @ wait_edge (rises fs) @ wait_edge (rises bclk) @ [ Put (sd_in, rx_word ~rep:true 16, None); On [ (Fired stop, "Lost") ] ] };
              { name = "Rx"; body = [ Get (sd_in, w, 16); Push (rx_all, R w); Goto "Rx" ] };
              { name = "Lost"; body = [ Abort (`Port sd_in); Push (rx_lost, K 1) ] } ] } ])

let tdm_tx_all () =
  let bclk = pin "bclk" and fs = pin "fs" and sd_out = pin "sd_out" in
  proc "tdm_tx_all" [ (bclk, `In); (fs, `In); (sd_out, `Io) ] (fun () ->
      let tx_words = param "tx_words" 16 and tx_data = chan ~depth:32 ~to_host:false "tx_data" in
      let w = var "w" 16 and n = var "n" 16 in
      [ { tr_name = "send_all";
          blocks =
            [ { name = "init"; body = [ Config (sd_out, coder ~idle:Released ~msb:true (Clock_in { clock = bclk; sample = Rise; hold = 0 })); Set (n, R tx_words); wait_reset ] @ wait_edge (rises fs) @ wait_edge (rises bclk) };
              { name = "Tx"; body = [ If (Op (Eq, R n, K 0), [ End None ], []); Pop (tx_data, w); Set (n, Op (Sub, R n, K 1)); If (Op (Eq, R n, K 0), [ Put (sd_out, tx_word ~last:true (R w) 16, None) ], [ Put (sd_out, tx_word (R w) 16, None) ]); Goto "Tx" ] } ] } ])

let all =
  [ ("tdm_rx", tdm_rx, [ ("bclk", p_masked) ]); ("tdm_tx", tdm_tx, [ ("bclk", p_masked) ]); ("tdm_rx_all", tdm_rx_all, [ ("bclk", p) ]); ("tdm_tx_all", tdm_tx_all, [ ("bclk", p) ]) ]
