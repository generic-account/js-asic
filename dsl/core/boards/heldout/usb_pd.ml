(* Held-out set 3: USB Power Delivery's BMC physical layer and GoodCRC
   (docs/studies/heldout-3-src/usb_pd.ml, its spec notes) in the core.
   Host names: param goodcrc_hdr, FIFOs tx_hdr tx_data tx_status rx_data
   rx_status, pin cc, transaction serve; the old's status words.

   One port on cc, both ways, as the old: half-bit cells (100 cycles)
   in Linecoder's nrzi (a 0 cell a change), a BMC bit b the cells
   [0; not b], a 5-bit symbol a 10-cell word (the 4b5b tables give cell
   words: tables here), resynced on both edges (a partner +-10 %).
   (Linecoder's biphase_mark is the BMC code itself, but compile/core
   hunts only on codes of one cell a bit, set3.md.) Sender: the
   preamble's 8 words, the SOP's 4, a word a nibble, the CRC-32 (the
   barrel's wide CRC, reflected) complemented, EOP, then low 90 cycles
   (tHoldLowBMC) and released. Receiver: a 16-cell hunting word (the
   preamble's last bit, Sync-1, two bits; its result the 16 cells after
   it), the SOP's other 26 cells compared, then a word a symbol, each put before the one before is
   taken (no deadline after the hunt's: the cells come at the coder's
   rate, edges or none; without the hunt's the schedule check runs
   past 200 s, with it it reports an overrun of the queued word on
   that path, set3.md); the CRC over the bytes and the received CRC:
   the residue.
   The CRCReceiveTimer a deadline from our EOP's end (re-armed if a
   message comes meanwhile: set3.md). *)
open Jscore
open Core
open Lib

let cell = match Sys.getenv_opt "USB_PD_CELL" with Some s -> int_of_string s | None -> 100
let enc = [ 0x1E; 0x09; 0x14; 0x15; 0x0A; 0x0B; 0x0E; 0x0F; 0x12; 0x13; 0x16; 0x17; 0x1A; 0x1B; 0x1C; 0x1D ]
let sync1 = 0x18 and sync2 = 0x11 and eop = 0x0D
let cells_of s = List.fold_left (fun a k -> if (s lsr k) land 1 = 0 then a lor (1 lsl ((2 * k) + 1)) else a) 0 [ 0; 1; 2; 3; 4 ]
let dec = List.init 32 (fun s -> match List.find_index (( = ) s) enc with Some n -> n | None -> 0x10)
let sop_cells = List.concat_map (fun s -> List.init 10 (fun i -> (cells_of s lsr i) land 1)) [ sync1; sync1; sync1; sync2 ]
let word l = fst (List.fold_left (fun (a, k) b -> (a lor (b lsl k), k + 1)) (0, 0) l)
let hunt_c = word ([ 0; 0 ] @ List.filteri (fun i _ -> i < 14) sop_cells)
let rest_lo = word (List.filteri (fun i _ -> i >= 14 && i < 30) sop_cells) and rest_hi = word (List.filteri (fun i _ -> i >= 30) sop_cells)
let crc32 = { width = 32; poly = 0x04C11DB7; lsb = true }
let us n = n * 60

let pd_phy () =
  let cc = pin "cc" in
  proc "pd_phy" [ (cc, `Io) ] (fun () ->
      let tx_hdr = chan ~to_host:false "tx_hdr" and tx_data = chan ~depth:14 ~to_host:false "tx_data" and tx_status = chan ~to_host:true "tx_status" in
      let rx_data = chan ~depth:40 ~to_host:true "rx_data" and rx_status = chan ~to_host:true "rx_status" and goodcrc_hdr = param "goodcrc_hdr" 16 in
      let w = var "w" 16 and nib = var "nib" 4 and k = var "k" 4 and words = var "words" 4 and gc = var "gc" 1 and clo = var "clo" 16 and chi = var "chi" 16 in
      let x = var "x" 16 and s5 = var "s5" 5 and d = var "d" 5 and lo = var "lo" 4 and have_lo = var "have_lo" 1 and n = var "n" 8 and hdr = var "hdr" 16 and byte = var "byte" 8 in
      let awaiting = var "awaiting" 1 and tx_id = var "tx_id" 3 and rid = var "rid" 3 and last_rid = var "last_rid" 3 and seen = var "seen" 1 in
      let cells = table "cells" (Array.of_list (List.map cells_of enc)) and dect = table "dec" (Array.of_list dec) in
      let fall = falls cc and quiet = Lib_misc.held_long (Spin cc) (us 12) in
      let rx ?(hunt = false) nb v = Word { v = K v; n = K nb; drive = false; read = true; check = `No; rep = false; last = false; raw = false; alt = false } |> fun it -> ignore hunt; it in
      let send v = Put (cc, tx_word v 10, None) in
      let rx_report code = Push (rx_status, Op (Or, Op (Or, K (code lsl 13), Op (Shl, Ext (R hdr, 9, 3), K 8)), R n)) in
      let tx_report code = Push (tx_status, Op (Or, K (code lsl 6), R tx_id)) in
      let byte_crc = Crc (clo, Some chi, crc32, R byte, 8) in
      [ { tr_name = "serve";
          blocks =
            [ { name = "init";
                body = [ Config (cc, coder ~idle:Released ~resync:Both ~hunt:true ~code:Linecoder.nrzi (rate (K (cell / 2)) (K (cell - (cell / 2))))); Set (awaiting, K 0); Set (tx_id, K 0); Set (seen, K 0) ] };
              { name = "Idle";
                body =
                  [ If (R awaiting, [ Wait ([ (Fired fall, Some "Rx_start") ], Some (Within (us 1000), Some "Timeout")) ], []);
                    Wait ([ (Fired fall, Some "Rx_start"); (Data tx_hdr, Some "Tx") ], None) ] };
              (* ---- receive ---- *)
              { name = "Rx_start";
                body =
                  [ Set (n, K 0); Set (clo, K 0xFFFF); Set (chi, K 0xFFFF); Set (have_lo, K 0); Set (hdr, K 0);
                    (* the hunting word's result: the 16 cells after its pattern *)
                    Put (cc, rx 16 hunt_c, None); Put (cc, rx 10 0, None); Wait ([ (Result cc, None) ], Some (Within 25_000, Some "Bad")); Get (cc, x, 16);
                    If (Op (Ne, R x, K rest_lo), [ Goto "Bad" ], []);
                    Put (cc, rx 10 0, None); Get (cc, x, 10); If (Op (Ne, R x, K rest_hi), [ Goto "Bad" ], []) ] };
              { name = "Sym";
                body =
                  [ Put (cc, rx 10 0, None); Get (cc, x, 10);
                    (* each bit's first cell a change *)
                    If (Op (Ne, Op (And, R x, K 0x155), K 0), [ Goto "Bad_sym" ], []);
                    Set (x, Op (Xor, R x, K 0x3FF));
                    Set (s5, Op (Or, Op (Or, Ext (R x, 1, 1), Op (Shl, Ext (R x, 3, 1), K 1)), Op (Or, Op (Shl, Ext (R x, 5, 1), K 2), Op (Or, Op (Shl, Ext (R x, 7, 1), K 3), Op (Shl, Ext (R x, 9, 1), K 4)))));
                    If (Op (Eq, R s5, K eop), [ Goto "Eop" ], []);
                    Set (d, Idx (dect, R s5)); If (Ext (R d, 4, 1), [ Goto "Bad_sym" ], []);
                    If (R have_lo,
                        [ Set (byte, Op (Or, Op (Shl, R d, K 4), R lo)); Push (rx_data, R byte); byte_crc; If (Op (Ltu, R n, K 2), [ Set (hdr, Op (Or, Op (Shr, R hdr, K 8), Op (Shl, R byte, K 8))) ], []);
                          Set (n, Op (Add, R n, K 1)); If (Op (Ltu, K 34, R n), [ Abort (`Port cc); rx_report 4; Goto "Bad" ], []) ],
                        [ Set (lo, R d) ]);
                    Set (have_lo, Op (Xor, R have_lo, K 1)); Goto "Sym" ] };
              { name = "Bad_sym"; body = [ Abort (`Port cc); rx_report 3; Goto "Bad" ] };
              { name = "Eop";
                body =
                  [ Abort (`Port cc);
                    If (Op (Or, R have_lo, Op (Or, Op (Ne, R chi, K 0xDEBB), Op (Ne, R clo, K 0x20E3))), [ rx_report 2; Goto "Rest" ], []);
                    Set (rid, Ext (R hdr, 9, 3));
                    If (Op (And, Op (Eq, Ext (R hdr, 0, 5), K 1), Op (Eq, Ext (R hdr, 12, 3), K 0)),
                        [ If (Op (And, R awaiting, Op (Eq, R rid, R tx_id)), [ Set (awaiting, K 0); tx_report 0; Set (tx_id, Op (Add, R tx_id, K 1)) ], []); Goto "Rest" ], []);
                    (* tInterFrameGap 25 us, some margin *)
                    delay (us 28);
                    Set (w, Op (Or, Op (And, R goodcrc_hdr, K 0xF1FF), Op (Shl, R rid, K 9))); Set (words, K 1); Set (gc, K 1); Goto "Tx_pre" ] };
              { name = "Bad"; body = [ Abort (`Port cc); Wait ([ (Level quiet, None) ], None) ] };
              { name = "Rest"; body = [ Abort (`Cond fall); Goto "Idle" ] };
              (* ---- send ---- *)
              { name = "Tx"; body = [ Pop (tx_hdr, w); Set (w, Op (Or, Op (And, R w, K 0xF1FF), Op (Shl, R tx_id, K 9))); Set (words, Op (Add, Op (Shl, Ext (R w, 12, 3), K 1), K 1)); Set (gc, K 0) ] };
              { name = "Tx_pre";
                body =
                  [ Set (clo, K 0xFFFF); Set (chi, K 0xFFFF) ]
                  @ List.init 8 (fun _ -> Put (cc, tx_word (K 0x2222) 16, None))
                  @ List.map (fun s -> send (K (cells_of s))) [ sync1; sync1; sync1; sync2 ] };
              { name = "Tx_half"; body = [ Set (byte, Ext (R w, 0, 8)); byte_crc; Set (byte, Op (Shr, R w, K 8)); byte_crc; Set (k, K 4) ] };
              { name = "Tx_nib";
                body =
                  [ Set (nib, Ext (R w, 0, 4)); Set (w, Op (Shr, R w, K 4)); send (Idx (cells, R nib)); Set (k, Op (Sub, R k, K 1)); If (Op (Ne, R k, K 0), [ Goto "Tx_nib" ], []);
                    Set (words, Op (Sub, R words, K 1)); If (Op (Eq, R words, K 0), [ Goto "Tx_crc" ], []); Pop (tx_data, w); Goto "Tx_half" ] };
              { name = "Tx_crc"; body = [ Set (w, Op (Xor, R clo, K 0xFFFF)); Set (k, K 4) ] };
              { name = "Tx_c1"; body = [ Set (nib, Ext (R w, 0, 4)); Set (w, Op (Shr, R w, K 4)); send (Idx (cells, R nib)); Set (k, Op (Sub, R k, K 1)); If (Op (Ne, R k, K 0), [ Goto "Tx_c1" ], []); Set (w, Op (Xor, R chi, K 0xFFFF)); Set (k, K 4) ] };
              { name = "Tx_c2"; body = [ Set (nib, Ext (R w, 0, 4)); Set (w, Op (Shr, R w, K 4)); send (Idx (cells, R nib)); Set (k, Op (Sub, R k, K 1)); If (Op (Ne, R k, K 0), [ Goto "Tx_c2" ], []) ] };
              { name = "Tx_eop";
                body =
                  [ send (K (cells_of eop)); Put (cc, Seg { level = `Low; len = K 90 }, None); Put (cc, Seg { level = `Released; len = K 0 }, None); Put (cc, Seg { level = `Released; len = K 0 }, None);
                    Wait ([ (Taken cc, None) ], None); Abort (`Cond fall);
                    If (R gc, [ If (Op (And, R seen, Op (Eq, R rid, R last_rid)), [ rx_report 1 ], [ rx_report 0; Set (last_rid, R rid); Set (seen, K 1) ]); Goto "Idle" ], []);
                    Set (awaiting, K 1); Goto "Idle" ] };
              { name = "Timeout"; body = [ Set (awaiting, K 0); tx_report 1; Goto "Idle" ] } ] } ])

let all = [ ("pd_phy", pd_phy, []) ]
