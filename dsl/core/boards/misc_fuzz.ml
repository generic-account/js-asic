(* Family (e): the t_fuzz.ml benches' processes in the core (W7e), by
   their old names and host names; the library: lib.ml, lib_misc.ml.
   The old lines: 20 (or 40, 240) cycles a bit, MSB first unless named
   Lsb; o / k outputs (idle high), i / a inputs. *)
[@@@warning "-33"]

open Jscore
open Core
open Lib
open Lib_misc

let line ?(msb = true) ?start_on ?resync ?(hunt = false) ?(idle = High) bit = coder ~idle ~msb ?start_on ?resync ~hunt (rate (K (bit / 2)) (K (bit - (bit / 2))))
let rxl ?msb ?start_on ?resync ?hunt bit = line ?msb ?start_on ?resync ?hunt ~idle:Released bit
let tx p ?(last = false) v n = Put (p, tx_word ~last v n, None)
let rx p ?(last = true) n = Put (p, rx_word ~last n, None)
let seg p l n = Put (p, Seg { level = l; len = K n }, None)
let hunting ?(last = false) p v n = Put (p, Word { v = K v; n = K n; drive = false; read = true; check = `No; rep = false; last; raw = false; alt = false }, None)

(* reads: each word put one ahead of its Get (the port's queue holds 2),
   so a word is queued while the one before is still in its last bit and
   keeps its grid; [(put, get stmts)] *)
let ahead l =
  let a = Array.of_list l in
  let n = Array.length a in
  (if n > 0 then [ fst a.(0) ] else []) @ (if n > 1 then [ fst a.(1) ] else []) @ List.concat (List.init n (fun k -> snd a.(k) @ if k + 2 < n then [ fst a.(k + 2) ] else []))
let tr name blocks = { tr_name = name; blocks }
let b name body = { name; body }

(* D1: a hold of 30 between two sends: the line held high from the first
   word's end (a segment queued behind it), the second word behind it *)
let holder () =
  let o = pin "o" in
  proc "holder" [ (o, `Out) ] (fun () ->
      let p8 = param "p8" 8 in
      [ tr "hold_between" [ b "go" [ Config (o, line 20); tx o (R p8) 8; seg o `High 30; tx o ~last:true (K 0) 7; End None ] ] ])

(* D2: a byte with a 0 ahead, 40 a bit, after a hold of 50 *)
let rx1_sender () =
  let o = pin "o" in
  proc "rx1_sender" [ (o, `Out) ] (fun () ->
      let p8 = param "p8" 8 in
      [ tr "rx1_send" [ b "go" [ Config (o, line 40); delay 50; tx o ~last:true (R p8) 9; End None ] ] ])

(* a receive that waits for i's fall (at most 5000 cycles, else fail 2):
   its word starts at the fall (start_on), the bits after it read *)
let after_fall i ~log n f =
  let x = var "x" 16 in
  let fl = falls i in
  [ b "go" [ Config (i, rxl ~start_on:Fall 40); Abort (`Cond fl); rx i n; Wait ([ (Fired fl, None) ], Some (Within 5000, Some "late")); Get (i, x, n); Push (log, f (R x)); End None ];
    b "late" [ End (Some 2) ] ]

let rx1_receiver () =
  let i = pin "i" in
  proc "rx1_receiver" [ (i, `In) ] (fun () ->
      let log = chan ~to_host:true "log" in
      [ tr "rx1_recv" (after_fall i ~log 9 (fun x -> Ext (x, 0, 8))) ])

(* F2: the first 3 bits after the 0, into r8's top (wire order, MSB first) *)
let bits_receiver () =
  let i = pin "i" in
  proc "bits_receiver" [ (i, `In) ] (fun () ->
      let log = chan ~to_host:true "log" in
      [ tr "bits_recv" (after_fall i ~log 4 (fun x -> Op (Shl, Ext (x, 0, 3), K 5))) ])

(* D4: chars ~stop:2, no parity: start 0, 8 bits MSB first, 1 1; q16 two of them, high byte first *)
let chars_sender () =
  let o = pin "o" in
  proc "chars_sender" [ (o, `Out) ] (fun () ->
      let q16 = param "q16" 16 in
      let ch last v = tx o ~last (Op (Or, Op (Shl, v, K 2), K 3)) 11 in
      [ tr "chars_send" [ b "go" [ Config (o, line 20); delay 50; ch false (Ext (R q16, 8, 8)); ch true (Ext (R q16, 0, 8)); End None ] ] ])

let chars_receiver () =
  let i = pin "i" in
  proc "chars_receiver" [ (i, `In) ] (fun () ->
      let x = var "x" 16 and h = var "h" 8 in
      let log = chan ~to_host:true "log" in
      let stop = If (Op (Ne, Ext (R x, 0, 2), K 3), [ End (Some 3) ], []) in
      (* each character's word starts at its start bit's fall (start_on re-arms each) *)
      [ tr "chars_recv"
          [ b "go" [ Config (i, rxl ~start_on:Fall 20); rx i 11; rx i 11; Get (i, x, 11); stop; Set (h, Ext (R x, 2, 8)); Get (i, x, 11); stop;
                     Push (log, Op (Or, Op (Shl, R h, K 8), Ext (R x, 2, 8))); End None ] ] ])

(* D5: field ~bits:5: q16's first 5 bits on the wire (MSB first: its top 5) *)
let bits_sender () =
  let o = pin "o" in
  proc "bits_sender" [ (o, `Out) ] (fun () ->
      let q16 = param "q16" 16 in
      [ tr "bits_send" [ b "go" [ Config (o, line 20); tx o ~last:true (Op (Shr, R q16, K 11)) 5; End None ] ] ])

(* D6: a CRC-8 (poly 7) over the 7 bits 0000101, and the parity of 001:
   the barrel's CRC step (MSB first: the byte's top n bits, the state in
   the register's top [width] bits) *)
let crc_sender () =
  let o = pin "o" in
  proc "crc_sender" [ (o, `Out) ] (fun () ->
      let c = var "c" 16 in
      [ tr "crc_const"
          [ b "go" [ Config (o, line 20); Set (c, K 0); Crc (c, None, { width = 8; poly = 7; lsb = false }, K (5 lsl 1), 7);
                     tx o ~last:true (Op (Or, K (5 lsl 8), Op (Shr, R c, K 8))) 15; End None ] ] ])

let par_sender () =
  let o = pin "o" in
  proc "par_sender" [ (o, `Out) ] (fun () ->
      let c = var "c" 16 in
      [ tr "par_const"
          [ b "go" [ Config (o, line 20); Set (c, K 0); Crc (c, None, { width = 1; poly = 1; lsb = false }, K (1 lsl 5), 3);
                     tx o ~last:true (Op (Or, K (1 lsl 1), Op (Shr, R c, K 15))) 4; End None ] ] ])

(* D8: a negated edge holds at once: an entry of "not a rise" *)
let neg_edger () =
  let a = pin "a" in
  proc "neg_edger" [ (a, `In) ] (fun () ->
      let log = chan ~to_host:true "log" in
      let nr = entry (Spin a) (fun a a' _ _ -> not (a && not a')) and nf = entry (Spin a) (fun a a' _ _ -> not ((not a) && a')) in
      [ tr "neg_edge" [ b "go" [ Wait ([ (Level nr, None) ], None); Push (log, K 1); End None ] ];
        tr "neg_edge_tmo"
          [ b "go" [ Wait ([ (Level nf, Some "yes") ], Some (Within 50, None)); Push (log, K 2) ]; b "yes" [ Push (log, K 1); End None ] ] ])

(* s1_108: a byte read from the idle line, then 8 zeros at 240 a bit *)
let rx_sender () =
  let o = pin "o" and i = pin "i" in
  proc "rx_sender" [ (o, `Out); (i, `In) ] (fun () ->
      let r8 = var "r8" 8 in
      let log = chan ~to_host:true "log" in
      [ tr "rx_then_send"
          [ b "go" [ Config (o, line 240); Config (i, rxl 20); rx i 8; Get (i, r8, 8); Push (log, R r8); tx o ~last:true (K 0) 8; End None ] ] ])

(* s1_173: a hold of 154 after a send on a line we clock (k, 10 low 10
   high, LSB first): the line held high behind the word *)
let clocked_holder () =
  let o = pin "o" and k = pin "k" in
  proc "clocked_holder" [ (o, `Out); (k, `Out) ] (fun () ->
      let r8 = var "r8" 8 in
      let c = coder ~idle:High (Clock_out { clock = k; a = K 10; b = K 10; cpol = false; cpha = false; od_clock = false; stretch = None }) in
      [ tr "clocked_hold" [ b "go" [ Config (o, c); tx o (R r8) 8; seg o `High 154; tx o ~last:true (R r8) 8; End None ] ] ])

(* a FIFO only tested *)
let has_dater () =
  proc "has_dater" [] (fun () ->
      let inq = chan ~to_host:false "inq" and log = chan ~to_host:true "log" in
      [ tr "has_data_only" [ b "go" [ Wait ([ (Data inq, Some "yes") ], Some (Within 20, None)); Push (log, K 2) ]; b "yes" [ Push (log, K 1); End None ] ] ])

(* F2: 0 then q16, LSB first, 40 a bit; the receiver's first 5 bits after the 0 *)
let lbits_sender () =
  let o = pin "o" in
  proc "lbits_sender" [ (o, `Out) ] (fun () ->
      let q16 = param "q16" 16 in
      [ tr "lbits_send" [ b "go" [ Config (o, line ~msb:false 40); delay 50; tx o (K 0) 1; tx o ~last:true (R q16) 16; End None ] ] ])

let lbits_receiver () =
  let i = pin "i" in
  proc "lbits_receiver" [ (i, `In) ] (fun () ->
      let x = var "x" 16 in
      let log = chan ~to_host:true "log" in
      let fl = falls i in
      [ tr "lbits_recv"
          [ b "go" [ Config (i, rxl ~msb:false ~start_on:Fall 40); Abort (`Cond fl); rx i 6; Wait ([ (Fired fl, None) ], Some (Within 5000, Some "late")); Get (i, x, 6);
                     Push (log, Op (Shr, R x, K 1)); End None ];
            b "late" [ End (Some 2) ] ] ])

let hunt_sender () =
  let o = pin "o" in
  proc "hunt_sender" [ (o, `Out) ] (fun () ->
      let p8 = param "p8" 8 in
      [ tr "hunt_send" [ b "go" [ Config (o, line 40); delay 39; tx o ~last:true (R p8) 8; End None ] ] ])

(* a hunt for 0001 (idle high before it), then 3 bits: the port's hunt
   counts the line as its idle level (low: a released input) before the
   first read, so the pattern carries the 1 ahead (10001); the hunting
   word then reads its 5 bits, the first 3 the field's *)
let hunt_receiver () =
  let i = pin "i" in
  proc "hunt_receiver" [ (i, `In) ] (fun () ->
      let x = var "x" 16 in
      let log = chan ~to_host:true "log" in
      [ tr "hunt_recv" [ b "go" [ Config (i, rxl ~hunt:true 40); hunting ~last:true i 0b10001 5; Get (i, x, 5); Push (log, Op (Shl, Ext (R x, 2, 3), K 5)); End None ] ] ])

(* F3: a stream of 1 or 3 words from inb, then g1 (0); LSB first, 40 a bit *)
let s_sender () =
  let o = pin "o" in
  proc "s_sender" [ (o, `Out) ] (fun () ->
      let g1 = var "g1" 1 and x = var "x" 8 in
      let inb = chan ~to_host:false "inb" in
      let send ~start n = [ Config (o, line ~msb:false 40); delay 50 ] @ (if start then [ tx o (K 0) 1 ] else []) @ List.concat (List.init n (fun _ -> [ Pop (inb, x); tx o (R x) 8 ])) @ [ tx o ~last:true (R g1) 1; End None ] in
      [ tr "s1_send" [ b "go" (send ~start:false 1) ]; tr "s3_send" [ b "go" (send ~start:false 3) ]; tr "f3_send" [ b "go" (send ~start:true 3) ] ])

(* the receiver: its reads start at i's fall (the old wait for it): a
   hunting word for a 0 with resync on falls waits for the fall and
   re-times the reads there; that 0 is the start bit (f3) or the first
   word's bit 0 (s1, s3, both 0 there); the hunting word then reads 1
   bit, the words queued behind it keep its grid *)
let s_receiver () =
  let i = pin "i" in
  proc "s_receiver" [ (i, `In) ] (fun () ->
      let x = var "x" 8 and y = var "y" 8 and h1 = var "h1" 1 in
      let outb = chan ~to_host:true "outb" and log = chan ~to_host:true "log" in
      let recv ~start n =
        let first =
          if start then [ (hunting i 0 1, [ Get (i, x, 1) ]); (rx i 7, [ Get (i, y, 7); Push (outb, Op (Or, R x, Op (Shl, R y, K 1))) ]) ]
          else [ (hunting i 0 1, [ Get (i, x, 1) ]); (rx i 6, [ Get (i, y, 6); Push (outb, Op (Or, Op (Shl, R x, K 1), Op (Shl, R y, K 2))) ]) ]
        in
        [ b "go"
            ([ Config (i, rxl ~msb:false ~hunt:true ~resync:Fall 40); Abort (`Port i) ]
             @ ahead (first @ List.init (n - 1) (fun _ -> (rx i 8, [ Get (i, x, 8); Push (outb, R x) ])) @ [ (rx i 1, [ Get (i, h1, 1); Push (log, R h1) ]) ])
             @ [ End None ]) ]
      in
      [ tr "s1_recv" (recv ~start:false 1); tr "s3_recv" (recv ~start:false 3); tr "f3_recv" (recv ~start:true 3) ])

(* F4: an ~on that holds as its machine starts acts at once: S0 once *)
let on_starter () =
  proc "on_starter" [] (fun () ->
      let inq = chan ~to_host:false "inq" and log = chan ~to_host:true "log" in
      [ tr "on_at_start" [ b "go" [ On [ (Data inq, "S0") ] ]; b "S0" [ On []; Push (log, K 1); End None ] ] ])

(* s1_99: a wait ~timeout:30 for a low between two sends: the line held
   high behind the first word for 30, the second word queued behind it;
   a low meanwhile cuts the hold (the word then from idle) *)
let wait_leader () =
  let o = pin "o" and a = pin "a" in
  proc "wait_leader" [ (o, `Out); (a, `In) ] (fun () ->
      let p8 = param "p8" 8 in
      let lo = is_low a in
      [ tr "wait_lead"
          [ b "go" [ Config (o, line 20); tx o (R p8) 8; seg o `High 30; tx o ~last:true (K 0) 7; Wait ([ (Level lo, Some "early"); (Taken o, None) ], None); End None ];
            b "early" [ Abort (`Port o); tx o ~last:true (K 0) 7; End None ] ] ])

(* ---- coded lines (the coder bank: package R5) ---- *)

let nrzi20 ?(idle = High) () = coder ~idle ~code:Linecoder.nrzi (rate (K 10) (K 10))

(* D7: a char (start 0, 8 bits LSB first, 2 stops) on an NRZI line *)
let nchars_sender () =
  let o = pin "o" in
  proc "nchars_sender" [ (o, `Out) ] (fun () ->
      let p8 = param "p8" 8 in
      [ tr "nchars_send" [ b "go" [ Config (o, nrzi20 ()); delay 50; tx o ~last:true (Op (Or, Op (Shl, R p8, K 1), K (3 lsl 9))) 11; End None ] ] ])

(* the receiver: resync on both edges, so its word from idle starts at
   the line's first change (the start bit's: a 0); a 1-bit hunt for that
   0, then its 1 bit (data bit 0), then bits 1..7 and the stops *)
let nchars_receiver () =
  let i = pin "i" in
  proc "nchars_receiver" [ (i, `In) ] (fun () ->
      let h = var "h" 1 and x = var "x" 16 in
      let log = chan ~to_host:true "log" in
      [ tr "nchars_recv"
          [ b "go"
              [ Config (i, coder ~hunt:true ~resync:Both ~code:Linecoder.nrzi (rate (K 10) (K 10))); hunting i 0 1; rx i 9; Get (i, h, 1); Get (i, x, 9);
                If (Op (Ne, Ext (R x, 7, 2), K 3), [ End (Some 3) ], []); Push (log, Op (Or, R h, Op (Shl, Ext (R x, 0, 7), K 1))); End None ] ] ])

(* D9: field ~bits:1 d4 (its bit 0), then d4: 5 bits, NRZI, LSB first *)
let nbits_sender () =
  let o = pin "o" in
  proc "nbits_sender" [ (o, `Out) ] (fun () ->
      let d4 = param "d4" 4 in
      [ tr "nbits_send" [ b "go" [ Config (o, nrzi20 ()); tx o ~last:true (Op (Or, Ext (R d4, 0, 1), Op (Shl, R d4, K 1))) 5; End None ] ] ])

(* s1_99: two sends, one grid *)
let nrzi_gridder () =
  let o = pin "o" in
  proc "nrzi_gridder" [ (o, `Out) ] (fun () ->
      let g1 = var "g1" 1 and d4 = param "d4" 4 in
      [ tr "nrzi_grid" [ b "go" [ Config (o, nrzi20 ()); tx o (R g1) 1; tx o ~last:true (R d4) 4; End None ] ] ])

(* s1_64: stuffed ~after:4 (the complement after 4 equal bits), NRZI,
   LSB first: the stuffed word built in registers (library: stuff), one Put *)
let nrzi_stuffer () =
  let o = pin "o" in
  proc "nrzi_stuffer" [ (o, `Out) ] (fun () ->
      let r8 = var "r8" 8 and w = var "w" 16 and n = var "n" 5 and run = var "run" 3 and lb = var "lb" 1 and bt = var "bt" 1 in
      [ tr "nrzi_stuffed" [ b "go" ([ Config (o, nrzi20 ()) ] @ stuff ~after:4 ~w ~n ~run ~lb ~bt (R r8) 8 @ [ Put (o, Word { v = R w; n = R n; drive = true; read = false; check = `No; rep = false; last = true; raw = false; alt = false }, None); End None ]) ] ])

(* F1: a skip (a bit at the idle level) then d4, Manchester, MSB first *)
let manch_skipper () =
  let o = pin "o" in
  proc "manch_skipper" [ (o, `Out) ] (fun () ->
      let d4 = param "d4" 4 in
      [ tr "manch_skip"
          [ b "go" [ Config (o, coder ~idle:High ~msb:true ~code:Linecoder.manchester (rate (K 5) (K 5))); seg o `High 20; tx o ~last:true (R d4) 4; End None ] ] ])

(* the registry's entries (registry.ml): old name, core version, min periods *)
let all : (string * (unit -> process) * (string * int) list) list =
  [ ("holder", holder, []); ("rx1_sender", rx1_sender, []); ("rx1_receiver", rx1_receiver, []); ("bits_receiver", bits_receiver, []);
    ("chars_sender", chars_sender, []); ("chars_receiver", chars_receiver, []); ("bits_sender", bits_sender, []); ("crc_sender", crc_sender, []);
    ("par_sender", par_sender, []); ("neg_edger", neg_edger, []); ("rx_sender", rx_sender, []); ("clocked_holder", clocked_holder, []);
    ("has_dater", has_dater, []); ("lbits_sender", lbits_sender, []); ("lbits_receiver", lbits_receiver, []); ("hunt_sender", hunt_sender, []);
    ("hunt_receiver", hunt_receiver, []); ("s_sender", s_sender, []); ("s_receiver", s_receiver, []); ("on_starter", on_starter, []);
    ("wait_leader", wait_leader, []); ("nchars_sender", nchars_sender, []); ("nchars_receiver", nchars_receiver, []); ("nbits_sender", nbits_sender, []);
    ("nrzi_gridder", nrzi_gridder, []); ("nrzi_stuffer", nrzi_stuffer, []); ("manch_skipper", manch_skipper, []) ]
