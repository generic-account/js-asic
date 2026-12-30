(* dsl/fanout/biss.ml (absolute encoder master: SSI and BiSS C, one
   slave) in the core. Host names: params ma_half position_bits gray
   max_ack interval, results position (32 bits: position, position#1)
   warning, FIFO samples (36 bits: 3 words), pins ma slo, transactions
   read_ssi / read_biss / poll_biss; fail codes Busy 0, No_encoder 1,
   No_start 2, Crc_error 3, Encoder_error 4, No_timeout 5, Bad_param 6
   (W5d: ma_half outside 8..300, or poll_biss's interval outside
   64..30000: the ranges the schedule check is given, Lib.require).

   One port: MA's (uo), its own pin the clock (Clock_out, idle high,
   sampled at the fall: SPI mode 2's shape), reading SLO (read_from).
   A frame is read in words queued one ahead: the lead bit (SSI's 1,
   BiSS's CDS), the position's N bits (two words when N > 16: the top
   N - 16, then 16; so the two result words come out right aligned with
   no shifting), the tail (SSI's 0; BiSS's nE nW ~CRC6). The run-time N
   is the words' length (an expr); position_bits 2..32 (1 is no
   encoder's).

   BiSS's Start: a software hunt, one bit a word (the next always
   queued ahead: after the Start it is CDS), the last two bits compared with 01, at most max_ack bits (the
   old ~hunt ~within: exact; the port's hunt (hs) has no bit bound, and
   a deadline cannot tell a match in the last two bits from none, as
   the hunting word's result comes n bits after its match).

   Stretch: the encoder ends a frame when MA stays high for its
   monoflop time t_m (SSI; encoder data sheets: typ. 20 us, >= 15 us) or
   the BiSS timeout (iC-Haus, BiSS C protocol description: typ. 20 us;
   the bench's model: 20 us). A pause adds to MA's high phase (half +
   pause): with half <= 300 cycles (SSI's 100 kHz floor), a pause of at
   most 600 cycles (10 us) keeps it under 15 us.

   Two delays stand for the old interpreter's op time (the core's
   statements take none): the board benches run the old program
   closed-loop beside the core on the same wires, so its next frame must
   start within a fraction of a bit of the core's and be done when the
   host's next call comes: 20 cycles for the 32-bit Gray decode, 12 for
   align and the push after a BiSS frame. *)
open Jscore
open Core
open Lib

let busy = 0 and no_encoder = 1 and no_start = 2 and crc_error = 3 and encoder_error = 4 and no_timeout = 5 and bad_param = 6
let us n = n * 60
let stretch = Some 600
let crc6 = { width = 6; poly = 0x03; lsb = false }

let encoder_master () =
  let ma = pin "ma" and slo = pin "slo" in
  proc "encoder_master" [ (ma, `Out); (slo, `In) ] (fun () ->
      let ma_half = param "ma_half" 9 and nbits = param "position_bits" 6 and gray = param "gray" 1 in
      let max_ack = param "max_ack" 8 and interval = param "interval" 16 in
      let lo = result "position" 16 and hi = result "position#1" 16 and warning = result "warning" 1 in
      let samples = chan ~depth:96 ~to_host:true "samples" in
      let x = var "x" 8 and prev = var "prev" 1 and k = var "k" 8 and t = var "t" 16 and c = var "c" 16 in
      let slo_high = is_high slo in
      (* MA's half period: the clock's phases and the release's deadline (core_time's bound) *)
      let need_half = require ma_half ~lo:8 ~hi:300 bad_param in
      let enc = coder ~idle:High ~msb:true ~read_from:slo (Lib_clocked.clock_out ~stretch ~sample:Fall ~t_low:(R ma_half) ~t_high:(R ma_half) ma) in
      let rx ?(last = false) n = Word { v = K 0; n; drive = false; read = true; check = `No; rep = false; last; raw = false; alt = false } in
      let wide = Op (Ltu, K 16, R nbits) in
      (* the encoder ready (SSI: t_m over; BiSS: the timeout over) *)
      let ready l = Wait ([ (Level slo_high, None) ], Some (Within (us 100), Some l)) in
      (* to the release: the last read word's low phase, then MA high *)
      let release = [ Stamp t; Set (t, R t +: R ma_half); Wait ([], Some (At_t t, None)) ] in
      (* the lead word put (and queued ahead); [check] after its Get (x):
         the position's words, then the tail (x) *)
      let frame ~check ~tail =
        [ If (wide, [ Put (ma, rx (R nbits -: K 16), None) ], [ Put (ma, rx (R nbits), None) ]); Get (ma, x, 1) ]
        @ check
        @ [ If (wide, [ Put (ma, rx (K 16), None); Get (ma, hi, 16) ], [ Set (hi, K 0) ]); Put (ma, rx ~last:true (K tail), None); Get (ma, lo, 16); Get (ma, x, tail) ]
        @ release
      in
      (* Gray to binary over 32 bits: each word's prefix XOR, the low word
         flipped by the high word's parity (its decoded bit 0) *)
      let dec r = List.map (fun s -> Set (r, R r ^: (R r >>: s))) [ 1; 2; 4; 8 ] in
      let from_gray = If (R gray, dec hi @ dec lo @ [ Set (lo, R lo ^: (K 0 -: bit (R hi) 0)); delay 20 ], []) in
      let read_ssi =
        { tr_name = "read_ssi";
          blocks =
            [ { name = "s:go";
                body =
                  need_half @ [ Config (ma, enc); ready "s:busy"; Put (ma, rx (K 1), None) ]
                  @ frame ~check:[ If (R x ==: K 0, release @ [ Abort (`Port ma); End (Some busy) ], []) ] ~tail:1
                  @ [ If (R x <>: K 0, [ End (Some no_encoder) ], []); from_gray; End None ] };
              { name = "s:busy"; body = [ End (Some busy) ] } ] }
      in
      (* BiSS C: [bad e] ends on error e, [deliver] after a good frame *)
      let biss ?(need = need_half) ~pre ~bad ~deliver () =
        let l s = pre ^ s in
        let fail e = l (Printf.sprintf "fail%d" e) in
        [ { name = l "Entry"; body = need };
          { name = l "Request"; body = [ Config (ma, enc); ready (fail busy); Set (k, R max_ack); Set (prev, K 1); If (R k ==: K 0, [ Goto (fail no_start) ], []); Put (ma, rx (K 1), None) ] };
          (* the Start: Ack's last 0, then 1 *)
          { name = l "hunt";
            body =
              [ Put (ma, rx (K 1), None); Get (ma, x, 1); If (Op (Andn, R x, R prev), [ Goto (l "found") ], []); Set (prev, R x); Set (k, R k -: K 1);
                If (R k <>: K 0, [ Goto (l "hunt") ], []) ]
              (* none in max_ack bits: the next bit (queued) cut in its high phase *)
              @ release @ [ Abort (`Port ma); Goto (fail no_start) ] };
          (* CDS (queued ahead), the position, nE nW ~CRC6; the CRC over the 32-bit position
             (its leading zeros leave a zero CRC as it is) and nE nW, then
             the received CRC (inverted back): 0 if it matches *)
          { name = l "found";
            body =
              frame ~check:[] ~tail:8
              @ [ Set (c, K 0); Crc (c, None, crc6, R hi >>: 8, 8); Crc (c, None, crc6, R hi, 8); Crc (c, None, crc6, R lo >>: 8, 8); Crc (c, None, crc6, R lo, 8); Crc (c, None, crc6, R x ^: K 0x3F, 8);
                  If (R c <>: K 0, [ Goto (fail crc_error) ], []);
                  If (bit (R x) 7 ==: K 0, [ Goto (fail encoder_error) ], []);
                  Set (warning, bit (R x) 6 ^: K 1);
                  (* the slave's timeout: SLO low, then high *)
                  Wait ([ (Level slo_high, None) ], Some (Within (us 100), Some (fail no_timeout))); delay 12 ]
              @ deliver }
        ]
        @ List.map (fun e -> { name = fail e; body = bad e }) [ busy; no_start; crc_error; encoder_error; no_timeout ]
      in
      let hold = [ Stamp t; Set (t, R t +: R interval); Wait ([], Some (At_t t, None)) ] in
      let read_biss = { tr_name = "read_biss"; blocks = biss ~pre:"b:" ~bad:(fun e -> [ End (Some e) ]) ~deliver:[ End None ] () } in
      (* samples: 0 or the error's index + 1 (bits 33..35), warning (32), position (0..31), low word first *)
      let poll_biss =
        { tr_name = "poll_biss";
          blocks =
            biss ~need:(need_half @ require interval ~lo:64 ~hi:30000 bad_param) ~pre:"p:"
              ~bad:(fun e -> [ Push (samples, K 0); Push (samples, K 0); Push (samples, K ((e + 1) lsl 1)) ] @ hold @ [ Goto "p:Request" ])
              ~deliver:([ Push (samples, R lo); Push (samples, R hi); Push (samples, R warning) ] @ hold @ [ Goto "p:Request" ])
              () }
      in
      [ read_ssi; read_biss; poll_biss ])
