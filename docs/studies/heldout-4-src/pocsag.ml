(* POCSAG pager code (ITU-R Recommendation M.584-2, "Codes and formats
   for radio paging", Annex 1: Radiopaging Code No. 1).

   SPEC CAVEAT: M.584-2 was not at hand; the values are from memory of
   it, marked [M.584 (mem)].

   - Rates [M.584 (mem) 1]: 512, 1200 (and 2400) bit/s, NRZ on the
     demodulated data line (the FSK receiver's output; 1 = high here).
     512 bit/s = 117187.5 cycles: 117187 (-4 ppm); 1200 = 50000 exactly.
     The bit time is the param [div] (the bench also runs it fast).
   - Preamble [M.584 (mem) 4.1]: at least 576 bits of reversals 1010...
   - Batches [M.584 (mem) 4.2]: a synchronisation codeword 0x7CD215D8,
     then 8 frames of 2 codewords (16 codewords); batches follow back to
     back until the transmission ends.
   - Codewords [M.584 (mem) 4.3-4.5], 32 bits sent bit 1 (MSB) first:
     bit 1 the flag (0 address, 1 message); an address codeword: bits
     2-19 the address's 18 high bits, 20-21 the function bits; a message
     codeword: bits 2-21 20 message bits; then bits 22-31 the BCH(31,21)
     check bits, generator x^10 + x^9 + x^8 + x^6 + x^5 + x^3 + 1 (the
     remainder of the 21 bits times x^10), and bit 32 even parity over
     the 31 bits. The idle codeword 0x7A89C197 fills unused codewords.
   - Addressing [M.584 (mem) 4.4]: a pager's 21-bit address: its 3 low
     bits are the frame (0..7) its address codewords may be sent in; the
     message codewords follow it (also across a sync codeword) until the
     next address or idle codeword.
   - Decoding [M.584 (mem), the code's properties]: the BCH code has
     distance 5 with the parity bit 6: a decoder may correct 1 or 2 bit
     errors; this one corrects 1 (and a parity-bit error) and reports
     the rest.

   Two programs: the transmitter (the partner: preamble, batches of the
   host's codewords, BCH and parity by [crc] items) and the decoder (a
   pager: sync hunt, per codeword the syndrome in steps, single-error
   correction by a table of the 31 single-error syndromes, the address
   filter, the message codewords to the host). *)
open Protodsl.Proto

let sync = 0x7CD215D8
let idle = 0x7A89C197
let gpoly = 0x769 (* x^10 + x^9 + x^8 + x^6 + x^5 + x^3 + 1 [M.584 (mem)] *)
let bit_1200 = 50_000
let bit_512 = 117_187
let preamble_bits = 576 (* at least [M.584 (mem)] *)
let min_div = (match Sys.getenv_opt "POCSAG_MIN" with Some s -> int_of_string s | None -> 4000) (* the shortest bit time the build checks *)

(* ---------------- transmitter ---------------- *)

let%pin pg_out = output
let%param div = bits 17 (* bit time, cycles *)
let%param batches = bits 8
let tx_line = line ~tx:pg_out ~idle:low (Timing.period (cycles_of ~min:(cycles min_div) div))

(* per codeword: flag @ 20 bits (the idle codeword is its own 21 bits) *)
let%from_host tx_cw = bits 21 ~depth:32

let codeword = crc ~width:1 ~poly:1 [ crc ~width:10 ~poly:(gpoly land 0x3FF) [ stream tx_cw ] ]

let max_batches = 2 (* 4 is 1254 program words, over the 1024-word SRAM *)

(* One send: a run between two sends on the barrel is late at any bit
   time (results, gap: junction), so the preamble and up to
   [max_batches] batches are one frame, each batch after the first
   behind an in-frame test of [batches] *)
let batch_items = reserved (of_int ~width:32 sync) :: List.init 16 (fun _ -> codeword)

let%transaction transmit =
  [ send tx_line
      (List.init (preamble_bits / 16) (fun _ -> reserved (of_int ~width:16 0xAAAA))
      @ batch_items
      @ List.init (max_batches - 1) (fun i -> branch (batches >=:. i + 2) batch_items)) ]

let%process pocsag_tx = [ transmit ]
let%program pocsag_tx_board = chip [ place pocsag_tx [ pg_out => uo 0 ] ]

(* ---------------- decoder ---------------- *)

let%pin pg_in = input
let%param addr = bits 21 (* the pager's address (RIC) *)
let rx_line = line ~rx:pg_in (Timing.period (cycles_of ~min:(cycles min_div) div))

(* kind(2) @ status(2) @ data(20): kind 1 our address (data: the 18
   address bits @ the function bits), 2 a message codeword (its 20 bits),
   3 the message ended (an address or idle codeword, or no sync codeword);
   status 0 clean, 1 corrected, 2 uncorrectable (sent on as is) *)
let%to_host rx_out = bits 24 ~depth:16
let%var cw = bits 32 and s = bits 31 and par = bits 32 and k = bits 4 and inmsg = bits 1 and st = bits 2 and fixed = bits 1

(* the syndrome of a single error at codeword bit j + 1 (x^j mod g),
   j = 0..30 (bit 0 of [cw] is the parity) *)
let single_syndromes =
  let rec rem v = if v < 0x400 then v else (let d = ref 0 in while v lsr (!d + 1) >= 0x400 do incr d done; rem (v lxor (gpoly lsl !d))) in
  List.init 31 (fun j -> rem (1 lsl j))

let%table syn_t = table ~width:10 single_syndromes
let%var j = bits 5 and pos = bits 5 and mask = bits 32

let out kind data = push rx_out (of_int ~width:2 kind @: st @: data)
let end_msg = branch inmsg [ inmsg := gnd; out 3 (zero 20) ]

type rst = Hunt | Word | Sync

let%transaction decode =
  [ machine Hunt (function
      | Hunt ->
          [ end_msg;
            (* the hunt pattern is at most 16 bits: the sync codeword's high
               half, then its low half as an expected value *)
            receive ~hunt:(of_int ~width:16 (sync lsr 16)) rx_line [ expect (of_int ~width:16 (sync land 0xFFFF)) ~else_:[ goto Hunt ] ];
            k := zero 4;
            goto Word ]
      | Word ->
          [ receive rx_line [ field cw ];
            (* syndrome: bits 31..1 as a polynomial (bit 31 = x^30) mod g *)
            s := cw.:[31, 1];
            loop (of_int ~width:5 21) [ branch s.:(30) [ s := s ^: of_int ~width:31 (gpoly lsl 20) ]; s := s.:[29, 0] @: gnd ];
            (* the remainder is s[30:21]; parity: the 32 bits' XOR *)
            par := cw;
            par := zero 16 @: (par.:[31, 16] ^: par.:[15, 0]);
            par := zero 24 @: (par.:[7, 0] ^: par.:[15, 8]);
            par := zero 28 @: (par.:[7, 4] ^: par.:[3, 0]);
            par := zero 30 @: (par.:[3, 2] ^: par.:[1, 0]);
            st := zero 2;
            branch (s.:[30, 21] <>:. 0)
              [ fixed := gnd;
                loop ~index:j (of_int ~width:5 31)
                  [ branch (s.:[30, 21] ==: syn_t.%(j)) [ pos := j; fixed := vdd ] ];
                branch fixed [ mask := log_shift sll (of_int ~width:32 2) pos; cw := cw ^: mask ];
                (* a single error flips the parity too *)
                st := mux2 (fixed &: (par.:(1) ^: par.:(0))) (of_int ~width:2 1) (of_int ~width:2 2) ]
              ~else_:[ branch (par.:(1) ^: par.:(0)) [ st := of_int ~width:2 1 (* the parity bit *) ] ];
            branch (st ==:. 2)
              [ branch inmsg [ out 2 cw.:[30, 11] ] ]
              ~else_:
                [ branch (cw ==:. idle) [ end_msg ]
                    ~else_:
                      [ branch cw.:(31)
                          [ branch inmsg [ out 2 cw.:[30, 11] ] ]
                          ~else_:
                            [ end_msg;
                              fixed := cw.:[30, 15] ==: addr.:[20, 5];
                              fixed := fixed &: (cw.:[14, 13] ==: addr.:[4, 3]);
                              branch (fixed &: (k.:[3, 1] ==: addr.:[2, 0])) [ inmsg := vdd; out 1 cw.:[30, 11] ] ] ] ];
            k := k +:. 1;
            branch (k ==:. 0) [ goto Sync ];
            goto Word ]
      | Sync -> [ receive rx_line [ expect (of_int ~width:32 sync) ~else_:[ goto Hunt ] ]; goto Word ]) ]

let%process pocsag_rx = [ decode ]
let%program pocsag_rx_board = chip [ place pocsag_rx [ pg_in => ui 0 ] ]

let%program pocsag_loop_board = chip [ place pocsag_tx [ pg_out => uo 0 ]; place pocsag_rx [ pg_in => ui 0 ] ]

let programs = [ ("pocsag_tx_board", pocsag_tx_board); ("pocsag_rx_board", pocsag_rx_board); ("pocsag_loop_board", pocsag_loop_board) ]
