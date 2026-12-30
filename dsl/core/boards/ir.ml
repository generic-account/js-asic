(* NEC infrared in the core: dsl/fanout/ir_nec.ml (bench:
   t_fanout_pulse.ml ir_nec, ir_nec_bad_inverse), with the old host
   names. 60 MHz.

   Transmitter: the carrier as bits, as the old board writes it: an NRZ
   line of 526-cycle bits, a carrier period 1 0 0 (1578 cycles, 38.02 kHz,
   1/3 duty); a mark is n periods (15-bit words of 5 periods), a space n
   zero bits as low segments. The 108 ms period (start to start) is the
   line's: the low segments after a frame fill it (its length is known:
   a 1 bit is 67328 cycles longer than a 0).

   Receiver: the old board's elapsed-time windows as a chain of deadline
   Waits on the pin's levels (each window's bound one Wait's deadline);
   the data bits as the old pulses line reads them: from a rise (a mark's
   end), the level 50625 cycles (843.75 us) later is the bit; a space
   held 2.25 ms in the frame is an error (the old [broken]). *)
open Jscore
open Core
open Lib

let carrier = 0b100100100100100 (* 5 periods, the first bit first (MSB) *)

(* low for n cycles, then on to the next block: segments of 4095 counted
   in c, the rest (4095 .. 8190) as two (so the item after it has time to
   be put) *)
let low_blocks pn c name n =
  if n <= 8190 then [ { name; body = hold_for pn ~level:`Low n } ]
  else
    let q = (n / 4095) - 1 in
    [ { name; body = [ Set (c, K q) ] };
      { name = name ^ "_l"; body = [ Put (pn, Seg { level = `Low; len = K 4095 }, None); Set (c, Op (Sub, R c, K 1)); If (Op (Ne, R c, K 0), [ Goto (name ^ "_l") ], []) ] };
      { name = name ^ "_r"; body = hold_for pn ~level:`Low (n - (4095 * q)) } ]

let ir_tx () =
  let ir_out = pin "ir_out" in
  proc "ir_tx" [ (ir_out, `Out) ] (fun () ->
      let tx_extended = param "tx_extended" 1 in
      let lo = var "lo" 16 and hi = var "hi" 16 and reps = var "reps" 8 and d0 = var "d0" 16 and d1 = var "d1" 16 and k = var "k" 7 and b = var "b" 1 and n = var "n" 6 in
      let c = var "c" 16 in
      let tx_cmd = chan ~to_host:false ~depth:32 "tx_cmd" in
      let bit = 526 in
      let low = low_blocks ir_out c in
      let word n = Put (ir_out, tx_word (K (carrier lsr (15 - n))) n, None) in
      (* a mark of p periods: k counts 5-period words; the block loops on itself *)
      let mark name p = { name; body = [ Set (k, Op (Add, R k, K 1)); word 15; If (Op (Ne, R k, K (p / 5)), [ Goto name ], []); word (3 * (p mod 5)); Set (k, K 0) ] } in
      let lead = 342 * 3 * bit and stop = 21 * 3 * bit and sp0 = 64 * bit and sp1 = 192 * bit and period = 6_480_000 in
      (* the next data bit (d0 first, LSB first) into b *)
      let shift = [ Set (b, Ext (R d0, 0, 1)); Set (d0, Op (Or, Op (Shr, R d0, K 1), Op (Shl, Ext (R d1, 0, 1), K 15))); Set (d1, Op (Shr, R d1, K 1)) ] in
      (* addr_lo, then the extended address's high byte or ~addr_lo; cmd, ~cmd *)
      let data =
        [ Set (d0, Op (Or, Ext (R lo, 8, 8), Op (Shl, Op (Xor, Ext (R lo, 8, 8), K 0xFF), K 8)));
          If (R tx_extended, [ Set (d0, Op (Or, Ext (R lo, 8, 8), Op (Shl, Ext (R hi, 0, 8), K 8))) ], []);
          Set (d1, Op (Or, Ext (R lo, 0, 8), Op (Shl, Op (Xor, Ext (R lo, 0, 8), K 0xFF), K 8))) ]
      in
      [ { tr_name = "send_nec";
          blocks =
            [ { name = "start"; body = [ Config (ir_out, coder ~idle:Low ~msb:true (rate (K (bit / 2)) (K (bit - (bit / 2))))); Set (k, K 0) ] };
              { name = "Tx_next"; body = [ Pop (tx_cmd, lo); Pop (tx_cmd, hi); Set (reps, Ext (R hi, 8, 8)) ] @ data };
              mark "Lead" 342 ]
            @ low "Lead_sp" (513 * bit)
            @ [ { name = "Bits"; body = [ Set (n, K 0) ] };
                mark "Bit" 21;
                { name = "Bit_sp"; body = shift @ [ If (R b, [ Goto "Bit_1" ], []) ] } ]
            @ [ { name = "Bit_0"; body = hold_for ir_out ~level:`Low sp0 @ [ Goto "Bit_next" ] } ]
            @ low "Bit_1" sp1
            @ [ { name = "Bit_next"; body = [ Set (n, Op (Add, R n, K 1)); If (Op (Ne, R n, K 32), [ Goto "Bit" ], []) ] };
                mark "Stop" 21 ]
            (* the period's rest (start to start): the frame with every bit
               a 1 leaves [rest1]; each 0 bit is sp1 - sp0 shorter *)
            @ low "Fill" (period - (lead + (513 * bit) + (32 * (stop + sp1)) + stop))
            @ [ { name = "Fill_bits"; body = data @ [ Set (n, K 0) ] };
                { name = "Fill_bit"; body = shift @ [ If (R b, [ Goto "Fill_next" ], []) ] } ]
            @ low "Fill_0" (sp1 - sp0)
            @ [ { name = "Fill_next"; body = [ Set (n, Op (Add, R n, K 1)); If (Op (Ne, R n, K 32), [ Goto "Fill_bit" ], []) ] };
                { name = "Tx_wait"; body = [ If (Op (Eq, R reps, K 0), [ Goto "Tx_next" ], []) ] };
                mark "Tx_repeat" 342 ]
            @ low "Rep_sp" (257 * bit)
            @ [ mark "Rep_stop" 21 ]
            @ low "Rep_fill" (period - (lead + (257 * bit) + stop))
            @ [ { name = "Rep_end"; body = [ Set (reps, Op (Sub, R reps, K 1)); Goto "Tx_wait" ] } ] } ])

(* rx_events: status(2) addr(16) cmd(8), as 2 words (low first): the
   low word addr_lo:cmd for a Frame (the payload's low 16 bits) *)
let ir_rx () =
  let ir_in = pin "ir_in" in
  proc "ir_rx" [ (ir_in, `In) ] (fun () ->
      let rx_extended = param "rx_extended" 1 in
      let lo = var "lo" 16 and hi = var "hi" 16 and n = var "n" 6 and b = var "b" 1 in
      let lp_lo = var "lp_lo" 16 and lp_hi = var "lp_hi" 8 and has_last = var "has_last" 1 in
      let rx_events = chan ~to_host:true ~depth:32 "rx_events" in
      let high = is_high ir_in and low = is_low ir_in in
      let event status ~hi8 ~lo16 = [ Push (rx_events, lo16); Push (rx_events, Op (Or, K (status lsl 8), hi8)) ] in
      let w ev d l = Wait ([ (Level ev, l) ], Some (Within d, None)) in
      let w_else ev d l = Wait ([ (Level ev, None) ], Some (Within d, Some l)) in
      let addr_lo = Ext (R lo, 0, 8) and addr_hi = Ext (R lo, 8, 8) and cmd = Ext (R hi, 0, 8) and cmd_inv = Ext (R hi, 8, 8) in
      let ok1 = var "ok1" 1 in
      let ok = [ Set (ok1, Op (Eq, addr_hi, Op (Xor, addr_lo, K 0xFF))); Set (ok1, Op (Or, R ok1, R rx_extended)); Set (b, Op (Eq, cmd_inv, Op (Xor, cmd, K 0xFF))); Set (ok1, Op (And, R ok1, R b)) ] in
      [ { tr_name = "receive_nec";
          blocks =
            [ { name = "Rx_idle"; body = [ Wait ([ (Level high, None) ], None); w_else low 9_000_000 "Rx_quiet"; Goto "Leader" ] };
              { name = "Rx_quiet"; body = [ Set (has_last, K 0); Goto "Rx_idle" ] };
              (* the leader mark: 7.5 .. 10.5 ms; a shorter one is noise *)
              { name = "Leader"; body = [ w high 450_000 (Some "Rx_idle"); w_else high 180_000 "Rx_idle";
                (* the space: < 1.7 ms an error; to 3.0 ms a repeat; to 3.5 ms an error; to 5.5 ms data *)
                w low 102_000 (Some "Frame_err"); w low 78_000 (Some "Repeat_stop"); w low 30_000 (Some "Frame_err"); w_else low 120_000 "Frame_err"; Set (n, K 0) ] };
              (* in the first data mark: 32 bits, LSB first, into lo : hi *)
              { name = "Data";
                body =
                  [ Wait ([ (Level high, None) ], None);
                    delay 50_625;
                    Set (b, Ev (Level high));
                    (* a 1: the space goes on; held 2.25 ms from the rise it is broken *)
                    If (R b, [ w_else low (135_000 - 50_625) "Frame_err" ], []);
                    Set (lo, Op (Or, Op (Shr, R lo, K 1), Op (Shl, Ext (R hi, 0, 1), K 15)));
                    Set (hi, Op (Or, Op (Shr, R hi, K 1), Op (Shl, R b, K 15)));
                    Set (n, Op (Add, R n, K 1));
                    If (Op (Ne, R n, K 32), [ Goto "Data" ], []);
                  ] @ ok @ [
                    If (R ok1,
                        [ Set (lp_lo, Op (Or, Op (Shl, addr_lo, K 8), cmd)); Set (lp_hi, Op (And, R rx_extended, K 1)); If (R rx_extended, [ Set (lp_hi, addr_hi) ], []);
                          Set (has_last, K 1) ] @ event 0 ~hi8:(R lp_hi) ~lo16:(R lp_lo) @ [ Goto "Rx_idle" ],
                        [ Set (has_last, K 0) ] @ event 2 ~hi8:addr_hi ~lo16:(Op (Or, Op (Shl, addr_lo, K 8), cmd)) @ [ Goto "Rx_idle" ]) ] };
              (* a repeat's stop mark: 300 .. 850 us *)
              { name = "Repeat_stop";
                body =
                  [ w high 18_000 (Some "Frame_err"); w_else high 33_000 "Frame_err";
                    If (R has_last, event 1 ~hi8:(R lp_hi) ~lo16:(R lp_lo) @ [ Goto "Rx_idle" ], event 3 ~hi8:(K 0) ~lo16:(K 0) @ [ Goto "Rx_idle" ]) ] };
              { name = "Frame_err"; body = [ Set (has_last, K 0) ] @ event 3 ~hi8:(K 0) ~lo16:(K 0) @ [ Goto "Rx_idle" ] } ] } ])
