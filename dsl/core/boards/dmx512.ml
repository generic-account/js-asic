(* dsl/fanout/dmx512.ml (DMX512-A, ANSI E1.11, through an RS-485
   transceiver: a transmitter and a receiver) in the core. 250 kbit/s:
   240 cycles a bit; a slot is a character of 11 bits (start 0, 8 data
   LSB first, 2 stop bits). Host names as the old file's: transmitter:
   params break_extra mab_extra, FIFOs tx_lengths tx_slots, pins dmx_tx
   dmx_de, transaction transmit (fail Bad_length 0, Bad_param 1: W5d,
   break_extra or mab_extra past 27000, so the BREAK's and the MAB's
   deadlines stay within Window.at_t's 2^15: Lib.require); receiver: params
   first_slot footprint start_code, FIFOs rx_slots rx_status, pin dmx_rx,
   transaction receive_packets (status codes Packet 0, Framing_error 1,
   Short_mab 2, No_data 3, Other_code 4, in bits 15..12).

   Changes from the old file, none on the wire:
   - the transmitter pops each slot as it sends it (the old one waited
     until the whole packet was queued: the core's channels have no
     level threshold); a host that runs late leaves a mark between
     slots, which E1.11 allows (MTBS);
   - BREAK and MAB are levels timed exactly from a stamp (Put At:
     break_extra and mab_extra at most 60000 cycles), the packet's
     1204 us break-to-break minimum a cascade of two held entries on a
     soft flag set at each BREAK;
   - the receiver's 1 s idle timeout is counted in software: 1 ms ticks
     (a deadline on each of its waits), reset by a fall (waiting) or a
     slot (reading): no condition unit counter can hold 60M cycles. *)
open Jscore
open Core
open Lib
open Lib_async

let bit = 240
let ms = 60_000

let transmitter () =
  let tx = pin "dmx_tx" and de = pin "dmx_de" in
  proc "transmitter" [ (tx, `Out); (de, `Out) ] (fun () ->
      let break_extra = param "break_extra" 16 and mab_extra = param "mab_extra" 16 in
      let tx_lengths = chan ~to_host:false "tx_lengths" and tx_slots = chan ~depth:32 ~to_host:false "tx_slots" in
      let length = var "length" 16 and b = var "b" 8 and t = var "t" 16 in
      let since_break = flag "since_break" in
      let gap_ok = stable_long (Sflag since_break) 72_240 (* 1204 us *) in
      let c = code "init" in
      emit c
        (require break_extra ~hi:27000 1 @ require mab_extra ~hi:27000 1);
      emit c
        [ Config (tx, coder ~idle:High (rate (K (bit / 2)) (K (bit / 2))));
          Config (de, coder ~idle:Low (rate (K 1) (K 1)));
          Put (de, Seg { level = `High; len = K 0 }, None);
          Set (since_break, K 1) ];
      label c "packet";
      emit c
        ([ Pop (tx_lengths, length);
          If (Op (Ltu, K 512, R length), [ End (Some 0) ], []);
          (* the START code (before the BREAK: its Put is timed) *)
          Pop (tx_slots, b);
          Wait ([ (Level gap_ok, None) ], None);
          (* the BREAK from t, exactly: low until the MAB, high until the START code *)
          Stamp t;
          Set (t, Op (Add, R t, K at_margin));
          Put (tx, Seg { level = `Low; len = K 0 }, Some t);
          (* since_break restarts (low a cycle) *)
          Set (since_break, K 0);
          delay 1;
          Set (since_break, K 1) ]
        @ after t (Op (Add, R break_extra, K 5520 (* 92 us *)))
        @ [ Put (tx, Seg { level = `High; len = K 0 }, Some t) ]
        @ after t (Op (Add, R mab_extra, K 720 (* 12 us *))));
      (* the START code at t, then the slots *)
      let w, n = char_word ~stop:2 (R b) in
      emit c [ Put (tx, tx_word ~last:true w n, Some t) ];
      label c "slot";
      emit c [ If (Op (Eq, R length, K 0), [ Goto "packet" ], []); Pop (tx_slots, b); Put (tx, tx_word ~last:true w n, None); Set (length, Op (Sub, R length, K 1)); Goto "slot" ];
      [ { tr_name = "transmit"; blocks = blocks c } ])

let receiver () =
  let rx = pin "dmx_rx" in
  proc "receiver" [ (rx, `In) ] (fun () ->
      let first_slot = param "first_slot" 16 and footprint = param "footprint" 16 and start_code = param "start_code" 8 in
      let rx_slots = chan ~depth:32 ~to_host:true "rx_slots" and rx_status = chan ~to_host:true "rx_status" in
      let slot_no = var "slot_no" 16 and last_slot = var "last_slot" 16 and w = var "w" 16 and active = var "active" 1 and quiet = var "quiet" 16 in
      (* a low of 88 us is a BREAK, at any point *)
      let break_seen = stable_long ~f:(fun a _ _ _ -> not a) (Spin rx) 5280 in
      let high = is_high rx and low = is_low rx and fall = falls rx in
      let report code x = Push (rx_status, Op (Or, K (code lsl 12), x)) in
      let seen = Ext (R slot_no, 0, 12) in
      let arm = [ Abort (`Cond break_seen); On [ (Fired break_seen, "Mab") ] ] in
      (* a wait on [evs] in 1 ms ticks: [k] the block that waits *)
      let ticking k evs = [ Wait (evs, Some (Within ms, Some (k ^ "_t"))) ] in
      let tick k = { name = k ^ "_t"; body = tick_body ~count:quiet ~limit:1000 ~over:"Timeout" k } in
      (* a slot read: its stop bit 1, else Low_stop *)
      let take k = ticking k [ (Result rx, None) ] @ [ Get (rx, w, 10); Set (quiet, K 0); If (Op (Eq, char_stop w, K 0), [ Goto "Low_stop" ], []) ] in
      let idle = [ Abort (`Port rx); Set (active, K 0); Goto "Waiting" ] in
      [ { tr_name = "receive_packets";
          blocks =
            [ { name = "init";
                body =
                  [ Config (rx, coder ~start_on:Fall (rate (K (bit / 2)) (K (bit / 2))));
                    Set (active, K 0); Set (quiet, K 0); Set (last_slot, Op (Add, R first_slot, R footprint)) ]
                  @ arm };
              { name = "Waiting"; body = (Abort (`Cond fall) :: ticking "Waiting" [ (Fired fall, Some "Waiting_f") ]) };
              { name = "Waiting_f"; body = [ Set (quiet, K 0); Goto "Waiting" ] };
              tick "Waiting";
              { name = "Timeout"; body = [ Abort (`Port rx); report 3 (Op (And, seen, Op (Sub, K 0, R active))); Set (active, K 0); Goto "Waiting" ] };
              { name = "Mab";
                body =
                  [ Abort (`Port rx); If (R active, [ report 0 seen ], []); Set (active, K 0); Set (slot_no, K 0); Set (quiet, K 0) ]
                  @ arm
                  @ [ Wait ([ (Level high, None) ], None) (* the BREAK ends *);
                      (* the slots' reads, each from its start bit's fall (queued now: a MAB is as short as 8 us) *)
                      Put (rx, rx_word ~rep:true 10, None);
                      (* a MAB of 8 us is legal: its start bit falls 480 cycles after the rise *)
                      Wait ([ (Level low, Some "Short_mab") ], Some (Within 477, Some "Start")) ] };
              { name = "Short_mab"; body = report 2 (K 0) :: idle };
              { name = "Start"; body = take "Start" @ [ If (Op (Ne, char_data w, R start_code), report 4 (char_data w) :: idle, []); Set (active, K 1); Goto "Slot" ] };
              tick "Start";
              { name = "Slot";
                body =
                  take "Slot"
                  @ [ Set (slot_no, Op (Add, R slot_no, K 1));
                      If (Op (Geu, R slot_no, R first_slot), [ If (Op (Ltu, R slot_no, R last_slot), [ Push (rx_slots, char_data w) ], []) ], []);
                      If (Op (Eq, R slot_no, K 512), report 0 seen :: idle, []);
                      Goto "Slot" ] };
              tick "Slot";
              (* a BREAK starts as a slot of 0s with a stop bit 0: a framing error if the line goes high before 88 us *)
              { name = "Low_stop"; body = [ Abort (`Port rx); Wait ([ (Level high, None) ], None); report 1 seen ] @ idle } ] } ])
