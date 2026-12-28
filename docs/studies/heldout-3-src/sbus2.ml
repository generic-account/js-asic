(* Futaba S.BUS2 telemetry sensor: listens to the receiver's S.BUS2
   frames and answers in its telemetry slot.

   Futaba publishes no S.BUS2 specification; the numbers here are the
   ones the open implementations document (the S.BUS2 telemetry notes
   used by e.g. the "SBUS2-Telemetry" Arduino library and OpenTX/
   multiprotocol sources), as I recall them:
   - line: 100 kbaud, 8 data bits, even parity, 2 stop bits, INVERTED
     (idles low; a start bit is high; a data 1 is low), one wire,
     half duplex: the receiver drives its frame, a sensor drives only its
     own slot;
   - S.BUS frame, 25 bytes back to back: 0F | 22 bytes of 16 channels x
     11 bits | flags | end byte. S.BUS2's end byte selects the slot group
     answered after this frame: 04 slots 0-7, 14 slots 8-15, 24 slots
     16-23, 34 slots 24-31;
   - telemetry: 8 slots; slot k of the group starts 2000 us + k x 660 us
     after the end of the frame (the last stop bit of the end byte); a
     slot is 3 bytes (3 x 120 us = 360 us): the slot ID, then 2 data
     bytes. Slot IDs: slot s is bitrev5(s) << 3 | 3 (03 83 43 C3 23 A3
     63 E3 13 ... for 0, 1, 2, ...).

   Pins: one wire through a buffer: sb_rx reads it, sb_tx drives it while
   sb_oe is high (the sensor's slot only). 100 kbaud = 600 cycles a bit. *)
open Protodsl.Proto

let%pin sb_rx = input
let%pin sb_tx = output and sb_oe = output

(* GAP (G-INV): no inverted line and no [chars] on one; the characters
   are raw NRZ frames on a line that idles low: start (wire 1), 8 data
   bits inverted, the inverted even parity, 2 stop bits (wire 0). *)
let rx_line = line ~rx:sb_rx ~bit_order:Lsb_first (Timing.period (us 10))
let tx_line = line ~tx:sb_tx ~idle:low ~bit_order:Lsb_first (Timing.period (us 10))

let%param my_slot = bits 5 (* 0..31 *)
let%from_host tele = bits 16 (* the value to report: the latest word; kept until another comes *)
let%to_host events = bits 8

let%var raw = bits 8 and par = bits 1 and n = bits 5 and value = bits 16 and gap = bits 1
let%var delay = bits 20 and id = bits 8

let parity8 b = reduce ~f:( ^: ) (List.init 8 (fun i -> b.:[i, i]))

type ev = Frame | Answered | Bad_end | Lost

let report e = push events (code e ~width:8)

(* one character as read: the receive starts as the engine sees the start
   bit's rise, so its grid puts each read mid-bit *)
let rx_char ~else_ =
  seq
    [ wait (rises sb_rx);
      receive rx_line [ expect vdd ~else_ (* start *); field raw; field par; expect gnd ~else_ (* first stop *) ] ]

let tx_char b = [ reserved vdd; field (~:b); field (~:(parity8 b)); reserved gnd; reserved gnd ]

(* the slot ID byte: bitrev5(slot) << 3 | 3 *)
let slot_id = concat_msb [ my_slot.:[0, 0]; my_slot.:[1, 1]; my_slot.:[2, 2]; my_slot.:[3, 3]; my_slot.:[4, 4]; of_int ~width:3 3 ]

(* frame end to the slot's first start bit: 2000 us + k x 660 us, and the
   15 us of the frame still to come when the end byte's receive ends (at
   its first stop bit's read, 5 us into it). GAP (G-ANCHOR):
   the run between the receive and the hold costs too (here ~10 cycles);
   it is not subtracted, so the slot is that late. *)
let slot_delay k = (2000 + (660 * k) + 15) * 60

type st = Sync | Header | Body | End

let sensor = function
  | Sync ->
      [ (* the inter-frame gap: a frame starts after >= 1 ms of idle (slots
           are 300 us apart, and no slot ID is 0F) *)
        wait (stable (is sb_rx low) ~for_:(us 1000));
        goto Header ]
  | Header ->
      [ rx_char ~else_:[ goto Sync ];
        branch (~:raw <>:. 0x0F) [ goto Sync ];
        n := of_int ~width:5 23;
        goto Body ]
  | Body ->
      [ (* bytes come back to back: a gap of a character time is a lost frame *)
        wait (rises sb_rx) ~timeout:(us 240) ~else_:[ report Lost; goto Sync ];
        receive rx_line [ expect vdd ~else_:[ goto Sync ]; field raw; field par; expect gnd ~else_:[ goto Sync ] ];
        n := n -:. 1;
        branch (n <>:. 0) [ goto Body ];
        goto End ]
  | End ->
      [ wait (rises sb_rx) ~timeout:(us 240) ~else_:[ report Lost; goto Sync ];
        receive rx_line [ expect vdd ~else_:[ goto Sync ]; field raw; field par; expect gnd ~else_:[ goto Sync ] ];
        (* end bytes 04 14 24 34: the group in bits 5..4 *)
        branch ((~:raw &:. 0xCF) <>:. 0x04) [ report Bad_end; goto Sync ];
        report Frame;
        branch ((~:raw).:[5, 4] <>: my_slot.:[4, 3]) [ goto Sync ];
        delay := mux my_slot.:[2, 0] (List.init 8 (fun k -> of_int ~width:20 (slot_delay k)));
        branch (has_data tele) [ pop tele ~into:value ];
        id := slot_id;
        hold (cycles_of delay);
        drive sb_oe high;
        send tx_line (tx_char id @ tx_char value.:[15, 8] @ tx_char value.:[7, 0]);
        drive sb_oe low;
        report Answered;
        goto Sync ]

let%transaction serve = [ machine Sync sensor ]
let%process sbus2_sensor = [ serve ]

let%program sbus2_board =
  chip [ place sbus2_sensor [ sb_rx => ui 0; sb_tx => uo 0; sb_oe => uo 1 ]; place sbus2_sensor [ sb_rx => ui 1; sb_tx => uo 2; sb_oe => uo 3 ] ]

let programs = [ ("sbus2_board", sbus2_board) ]
