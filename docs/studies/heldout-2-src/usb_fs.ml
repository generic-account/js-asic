(* USB 2.0 full-speed device, link layer (12 Mbit/s: 5 cycles a bit at
   60 MHz). Held-out: written from USB 2.0 ch. 7 and 8; structure follows
   dsl/fanout/usb_ls.ml (the low-speed device), so the difference is what
   full speed changes.

   On the wire (7.1.8 NRZI: a 0 is a transition, a 1 none; 7.1.9 a 0 is
   stuffed after six 1s; 8.3 fields LSB first, CRCs MSB first):

     SYNC 00000001 | PID(4) ~PID(4) | ...                          | EOP
     token:          OUT E1, IN 69, SETUP 2D, SOF A5 | ADDR(7) ENDP(4) CRC5
     data:           DATA0 C3, DATA1 4B      | 0..8 bytes      CRC16
     handshake:      ACK D2, NAK 5A, STALL 1E

   Full speed (7.1.5.1): the device's 1.5k pull-up is on D+, so J (idle)
   = D+ high, D- low; K = D+ low, D- high; SE0 = both low. EOP = SE0 for
   2 bits, then J for 1 (7.1.13.2, T_FEOPT 160..175 ns = 9.6..10.5
   cycles). Receivers take SE0 as EOP once it has held T_FST (14 ns) ..
   a receiver must reject SE0 shorter than 1 bit as noise; we take
   stable 82 ns (5 cycles, 1 bit).

   Line on D+ (NRZI), D- a chip copy of D+ inverted (released with it);
   [drive dm low] overrides the copy for SE0.

   Endpoints: EP0 control and EP1 IN, 8-byte max packet (bMaxPacketSize0
   8 is legal at full speed, 5.5.3); 64-byte packets would need a
   [stream] from a FIFO, which removes words when the frame ends and so
   loses the retry-until-ACK (see results). SOF tokens (every 1 ms) are
   decoded as tokens and ignored (frame number not reported). *)
open Protodsl.Proto

let p = try int_of_string (Sys.getenv "USB_P") with _ -> 5

let%pin dp = inout and dm = inout

let usb = line ~tx:dp ~rx:dp ~coding:Nrzi ~bit_order:Lsb_first (Timing.period (cycles p))
let bit_times n = cycles (p * n)

let se0 = is dp low &: is dm low
let idle_j = is dp high &: is dm low

let se0_seen = stable se0 ~for_:(ns 82)

(* 7.1.7.5 reset: SE0 > 2.5 us; 7.1.7.6 suspend: 3 ms idle J (an SOF
   every 1 ms breaks it at full speed). *)
let bus_reset = stable se0 ~for_:(us 3)
let suspend = stable idle_j ~for_:(ms 3)

let stuffing ?else_ items = stuffed ~value:vdd ~after:6 ?else_ items
let crc5 ?ok items = crc ~width:5 ~poly:0x05 ~init:0x1F ~xor_out:0x1F ?ok items
let crc16 ?ok items = crc ~width:16 ~poly:0x8005 ~init:0xFFFF ~xor_out:0xFFFF ?ok items

let pid_byte p = of_int ~width:8 ((lnot p land 0xF) lsl 4 lor p)
let ack = 0x2 and nak = 0xA and stall = 0xE
let data0 = 0x3 and data1 = 0xB
let setup = 0xD and out_ = 0x1 and in_ = 0x9

let sync = reserved (of_int ~width:8 0x80)
let sync_end = of_int ~width:4 0b1000

(* Experiment knob (USB_HUNT=0): no ~hunt; SYNC's last 7 bits read as a
   fixed field right after the SOP edge (the first K already seen). This
   is NOT sound as written: the fresh grid is placed by the run after the
   wait, not by the edge (the M1 gap); it only measures the per-bit cost
   once hunting is gone. *)
let hunt = (try Sys.getenv "USB_HUNT" with Not_found -> "1") <> "0"
let rx_packet items =
  if hunt then receive usb ~hunt:sync_end items
  else receive usb (reserved (of_int ~width:7 0x40) :: items)

let%from_host commands = bits 9
let%from_host ep0_in = bits 68 ~depth:2 and ep1_in = bits 68 ~depth:2
let%to_host out_bytes = bits 8 ~depth:32
let%to_host events = bits 12

let%var pid = bits 8 and addr = bits 7 and endp = bits 4 and crc_ok = bits 1 and out_count = bits 4
let%var my_addr = bits 7 and op = bits 2 and arg = bits 7
let%var stall0 = bits 1 and halt1 = bits 1 and was_setup = bits 1 and good = bits 1
let%var ep0_out_toggle = bits 1 and ep0_in_toggle = bits 1 and ep1_toggle = bits 1
let%var ep0_ready = bits 1 and ep0_len = bits 4 and ep0_data = bits 64
let%var ep1_ready = bits 1 and ep1_len = bits 4 and ep1_data = bits 64

let pid_ok = pid.:[7, 4] ==: ~:(pid.:[3, 0])
let pid_is p = pid.:[3, 0] ==:. p
let is_token = pid.:[1, 0] ==:. 0b01
let is_data = pid.:[2, 0] ==:. 0b011
let toggle_bit = pid.:[3, 3]

let report event detail = push events (of_int ~width:4 event @: detail)

type state =
  | Idle | Command | Packet | Ignore | Data | Data_end | Setup | Out | Busy | In | In0 | In1
  | Reset | Suspended | Asleep | Wake

let packet_head =
  [ stuffing ~else_:[ goto Ignore ]
      [ field pid; branch is_token [ crc5 ~ok:crc_ok [ field addr; field endp ] ] ] ]

let handshake p = [ stuffing [ sync; reserved (pid_byte p) ] ]

let data_packet toggle len data =
  [ stuffing
      [ sync;
        branch toggle [ reserved (pid_byte data1) ] ~else_:[ reserved (pid_byte data0) ];
        crc16 [ field data ~bits:(len @: zero 3) ] ] ]

(* EOP: SE0 2 bits, J 1 bit, then release (7.1.13.2). *)
let eop =
  seq
    [ drive dp low;
      drive dm low;
      (* 2 bit times less the 2 cycles the two drives after it take (the
         engine's run cost; T_FEOPT is 160..175 ns, so 12 cycles = 200 ns
         is out of spec): workaround that depends on step costs (M1) *)
      hold (cycles ((2 * p) - 2));
      drive dp high;
      drive dm released (* the copy: inverted D+, low: J *);
      hold (bit_times 1);
      drive dp released ]

let send_packet frame = seq [ send usb frame; eop ]

(* 7.1.18.1: a device answers 2 to 6.5 bit times after the EOP. *)
let respond p = seq [ hold (bit_times 2); send_packet (handshake p); goto Idle ]

let end_of_packet =
  seq
    [ wait se0_seen ~timeout:(bit_times 3) ~else_:[ goto Ignore ];
      wait (~:se0) ~timeout:(bit_times 3) ~else_:[ goto Ignore ] ]

(* 7.1.19.1: a host's next packet within 16..18 bit times. SOP: J to K
   (D+ falls). *)
let next_packet = wait (is dp low) ~timeout:(bit_times 18) ~else_:[ goto Idle ]

let serve_in ~halted ~queue ~ready ~len ~data ~toggle ~ep =
  [ branch halted [ respond stall ];
    branch (~:ready &: ~:(has_data queue)) [ respond nak ];
    hold (bit_times 2);
    branch (~:ready) [ pop queue ~into:(len @: data); ready := vdd ];
    send_packet (data_packet toggle len data);
    next_packet;
    rx_packet packet_head;
    end_of_packet;
    branch (pid_ok &: pid_is ack)
      [ toggle := ~:toggle; ready := gnd; report 4 (of_int ~width:8 ep) ];
    goto Idle ]

let apply_command =
  seq
    [ branch (op ==:. 0) [ my_addr := arg ];
      branch (op ==:. 1) [ stall0 := vdd ];
      branch (op ==:. 2) [ halt1 := arg.:[0, 0]; ep1_toggle := gnd ] ]

let device = function
  | Idle ->
      [ branch (has_data commands) [ goto Command ];
        wait (is dp low) ~timeout:(us 100) ~else_:[ goto Idle ] (* SOP: J to K *);
        goto Packet ]
  | Command -> [ pop commands ~into:(op @: arg); apply_command; goto Idle ]
  | Packet ->
      [ rx_packet packet_head;
        branch (~:pid_ok |: ~:is_token) [ goto Ignore ];
        end_of_packet;
        branch (~:crc_ok |: (addr <>: my_addr)) [ goto Idle ];
        was_setup := pid_is setup;
        branch (pid_is setup &: (endp ==:. 0)) [ goto Data ];
        branch (pid_is out_ &: (endp ==:. 0) &: ~:(has_room out_bytes ~words:(of_int ~width:4 10))) [ goto Busy ];
        branch (pid_is out_ &: (endp ==:. 0)) [ goto Data ];
        branch (pid_is in_) [ goto In ];
        goto Ignore ]
  | Ignore -> [ wait se0_seen ~timeout:(us 100) ~else_:[ goto Idle ]; wait (~:se0); goto Idle ]
  | Data ->
      [ next_packet;
        rx_packet
          [ stuffing ~else_:[ good := gnd; goto Data_end ]
              [ field pid; crc16 ~ok:crc_ok [ stream out_bytes ~until:se0_seen ~count:out_count ] ] ];
        good := crc_ok &: pid_ok &: is_data;
        wait (~:se0) ~timeout:(bit_times 3) ~else_:[ good := gnd ];
        goto Data_end ]
  | Data_end -> [ branch was_setup [ goto Setup ]; goto Out ]
  | Setup ->
      [ report 5 (good @: gnd @: zero 2 @: out_count);
        branch (~:good |: ~:(pid_is data0)) [ goto Idle ];
        ep0_out_toggle := vdd;
        ep0_in_toggle := vdd;
        stall0 := gnd;
        ep0_ready := gnd;
        respond ack ]
  | Out ->
      [ report 6 (good @: (toggle_bit ^: ep0_out_toggle) @: zero 2 @: out_count);
        branch (~:good) [ goto Idle ];
        branch stall0 [ respond stall ];
        branch (toggle_bit ==: ep0_out_toggle) [ ep0_out_toggle := ~:ep0_out_toggle ];
        respond ack ]
  | Busy -> [ next_packet; wait se0_seen ~timeout:(us 100) ~else_:[ goto Idle ]; wait (~:se0); respond nak ]
  | In ->
      [ branch (endp ==:. 0) [ goto In0 ];
        branch (endp ==:. 1) [ goto In1 ];
        goto Idle ]
  | In0 ->
      serve_in ~halted:stall0 ~queue:ep0_in ~ready:ep0_ready ~len:ep0_len ~data:ep0_data ~toggle:ep0_in_toggle ~ep:0
  | In1 -> serve_in ~halted:halt1 ~queue:ep1_in ~ready:ep1_ready ~len:ep1_len ~data:ep1_data ~toggle:ep1_toggle ~ep:1
  | Reset ->
      [ (my_addr @: stall0 @: halt1 @: ep0_ready @: ep1_ready) := zero 11;
        (ep0_out_toggle @: ep0_in_toggle @: ep1_toggle) := zero 3;
        report 1 (zero 8);
        wait (~:se0);
        goto Idle ]
  | Suspended -> [ report 2 (zero 8); goto Asleep ]
  | Asleep ->
      [ wait (~:idle_j) ~timeout:(ms 1)
          ~else_:[ branch (has_data commands) [ goto Wake ] ~else_:[ goto Asleep ] ];
        report 3 (zero 8);
        goto Idle ]
  | Wake (* remote wakeup (7.1.7.7): K for 1..15 ms after 5 ms idle *) ->
      [ pop commands ~into:(op @: arg);
        apply_command;
        branch (op <>:. 3) [ goto Asleep ];
        hold (ms 2);
        drive dp low (* K: D+ low, the copy drives D- high *);
        hold (ms 10);
        drive dp released;
        goto Asleep ]

let%transaction serve = [ machine Idle ~on:[ (bus_reset, Reset); (suspend, Suspended) ] device ]

let%process usb_device = [ serve ]

let%program usb_fs_board =
  chip ~engines:Chip.[ full ] ~copies:[ copy (uio 1) ~from:(uio 0) ~inverted:true ] [ place usb_device [ dp => uio 0; dm => uio 1 ] ]

let programs = [ ("usb_fs", usb_fs_board) ]
