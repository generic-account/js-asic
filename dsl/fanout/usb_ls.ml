(* USB 1.1 low-speed device, link layer (1.5 Mbit/s, so 40 cycles a bit).
   Clauses are the USB 2.0 numbering; its low-speed text is USB 1.1's.

   On the wire (7.1.8 NRZI: a 0 is a transition, a 1 none; 7.1.9 a 0 is
   stuffed after six 1s; 8.3, 8.4 fields LSB first, CRCs MSB first):

     SYNC 00000001 | PID(4) ~PID(4) | ...                          | EOP
     token:          OUT E1, IN 69, SETUP 2D | ADDR(7) ENDP(4) CRC5
     data:           DATA0 C3, DATA1 4B      | 0..8 bytes      CRC16
     handshake:      ACK D2, NAK 5A, STALL 1E

   Low speed: J (idle) = D- high, D+ low; K = D+ high, D- low; SE0 = both
   low. EOP = SE0 for 2 bits, then J for 1 (7.1.13.2).

   The chip is the device's link layer: it decodes tokens for its address,
   answers handshakes, keeps the data toggles, retries IN data until it is
   ACKed, and sees bus reset and suspend. The host microcontroller handles
   control requests (descriptors, SET_ADDRESS) through FIFOs:
     - ep0_in, ep1_in: IN packets, length(4) and up to 8 bytes (byte 0 in
       bits 7..0); a packet stays on the chip until the PC ACKs it;
     - out_bytes: the bytes of each SETUP / OUT data packet, CRC included;
     - events: what happened, one word each, see [report];
     - commands: set the address, stall EP0, halt EP1, remote wakeup.

   D+ and D- are raw pins (an external 1.5k pull-up on D-). D+ is driven
   as the complement of D- by the program's [~share]: [drive dp high]
   means "follow D-", [drive dp low] means low. *)
open Protodsl.Proto

let%pin dp = inout and dm = inout

let usb = line ~tx:dm ~rx:dm ~coding:Nrzi ~bit_order:Lsb_first (Timing.period (cycles 40))
let bit_times n = cycles (40 * n)

let se0 = is dp low &: is dm low
let idle_j = is dm high &: is dp low

(* 7.1.7.5: a device sees reset after SE0 for more than 2.5 us; a
   keep-alive (11.8.4.1, an EOP every 1 ms) is only 2 bits of SE0.
   7.1.7.6: 3 ms of idle J is suspend. A keep-alive breaks the J, so
   [suspend] needs no keep-alive counter. *)
let bus_reset = stable se0 ~for_:(us 3)
let suspend = stable idle_j ~for_:(ms 3)

let stuffing ?else_ items = stuffed ~value:vdd ~after:6 ?else_ items
let crc5 ?ok items = crc ~width:5 ~poly:0x05 ~init:0x1F ~xor_out:0x1F ?ok items
let crc16 ?ok items = crc ~width:16 ~poly:0x8005 ~init:0xFFFF ~xor_out:0xFFFF ?ok items

(* 8.3.1: a PID byte is the 4-bit PID, then its complement. *)
let pid_byte p = of_int ~width:8 ((lnot p land 0xF) lsl 4 lor p)
let ack = 0x2 and nak = 0xA and stall = 0xE
let data0 = 0x3 and data1 = 0xB
let setup = 0xD and out_ = 0x1 and in_ = 0x9

(* SYNC 00000001: its last two bits end it, read as 0 then 1. *)
let sync = reserved (of_int ~width:8 0x80)
let sync_end = of_int ~width:4 0b1000

(* ---------------- State ---------------- *)

let%from_host commands = bits 9 (* command(2), argument(7) *)
let%from_host ep0_in = bits 68 ~depth:2 and ep1_in = bits 68 ~depth:2 (* length(4), bytes *)
let%to_host out_bytes = bits 8 ~depth:32
let%to_host events = bits 12 (* event(4), detail(8) *)

let%var pid = bits 8 and addr = bits 7 and endp = bits 4 and crc_ok = bits 1 and out_count = bits 4
let%var my_addr = bits 7 and op = bits 2 and arg = bits 7
let%var stall0 = bits 1 and halt1 = bits 1 and was_setup = bits 1 and good = bits 1
let%var ep0_out_toggle = bits 1 and ep0_in_toggle = bits 1 and ep1_toggle = bits 1
let%var ep0_ready = bits 1 and ep0_len = bits 4 and ep0_data = bits 64
let%var ep1_ready = bits 1 and ep1_len = bits 4 and ep1_data = bits 64

let pid_ok = pid.:[7, 4] ==: ~:(pid.:[3, 0])
let pid_is p = pid.:[3, 0] ==:. p
let is_token = pid.:[1, 0] ==:. 0b01
let is_data = pid.:[2, 0] ==:. 0b011 (* DATA0 or DATA1 *)
let toggle_bit = pid.:[3, 3] (* DATA1 *)

(* Events: 1 bus reset, 2 suspend, 3 resume, 4 IN on endpoint [d] ACKed,
   5 SETUP / 6 OUT data, with good(1), duplicate(1), 0(2), bytes(4): the
   host drops the bytes of a packet that is not good. *)
let report event detail = push events (of_int ~width:4 event @: detail)

(* ---------------- Frames ---------------- *)

type state =
  | Idle | Command | Packet | Ignore | Data | Data_end | Setup | Out | Busy | In | In0 | In1
  | Reset | Suspended | Asleep | Wake

(* What follows SYNC: every packet starts with a PID; a token goes on to
   its address and CRC5. *)
let packet_head =
  [ stuffing ~else_:[ goto Ignore ]
      [ field pid; branch is_token [ crc5 ~ok:crc_ok [ field addr; field endp ] ] ] ]

let handshake p = [ stuffing [ sync; reserved (pid_byte p) ] ]

let data_packet toggle len data =
  [ stuffing
      [ sync;
        branch toggle [ reserved (pid_byte data1) ] ~else_:[ reserved (pid_byte data0) ];
        crc16 [ field data ~bits:(len @: zero 3) ] ] ]

(* GAP: SE0 is a third line state; a line has one data pin and two
   levels. So EOP is driven by hand after the send, from the end of its
   last bit (a drive right after a send lands at its last read, mid-bit).
   Smallest fix: let a drive right after a send land at the end of its
   last bit, as v14 already does for side pins between grid transfers. *)
let eop =
  seq
    [ hold (cycles 20) (* the rest of the last bit *);
      drive dp low;
      drive dm low;
      hold (bit_times 2);
      drive dm high;
      drive dp high (* J *);
      hold (bit_times 1);
      drive dp released;
      drive dm released ]

let send_packet frame = seq [ drive dp high; send usb frame; eop ]

(* 7.1.18: answer 2 to 6.5 bit times after the EOP before it. *)
let respond p = seq [ hold (bit_times 2); send_packet (handshake p); goto Idle ]

(* A packet's EOP: SE0, then J. Anything else: wait for the bus to settle. *)
let end_of_packet =
  seq
    [ wait se0 ~timeout:(bit_times 3) ~else_:[ goto Ignore ];
      wait (~:se0) ~timeout:(bit_times 3) ~else_:[ goto Ignore ] ]

(* The host sends a packet within 7.5 bit times of the last; we wait up
   to 16 (8.7.2). SOP is J to K. *)
let next_packet = wait (is dp high) ~timeout:(bit_times 16) ~else_:[ goto Idle ]

(* An IN on one endpoint (8.5.2): STALL if halted, NAK if nothing is
   queued, else DATA0/1 with the packet. It stays [ready] (sent again on
   the next IN, same toggle) until the PC's ACK; then the toggle flips
   (8.6.4). *)
let serve_in ~halted ~queue ~ready ~len ~data ~toggle ~ep =
  [ branch halted [ respond stall ];
    branch (~:ready &: ~:(has_data queue)) [ respond nak ];
    hold (bit_times 2);
    branch (~:ready) [ pop queue ~into:(len @: data); ready := vdd ];
    send_packet (data_packet toggle len data);
    next_packet (* no answer: keep it *);
    receive usb ~hunt:sync_end packet_head;
    end_of_packet;
    branch (pid_ok &: pid_is ack)
      [ toggle := ~:toggle; ready := gnd; report 4 (of_int ~width:8 ep) ];
    goto Idle ]

(* Commands from the host: params cannot change while this transaction
   runs, so the address comes as a command (after the SET_ADDRESS status
   stage has been ACKed: event 4 on endpoint 0). *)
let apply_command =
  seq
    [ branch (op ==:. 0) [ my_addr := arg ];
      branch (op ==:. 1) [ stall0 := vdd ];
      branch (op ==:. 2) [ halt1 := arg.:[0, 0]; ep1_toggle := gnd (* 9.4.5 *) ] ]

let device = function
  | Idle ->
      [ branch (has_data commands) [ goto Command ];
        wait (is dp high) ~timeout:(us 100) ~else_:[ goto Idle ] (* SOP: J to K *);
        goto Packet ]
  | Command -> [ pop commands ~into:(op @: arg); apply_command; goto Idle ]
  | Packet ->
      [ receive usb ~hunt:sync_end packet_head;
        branch (~:pid_ok |: ~:is_token) [ goto Ignore ] (* 8.7.1, or not ours to answer *);
        end_of_packet;
        branch (~:crc_ok |: (addr <>: my_addr)) [ goto Idle ];
        was_setup := pid_is setup;
        branch (pid_is setup &: (endp ==:. 0)) [ goto Data ];
        branch (pid_is out_ &: (endp ==:. 0) &: ~:(has_room out_bytes)) [ goto Busy ];
        branch (pid_is out_ &: (endp ==:. 0)) [ goto Data ];
        branch (pid_is in_) [ goto In ];
        goto Ignore ]
  | Ignore (* a packet not for us, or broken: wait for its EOP *) ->
      [ wait se0 ~timeout:(us 100) ~else_:[ goto Idle ]; wait (~:se0); goto Idle ]
  | Data (* the DATA0/1 packet after SETUP or OUT (8.5.2, 8.5.3), up to its EOP *) ->
      [ next_packet;
        receive usb ~hunt:sync_end
          [ stuffing ~else_:[ good := gnd; goto Data_end ]
              [ field pid; crc16 ~ok:crc_ok [ stream_until out_bytes se0 ~count:out_count ] ] ];
        good := crc_ok &: pid_ok &: is_data;
        wait (~:se0) ~timeout:(bit_times 3) ~else_:[ good := gnd ];
        goto Data_end ]
  | Data_end -> [ branch was_setup [ goto Setup ]; goto Out ]
  | Setup (* 8.5.3: DATA0, always ACKed; both EP0 toggles start at DATA1 *) ->
      [ report 5 (good @: gnd @: zero 2 @: out_count);
        branch (~:good |: ~:(pid_is data0)) [ goto Idle ];
        ep0_out_toggle := vdd;
        ep0_in_toggle := vdd;
        stall0 := gnd;
        ep0_ready := gnd (* a new control transfer drops the old IN data *);
        respond ack ]
  | Out (* 8.6.3: a repeated toggle is ACKed but marked duplicate *) ->
      [ report 6 (good @: (toggle_bit ^: ep0_out_toggle) @: zero 2 @: out_count);
        branch (~:good) [ goto Idle ];
        branch stall0 [ respond stall ];
        branch (toggle_bit ==: ep0_out_toggle) [ ep0_out_toggle := ~:ep0_out_toggle ];
        respond ack ]
  | Busy (* 8.4.5: no room for OUT data: let it pass, then NAK.
            GAP: [has_room] is for one word; a packet pushes up to 10.
            Smallest fix: [has_room ~words:10]. *) ->
      [ next_packet; wait se0 ~timeout:(us 100) ~else_:[ goto Idle ]; wait (~:se0); respond nak ]
  | In ->
      [ branch (endp ==:. 0) [ goto In0 ];
        branch (endp ==:. 1) [ goto In1 ];
        goto Idle ]
  | In0 ->
      serve_in ~halted:stall0 ~queue:ep0_in ~ready:ep0_ready ~len:ep0_len ~data:ep0_data ~toggle:ep0_in_toggle ~ep:0
  | In1 -> serve_in ~halted:halt1 ~queue:ep1_in ~ready:ep1_ready ~len:ep1_len ~data:ep1_data ~toggle:ep1_toggle ~ep:1
  | Reset (* 9.1.1.3: address 0, everything cleared *) ->
      [ (my_addr @: stall0 @: halt1 @: ep0_ready @: ep1_ready) := zero 11;
        (ep0_out_toggle @: ep0_in_toggle @: ep1_toggle) := zero 3;
        report 1 (zero 8);
        wait (~:se0);
        goto Idle ]
  | Suspended -> [ report 2 (zero 8); goto Asleep ]
  | Asleep (* 7.1.7.7: resume is any non-J state from the host *) ->
      [ wait (~:idle_j) ~timeout:(ms 1)
          ~else_:[ branch (has_data commands) [ goto Wake ] ~else_:[ goto Asleep ] ];
        report 3 (zero 8);
        goto Idle ]
  | Wake (* remote wakeup: idle 5 ms in all, then K for 1..15 ms *) ->
      [ pop commands ~into:(op @: arg);
        apply_command;
        branch (op <>:. 3) [ goto Asleep ];
        hold (ms 2);
        drive dm low;
        drive dp high (* K *);
        hold (ms 10);
        drive dp released;
        drive dm released;
        goto Asleep ]

let%transaction serve = [ machine Idle ~on:[ (bus_reset, Reset); (suspend, Suspended) ] device ]

let%process usb_device = [ serve ]

(* D+ is the complement of D- while [dp] is driven high, low when [dp] is
   driven low, released when [dp] is released. *)
let dev = place usb_device [ dp => uio 0; dm => uio 1 ]

let%program usb_ls_board =
  chip
    ~share:[ (uio 0, custom (fun d -> { value = (d dev).value &: ~:(pin_in (uio 1)); enable = (d dev).enable })) ]
    [ dev ]
