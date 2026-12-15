(* PS/2 keyboard, the device side (IBM PS/2 Hardware Interface Technical
   Reference, "Keyboard/Auxiliary Device Controller"; timings as in its
   keyboard interface tables). CLK and DATA are open drain, pulled up by
   the PC. The device always drives the clock, 10 to 16.7 kHz (here 40 us
   low, 40 us high: 12.5 kHz).

     device to PC: start 0 | 8 data, LSB first | odd parity | stop 1
                   data changes while CLK is high; the PC reads on the fall
     PC to device: the PC holds CLK low >= 100 us, pulls DATA low (the
                   start bit, "request to send") and releases CLK; the
                   device clocks in 8 data, parity, stop (read while CLK is
                   high), then pulls DATA low for one more clock (ACK)

   The PC may inhibit the device at any time by holding CLK low. A byte
   cut off before its 11th clock is sent again when the bus is idle.

   The chip sends the scan codes the host pushes into [keys], resends on
   the PC's Resend (FE), answers every other byte with FA (Acknowledge),
   or EE to Echo, asks for a resend (FE) on a parity or framing error, and
   pushes each good command byte to the host, who pushes any further
   answer bytes (e.g. AB 83 after F2, AA after FF) into [keys]. *)
open Protodsl.Proto

let%pin clk = open_drain and data = open_drain

(* GAP: [Timing.clocked] begins each bit low, with our data changing
   [t_hold] into the low phase, and leaves the clock low. PS/2 is the
   other polarity: CLK rests high, each bit is high then low, the device
   changes DATA in the middle of the high phase (at least 5 us from either
   edge), and the PC reads on the fall. As written, the device's data
   changes 5 us after each fall, while the PC may still be reading it; the
   start bit is driven before the send so that the send's first fall
   reads it, and the clock is released by hand after every transfer.
   Needs e.g. [Timing.clocked ~idle:high] (a bit is high then low, data
   changes [t_hold] into the high phase, read on the fall). *)
let ps2 = line ~tx:data ~rx:data ~bit_order:Lsb_first (Timing.clocked clk ~t_low:(us 40) ~t_high:(us 40) ~t_hold:(us 5))

let odd_parity ?ok items = crc ~width:1 ~poly:1 ~xor_out:1 ?ok items

let%from_host keys = bits 8
let%to_host commands = bits 8
let%var key = bits 8 and pending = bits 1 (* a key byte taken from [keys], not yet through *)
let%var answer = bits 8 and answering = bits 1 (* an answer to the PC, sent before keys *)
let%var out = bits 8 and last = bits 8 and cmd = bits 8 and parity_ok = bits 1

let request_to_send = is clk high &: is data low
let bus_idle = is clk high &: is data high

(* The PC holding CLK low for longer than our own low phase. *)
let inhibited = stable (is clk low) ~for_:(us 60)

type state = Idle | To_send | Sending | Request | Late_stop | Late_ack

let reply byte = seq [ answer := of_int ~width:8 byte; answering := vdd; goto Idle ]

(* Our 11th clock low after a transfer, then release (the line leaves CLK low). *)
let release_clock = seq [ hold (us 35); drive clk released ]

let keyboard = function
  | Idle ->
      [ drive clk released (* also after an inhibit cut a transfer off *);
        branch (pending |: answering) [ goto To_send ];
        wait (request_to_send |: has_data keys);
        branch request_to_send [ goto Request ];
        pop keys ~into:key;
        pending := vdd;
        goto To_send ]
  | To_send (* CLK and DATA high for 50 us before a byte *) ->
      [ wait (stable bus_idle ~for_:(us 50) |: request_to_send);
        branch request_to_send [ goto Request ] (* the PC's request comes first *);
        goto Sending ]
  | Sending ->
      [ out := mux2 answering answer key;
        drive data low (* the start bit, see GAP above *);
        hold (us 20);
        send ps2 [ odd_parity [ field out ]; reserved vdd (* stop *) ];
        (* through: its 11th clock has fallen; an inhibit from here on is too late *)
        branch answering [ answering := gnd ] ~else_:[ pending := gnd ];
        last := out;
        release_clock;
        goto Idle ]
  | Request ->
      [ hold (us 20);
        receive ps2
          [ odd_parity ~ok:parity_ok [ field cmd ];
            expect vdd ~else_:[ goto Late_stop ] (* stop *);
            by_receiver [ reserved gnd ]
            (* ACK. GAP above: IBM's ACK is DATA low, then one CLK fall; a
               clocked bit is low, high, then the closing fall, so the PC
               sees one clock pulse more. *) ];
        release_clock;
        branch (~:parity_ok) [ reply 0xFE ];
        push commands cmd;
        branch (cmd ==:. 0xFE) [ answer := last; answering := vdd; goto Idle ];
        branch (cmd ==:. 0xEE) [ reply 0xEE ];
        reply 0xFA ]
  | Late_stop (* DATA still low at the stop bit: clock on until it is released *) ->
      [ receive ps2 [ expect gnd ~else_:[ goto Late_ack ] ]; goto Late_stop ]
  | Late_ack -> [ receive ps2 [ by_receiver [ reserved gnd ] ]; release_clock; reply 0xFE ]

let%transaction serve = [ machine Idle ~on:[ (inhibited, Idle) ] keyboard ]

let%process keyboard_device = [ serve ]

let%program ps2_board = chip [ place keyboard_device [ clk => uio 0; data => uio 1 ] ]
