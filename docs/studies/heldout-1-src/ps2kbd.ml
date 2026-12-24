(* PS/2 keyboard: the device and the host (IBM PS/2 Technical Reference,
   keyboard/auxiliary device interface). Written fresh for the held-out
   test; dsl/fanout/ps2.ml already has a device (this one is simpler and
   adds the host side).

   CLK and DATA are open drain, pulled up. The device always makes the
   clock, 10..16.7 kHz (here 30 us low, 30 us high: 16.7 kHz at the top).
     device -> host: start 0 | 8 data LSB first | odd parity | stop 1;
       DATA changes while CLK is high, the host reads on the fall.
     host -> device ("request to send"): the host holds CLK low >= 100 us,
       pulls DATA low (the start bit), releases CLK; the device clocks in
       8 data, parity and stop, reading on the rise (the host changes DATA
       while CLK is low), then pulls DATA low for one more clock (ACK).
   The host inhibits the device by holding CLK low; a byte the device was
   sending when cut off is sent again. *)
open Protodsl.Proto

let odd ?ok items = crc ~width:1 ~poly:1 ~xor_out:1 ?ok items
let half = match Sys.getenv_opt "PS2_HALF" with Some s -> us (int_of_string s) | None -> us 30

(* ---------------- Device (keyboard) ---------------- *)

let%pin kclk = open_drain and kdata = open_drain

let dev_out = line ~tx:kdata ~bit_order:Lsb_first (Timing.clocked ~sample:Fall kclk ~t_low:half ~t_high:half ~t_hold:(us 10))
let dev_in = line ~tx:kdata ~rx:kdata ~bit_order:Lsb_first (Timing.clocked ~sample:Rise ~idle:high kclk ~t_low:half ~t_high:half ~t_hold:(us 5))

let%from_host keys = bits 8
let%to_host commands = bits 8
let%var out = bits 8 and pending = bits 1 and cmd = bits 8 and pok = bits 1 and stop_ok = bits 1

let rts = is kclk high &: is kdata low
let inhibit = stable (is kclk low) ~for_:(us 50) (* longer than our own low phase *)

type dev_state = Idle | Send | Request

let%transaction keyboard =
  [ machine Idle ~on:[ (inhibit, Idle) ] (function
      | Idle ->
          [ drive kclk released;
            wait ((pending |: has_data keys) |: rts);
            branch rts [ goto Request ];
            branch (~:pending) [ pop keys ~into:out; pending := vdd ];
            (* bus idle (both high) 50 us before a byte *)
            wait (stable (is kclk high &: is kdata high) ~for_:(us 50) |: rts);
            branch rts [ goto Request ];
            goto Send ]
      | Send ->
          [ send dev_out [ reserved gnd; odd [ field out ]; reserved vdd ];
            pending := gnd;
            goto Idle ]
      | Request ->
          [ hold (us 10);
            receive dev_in [ odd ~ok:pok [ field cmd ]; field stop_ok; by_receiver [ reserved gnd ] (* ACK *) ];
            wait (is kdata high);
            push commands cmd;
            (* answers: FA acknowledge, EE echo, FE resend on a bad byte *)
            out := mux2 (pok &: stop_ok) (mux2 (cmd ==:. 0xEE) (of_int ~width:8 0xEE) (of_int ~width:8 0xFA)) (of_int ~width:8 0xFE);
            pending := vdd;
            goto Idle ]) ]

let%process keyboard_device = [ keyboard ]

(* ---------------- Host ---------------- *)

let%pin hclk = open_drain and hdata = open_drain

(* the device's clock: 10..16.7 kHz, so >= 60 us a period *)
let from_dev = line ~rx:hdata ~bit_order:Lsb_first (Timing.clocked_by ~min_period:(us 59) ~sample:Fall hclk)
(* The start bit is driven (a [drive]) before the device's clock exists;
   the device's first rise reads D0. A fresh clocked_by send changes its
   first bit at once unless a change edge it can see is recent, so the
   send waits for the device's first fall: then D0 goes out t_hold after
   it, and the start bit's drive holds until then. *)
let to_dev = line ~tx:hdata ~rx:hdata ~bit_order:Lsb_first (Timing.clocked_by ~min_period:(us 59) ~sample:Rise ~t_hold:(us 5) hclk)

type host_error = No_ack | Device_timeout

let%from_host host_cmds = bits 8
let%to_host scan_codes = bits 10 (* parity ok, stop ok, byte *)
let%var hcmd = bits 8 and code = bits 8 and hok = bits 1 and hstop = bits 1 and acked = bits 1

type host_state = Listen | Command | Byte

(* The host either takes a byte the device starts (DATA falls while CLK is
   high) or, with a command queued, inhibits and sends it. *)
let%transaction host =
  [ machine Listen (function
      | Listen ->
          [ wait (is hdata low |: has_data host_cmds);
            branch (is hdata low) [ goto Byte ];
            goto Command ]
      | Byte ->
          [ receive from_dev [ expect gnd ~else_:[ goto Listen ]; odd ~ok:hok [ field code ]; field hstop ];
            push scan_codes (hok @: hstop @: code);
            goto Listen ]
      | Command ->
          [ pop host_cmds ~into:hcmd;
            (* request to send: CLK low >= 100 us, DATA low, CLK released *)
            drive hclk low;
            hold (us 110);
            drive hdata low;
            hold (us 5);
            drive hclk released;
            (* a device that never clocks: the spec's 15 ms *)
            machine Command ~on:[ (stable (is hclk high) ~for_:(ms 15), Listen) ] (function
              | Command ->
                  [ wait (falls hclk);
                    send to_dev [ odd [ field hcmd ]; reserved vdd (* stop: released *); by_receiver [ field acked ] ];
                    branch acked [ fail No_ack ] ]
              | _ -> [ fail Device_timeout ]);
            wait (is hdata high &: is hclk high);
            (* the device answers every byte (FA, EE, FE): take it before
               sending the next one; the spec's 20 ms *)
            wait (is hdata low) ~timeout:(ms 20) ~else_:[ goto Listen ];
            goto Byte ]) ]

let%process ps2_host = [ host ]

let%program ps2kbd_board = chip [ place keyboard_device [ kclk => uio 0; kdata => uio 1 ]; place ps2_host [ hclk => uio 0; hdata => uio 1 ] ]
let programs = [ ("ps2kbd", ps2kbd_board) ]
