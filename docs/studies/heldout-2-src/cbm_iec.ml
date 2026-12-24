(* Commodore IEC serial bus (Commodore 64 Programmer's Reference Guide,
   ch. 6 "Serial bus"; timing table "Serial bus timing"; the 1541 user's
   guide for the device side). Three open-collector lines, true = low:
   ATN (the controller only), CLK, DATA; wired AND, pulled up.

   One byte, talker to listener(s):
     1. talker holds CLK true, listener holds DATA true;
     2. talker releases CLK: "ready to send" (listener hold-off Th: 0..inf);
     3. every listener releases DATA: "ready for data";
     4. talker pulls CLK true within Tne (<= 200 us, typ 40) and sends 8
        bits LSB first: for each, DATA set while CLK true (Ts >= 20 us, typ
        70), then CLK released for Tv (>= 20 us); listeners read DATA while
        CLK is false;
        EOI: for the last byte the talker does not pull CLK; after 200 us
        (Tye) the listener acknowledges by pulling DATA true for >= 60 us
        (Tei) and releasing it; the talker then pulls CLK within 60 us
        (Try) and sends;
     5. after bit 8 the talker pulls CLK true and releases DATA; the
        listener pulls DATA true within 1000 us (Tf, frame handshake), else
        the talker reports an error; >= 100 us (Tbb) to the next byte.
   ATN: the controller pulls ATN (and CLK) true; every device pulls DATA
     true within 1000 us (Tat; none: "device not present"); the controller
     then talks command bytes to all devices: LISTEN 0x20+dev, UNLISTEN
     0x3F, TALK 0x40+dev, UNTALK 0x5F, SECOND 0x60+sa, CLOSE 0xE0+sa, OPEN
     0xF0+sa; releases ATN >= 20 us (Tr) after the last frame handshake.
   Turnaround (after TALK + secondary): the controller pulls DATA true and
     releases ATN and CLK; the device pulls CLK true and releases DATA
     (Tdc), holds CLK >= 80 us (Tda), and is the talker; the controller is
     the listener.

   Two processes: [controller] (the computer: a token stream of command
   bytes, data bytes with or without EOI, a turnaround that reads until
   EOI, and the end) and [device] (a peripheral at address [dev]: ATN
   acknowledge, command decode, listener, talker). *)
open Protodsl.Proto

type error = Not_present | No_ack

(* bit timing as the C64 talks: Ts 70 us, Tv 20 us; data set 10 us into Ts *)
let talk_timing clk = Timing.clocked ~sample:Rise ~idle:low clk ~t_low:(us 70) ~t_high:(us 20) ~t_hold:(us 10)
let listen_timing clk = Timing.clocked_by ~min_period:(us 40) ~sample:Rise clk (* Ts + Tv minima *)

(* Talk one byte; we hold CLK true on entry and on exit. *)
let talk_byte ~clk ~data ~line ~eoi v ~noack =
  seq
    [ drive clk released (* ready to send *);
      wait (is data high) (* all listeners ready for data; hold-off unbounded *);
      branch eoi
        [ wait (is data low) ~timeout:(us 1000) ~else_:noack (* EOI acknowledge, after Tye 200 us *);
          wait (is data high) ];
      send line [ field v ] (* CLK true at once (Tne/Try), 8 bits, then CLK held true, DATA released *);
      wait (is data low) ~timeout:(us 1000) ~else_:noack (* frame handshake *);
      hold (us 100) (* Tbb *) ]

(* Listen one byte; DATA is held true on entry (we wait for ready to send)
   and on exit (the frame handshake). [eoi] set if the talker signalled it. *)
let listen_body ~clk ~data ~line ~eoi v =
  seq
    [ eoi := gnd;
      drive data released (* ready for data *);
      wait (is clk low) ~timeout:(us 200)
        ~else_:[ eoi := vdd; drive data low; hold (us 60) (* Tei *); drive data released; wait (is clk low) ];
      receive line [ field v ];
      wait (is clk low) (* the talker's CLK true after bit 8 *);
      drive data low (* frame handshake *) ]

(* ---------------- controller ---------------- *)

let%pin atn = open_drain and c_clk = open_drain and c_data = open_drain
let c_talk = line ~tx:c_data ~bit_order:Lsb_first (talk_timing c_clk)
let c_listen = line ~rx:c_data ~bit_order:Lsb_first (listen_timing c_clk)

(* [9:8]: 0 command byte under ATN; 1 data byte; 2 data byte with EOI;
   3 control: byte 0 turnaround then read until EOI, byte 1 end *)
let%from_host tokens = bits 10
let%to_host received = bits 9 (* EOI @ byte *)
let%var tok = bits 10 and in_atn = bits 1 and c_eoi = bits 1 and c_byte = bits 8

type cstate = Next | Atn_byte | Data_byte | Turn | Listen | Finish

let noack = [ fail No_ack ]

let%transaction session =
  [ in_atn := gnd;
    machine Next (function
      | Next ->
          [ hold (cycles 1) (* a listener's frame-handshake drive of DATA lands before ATN's release of it *);
            pop tokens ~into:tok;
            branch (tok.:[9, 8] ==:. 0) [ goto Atn_byte ];
            branch (tok.:[9, 8] <>:. 3) [ goto Data_byte ];
            branch (lsb tok) [ goto Finish ];
            goto Turn ]
      | Atn_byte ->
          [ branch (~:in_atn)
              [ drive atn low;
                drive c_clk low;
                drive c_data released;
                hold (us 20) (* past our own DATA, seen late *);
                wait (is c_data low) ~timeout:(us 1000) ~else_:[ fail Not_present ] (* Tat *);
                in_atn := vdd ];
            c_eoi := gnd;
            talk_byte ~clk:c_clk ~data:c_data ~line:c_talk ~eoi:c_eoi (tok.:[7, 0]) ~noack;
            goto Next ]
      | Data_byte ->
          [ branch in_atn [ drive atn released; hold (us 20); in_atn := gnd ] (* Tr was the Tbb *);
            c_eoi := tok.:[9, 9];
            talk_byte ~clk:c_clk ~data:c_data ~line:c_talk ~eoi:c_eoi (tok.:[7, 0]) ~noack;
            goto Next ]
      | Turn ->
          [ drive c_data low;
            drive c_clk released;
            drive atn released;
            in_atn := gnd;
            hold (us 20) (* Ttk *);
            wait (is c_clk low) ~timeout:(us 1000) ~else_:[ fail Not_present ] (* the device's Tdc *);
            goto Listen ]
      | Listen ->
          [ wait (is c_clk high) (* ready to send *);
            listen_body ~clk:c_clk ~data:c_data ~line:c_listen ~eoi:c_eoi c_byte;
            push received (c_eoi @: c_byte);
            branch c_eoi [ goto Next ];
            goto Listen ]
      | Finish -> [ branch in_atn [ drive atn released ]; hold (us 100) ] (* then every line rests released *)) ]

let%process controller = [ session ]

(* ---------------- device ---------------- *)

let%pin atn_in = input and d_clk = open_drain and d_data = open_drain
let d_talk = line ~tx:d_data ~bit_order:Lsb_first (talk_timing d_clk)
let d_listen = line ~rx:d_data ~bit_order:Lsb_first (listen_timing d_clk)

let%param dev = bits 5 (* primary address, 4..30 *)
let%from_host to_send = bits 9 (* EOI @ byte, for TALK *)
let%to_host commands = bits 8 (* command bytes while addressed (LISTEN/TALK us, secondaries) *)
let%to_host data_in = bits 9 (* EOI @ byte, as LISTENer *)
let%var listening = bits 1 and talking = bits 1 and cmd = bits 8 and d_eoi = bits 1 and d_byte = bits 8 and d_tok = bits 9

type dstate = Idle | Attn | Cmd | Decode | After | Listener | Turnaround | Talk

let group g = cmd.:[7, 5] ==:. g
let ours = cmd.:[4, 0] ==: dev

let device_machine = function
  | Idle -> [ drive d_clk released; drive d_data released; wait (is atn_in low); goto Attn ]
  | Attn -> [ drive d_clk released; drive d_data low (* ATN acknowledge *); goto Cmd ]
  | Cmd ->
      [ wait (is d_clk high |: is atn_in high);
        branch (is atn_in high) [ goto After ];
        listen_body ~clk:d_clk ~data:d_data ~line:d_listen ~eoi:d_eoi cmd;
        goto Decode ]
  | Decode ->
      [ branch (group 1 &: ours) [ listening := vdd; talking := gnd ];
        branch (cmd ==:. 0x3F) [ listening := gnd ];
        branch (group 2) [ talking := ours ] (* TALK another device, or UNTALK (0x5F, not an address of ours) *);
        branch (group 2 &: ours) [ listening := gnd ];
        branch (listening |: talking) [ push commands cmd ];
        goto Cmd ]
  | After -> [ branch listening [ goto Listener ]; branch talking [ goto Turnaround ]; goto Idle ]
  | Listener ->
      [ wait (is d_clk high);
        listen_body ~clk:d_clk ~data:d_data ~line:d_listen ~eoi:d_eoi d_byte;
        push data_in (d_eoi @: d_byte);
        goto Listener ]
  | Turnaround -> [ wait (is d_clk high); drive d_clk low; drive d_data released; hold (us 80) (* Tda *); goto Talk ]
  | Talk ->
      [ pop to_send ~into:d_tok (* CLK stays true until a byte is there *);
        d_eoi := msb d_tok;
        talk_byte ~clk:d_clk ~data:d_data ~line:d_talk ~eoi:d_eoi (d_tok.:[7, 0]) ~noack:[ goto Idle ];
        branch d_eoi [ goto Idle ];
        goto Talk ]

let%transaction serve = [ listening := gnd; talking := gnd; machine Idle ~on:[ (is atn_in low, Attn) ] device_machine ]

let%process device = [ serve ]

let%program iec_controller_board = chip [ place controller [ atn => uio 0; c_clk => uio 1; c_data => uio 2 ] ]
let%program iec_device_board = chip [ place device [ atn_in => uio 0; d_clk => uio 1; d_data => uio 2 ] ]

(* both on one chip, on the same three pins (open drain: wired AND) *)
let%program iec_loop_board =
  chip [ place controller [ atn => uio 0; c_clk => uio 1; c_data => uio 2 ]; place device [ atn_in => uio 0; d_clk => uio 1; d_data => uio 2 ] ]

let programs = [ ("iec_controller", iec_controller_board); ("iec_device", iec_device_board); ("iec_loop", iec_loop_board) ]
