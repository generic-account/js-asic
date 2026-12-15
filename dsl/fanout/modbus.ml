(* Modbus RTU master over two-wire RS-485 (Modbus over Serial Line V1.02,
   "SL"; Modbus Application Protocol V1.1b3, "AP"). One transaction is one
   request and its reply:

     silence >= 3.5 chars | address  function  data... | CRC lo  CRC hi | silence >= 3.5 chars

   SL 2.5.1: each byte is a character of 11 bits, start, 8 data LSB first,
   even parity (or none and a second stop bit), stop. Within a frame
   characters are at most 1.5 characters apart (SL 2.5.1.1).

   de drives the transceiver's DE and /RE together, so while we send we
   do not hear ourselves. *)
open Protodsl.Proto

type error =
  | Bad_length | Bus_busy | No_response | Frame_error | Parity_error | Crc_error
  | Too_short | Too_long | Wrong_function | Exception_response

let%pin tx = output and de = output
let%pin rx = input

(* The host sets, from the baud rate (SL 2.5.1.1): t1_5 and t3_5 in cycles,
   1.5 and 3.5 characters, or 750 us and 1750 us above 19200 baud. A
   receive ends in the middle of a stop bit, so the host adds half a bit
   to t1_5 (t3_5 counts from the same point as t1_5). *)
let%param baud_divisor = bits 16 and no_parity = bits 1
let%param t1_5 = bits 24 and t3_5 = bits 24
let%param response_timeout = bits 32 and turnaround = bits 32 (* SL 2.4.1 *)
let%param length = bits 8 (* request bytes, without the CRC *)
let%from_host request = bits 8 ~depth:256
let%to_host reply = bits 8 ~depth:256 (* the reply's bytes, CRC included *)
let%result received = bits 16 (* how many *)

let%var byte = bits 8 and crc16 = bits 16 and left = bits 8 and address = bits 8 and fn = bits 8
let%var n = bits 16 and rx_address = bits 8 and rx_fn = bits 8 and rest = bits 24
let%var parity_ok = bits 1 and parity_bad = bits 1 and broken = bits 1 and waiting = bits 1

let rtu = line ~tx ~rx ~bit_order:Lsb_first (Timing.period (cycles_of baud_divisor))

type state = Request | Data | Broadcast | Listen | Answer | Char | Gap | Silence | Check

(* A character, for both sides; only the receiver runs the ~else_. *)
let char_frame data =
  [ expect gnd ~else_:[ broken := vdd; goto Gap ] (* start *);
    branch no_parity [ field data ] ~else_:[ crc ~width:1 ~poly:1 ~ok:parity_ok [ field data ] (* even *) ];
    expect vdd ~else_:[ broken := vdd; goto Gap ] (* stop *) ]

(* SL 6.2.2: CRC-16, preset to ones, reflected polynomial 0xA001, one data
   bit at a time from bit 0.
   GAP: the CRC covers the whole frame, but each character is its own
   transfer, and a [crc] item lives inside one transfer. With characters
   as a line coding (start, parity and stop around each byte, any idle
   between them), the whole request would be one send and the CRC unit
   would do this:
     send rtu [ crc ~width:16 ~poly:0x8005 ~init:0xFFFF [ stream request ~words:length ] ]
   (0x8005 over bits in wire order, sent x^15 first, is exactly Modbus's
   CRC, low byte first). Instead the ALU does it, 8 steps a byte. *)
let crc_bit = crc16 := mux2 (lsb crc16) (srl crc16 1 ^: of_int ~width:16 0xA001) (srl crc16 1)
let crc_byte = seq [ crc16 := crc16 ^: (zero 8 @: byte); crc_bit; crc_bit; crc_bit; crc_bit; crc_bit; crc_bit; crc_bit; crc_bit ]

(* A character we send: with no parity, a second stop bit. *)
let send_char = send rtu [ seq (char_frame byte); branch no_parity [ reserved vdd ] ]

(* The reply must start within response_timeout of our last stop bit
   (SL 2.4.1), even after a frame from another slave. *)
let expired = stable waiting ~for_:(cycles_of response_timeout)

let%transaction transact =
  [ machine Request (function
      | Request ->
          [ branch ((length <:. 2) |: (length >:. 254)) [ fail Bad_length ] (* SL 2.5.1.1: 256 bytes at most *);
            rest := t3_5 -: t1_5;
            waiting := gnd;
            wait (stable (is rx high) ~for_:(cycles_of t3_5)) ~timeout:(ms 1000) ~else_:[ fail Bus_busy ];
            drive de high;
            hold (us 1) (* the transceiver's enable time *);
            crc16 := ones 16;
            left := length;
            goto Data ]
      | Data ->
          [ pop request ~into:byte;
            branch (left ==: length) [ address := byte ];
            branch (left ==: length -:. 1) [ fn := byte ];
            crc_byte;
            send_char;
            left := left -:. 1;
            branch (left <>:. 0) [ goto Data ];
            byte := crc16.:[7, 0];
            send_char;
            byte := crc16.:[15, 8];
            send_char;
            drive de low (* at the end of the last stop bit *);
            waiting := vdd;
            branch (address ==:. 0) [ goto Broadcast ];
            goto Listen ]
      | Broadcast (* SL 2.4.1: no reply; the turnaround delay before the next request *) ->
          [ hold (cycles_of turnaround) ]
      | Listen ->
          [ crc16 := ones 16;
            n := zero 16;
            parity_ok := vdd (* stays 1 with no parity *);
            parity_bad := gnd;
            broken := gnd;
            goto Answer ]
      | Answer ->
          [ wait (falls rx |: expired);
            branch expired [ fail No_response ];
            goto Char ]
      | Char ->
          [ receive rtu (char_frame byte);
            branch (~:parity_ok) [ parity_bad := vdd ];
            crc_byte;
            branch (n ==:. 0) [ rx_address := byte ];
            branch (n ==:. 1) [ rx_fn := byte ];
            (* only our slave's bytes go to the host *)
            branch ((rx_address ==: address) &: (n <:. 256)) [ push reply byte ];
            n := n +:. 1;
            goto Gap ]
      | Gap -> [ wait (falls rx) ~timeout:(cycles_of t1_5) ~else_:[ goto Silence ]; goto Char ]
      | Silence (* SL 2.5.1.1: a character after 1.5 and before 3.5 characters of silence spoils the frame *) ->
          [ wait (falls rx) ~timeout:(cycles_of rest) ~else_:[ goto Check ]; broken := vdd; goto Char ]
      | Check ->
          [ branch (n ==:. 0) [ goto Listen ] (* noise: a start bit that was not *);
            branch (rx_address <>: address) [ goto Listen ] (* SL 2.4.1: another slave's: keep waiting *);
            received := n;
            branch broken [ fail Frame_error ];
            branch parity_bad [ fail Parity_error ];
            branch (n >:. 256) [ fail Too_long ];
            branch (n <:. 4) [ fail Too_short ];
            branch (crc16 <>:. 0) [ fail Crc_error ] (* the CRC over a frame and its CRC is 0 *);
            (* AP 7: an exception reply has the function code with bit 7 set *)
            branch (rx_fn ==: (fn |:. 0x80)) [ fail Exception_response ];
            branch (rx_fn <>: fn) [ fail Wrong_function ] ]) ]

let%process master = [ transact ]

let%program modbus_board = chip [ place master [ tx => uo 0; de => uo 1; rx => ui 0 ] ]
