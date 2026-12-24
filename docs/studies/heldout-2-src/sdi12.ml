(* SDI-12 (SDI-12 Support Group, "SDI-12 A Serial-Digital Interface
   Standard for Microprocessor-Based Sensors", v1.4), as I remember it.

   One data line, 1200 baud, 7E1 (start, 7 data LSB first, even parity,
   stop), negative logic: marking (a 1, and the idle line) is low (< 1 V),
   spacing (a 0, and a start bit) is high (> 3.5 V). Tri-state: whoever is
   not talking lets the line float; the sensors' pull-downs keep it marking.

   Recorder (master):
     break: spacing >= 12 ms; then marking >= 8.33 ms; then the command,
     "a...!" (a = sensor address, '?' = any), characters at most 1.66 ms
     of marking apart. It releases the line within 7.5 ms of the last stop
     bit. A response starts within 15 ms of the command's end: the sensor
     marks 8.33 ms, then sends "a...<CR><LF>". No valid response in
     16.67 ms: the recorder retries (at least 3 times; a new break once
     more than 87 ms of marking have passed).
   Sensor: wakes on a break (it must take one of 12 ms, and never take
     spacing under 6.5 ms as one), takes a command, answers if addressed,
     listens for 100 ms of marking more, then sleeps until a break.
     "a!" (acknowledge active) and "?!" (address query) answer "a<CR><LF>".
     Service request (after "aM!"): "a<CR><LF>" sent unprompted.

   1200 baud is 50000 cycles a bit.

   GAP (inversion): a line has no polarity and [chars] assumes a high idle
   and a low start bit. Workaround: the characters are written out bit by
   bit on a plain period line: [reserved vdd] (start), the 7 data bits
   inverted ([~:]), the parity as a 1-bit CRC over the inverted bits (7 is
   odd, so even parity of the inverted bits is the inverted even parity),
   [reserved gnd] / [expect gnd] (stop). The reader can't wait for the
   start bit inside the receive, so each character is [wait (rises sdi)]
   then a fresh receive: its grid floats by the run between (M1's
   unanchored fresh grid; harmless at 50000 cycles a bit). *)
open Protodsl.Proto

let bit = cycles 50000

(* a character: c7 is the 7 data bits as on the wire (inverted) *)
let sent_char c7 = [ reserved vdd; crc ~width:1 ~poly:1 [ field c7 ]; reserved gnd ]
let read_char ~ok ~else_ r7 = [ reserved vdd; crc ~width:1 ~poly:1 ~ok [ field r7 ]; expect gnd ~else_ ]

let bang = 0x21 and cr = 0x0D and lf = 0x0A

(* ---------------- Recorder ---------------- *)

let%pin rec_sdi = inout
(* idle released, not low: an inout line's tx rests at its ~idle, and a
   driven-low rest would hold the bus; the pull-downs give marking *)
let rec_tx = line ~tx:rec_sdi ~bit_order:Lsb_first (Timing.period bit)
let rec_rx = line ~rx:rec_sdi ~bit_order:Lsb_first (Timing.period bit)

type rec_error = No_response | Bad_command

(* the command, 7-bit characters, first in bits 6:0, ending with '!' (at most 12) *)
let%from_host command = bits 84
(* every character of every attempt's answer: end of attempt (1), bad (1), char (7) *)
let%to_host answer = bits 9
let%param tries_max = bits 3 (* attempts, at least 4 (1 + 3 retries) *)
let%param listen_ms = bits 26 (* listen: how long to wait for a service request, in cycles *)
let%result chars_in = bits 8

let%var cmd = bits 84 and out = bits 84 and c = bits 7 and inv = bits 7 and r7 = bits 7 and rc = bits 7
let%var pok = bits 1 and tries = bits 3 and nin = bits 8 and bad = bits 1 and since_break = bits 1

(* the line marking (low) for 87 ms since the last activity: a new break is needed *)
let asleep_r = stable (since_break &: is rec_sdi low) ~for_:(ms 87)

type rstate = Break | Send | Char | Reply | Next | Got | Done | Retry | Garbled

let end_attempt ok = push answer (concat_msb [ vdd; ok; zero 7 ])

let reply_states ~retry = function
  | Reply ->
      [ nin := zero 8;
        bad := gnd;
        (* the first start bit: >= 8.33 ms of marking, the response within 15 ms *)
        wait (rises rec_sdi) ~timeout:(us 16670) ~else_:[ goto retry ];
        goto Got ]
  | Next -> [ wait (rises rec_sdi) ~timeout:(us 2100) (* 1.66 ms marking after the stop bit *) ~else_:[ goto Garbled ]; goto Got ]
  | Got ->
      [ receive rec_rx (read_char ~ok:pok ~else_:[ goto Garbled ] r7);
        rc := ~:r7;
        branch (~:pok) [ bad := vdd ];
        push answer (concat_msb [ gnd; ~:pok; rc ]);
        nin := nin +:. 1;
        branch (rc ==:. lf) [ branch bad [ goto Garbled ]; goto Done ];
        goto Next ]
  | Garbled -> [ end_attempt vdd; goto retry ]
  | Done -> [ end_attempt gnd; chars_in := nin ]
  | _ -> []

let%transaction transact =
  [ pop command ~into:cmd;
    tries := zero 3;
    since_break := gnd;
    machine Break (function
      | Break ->
          [ drive rec_sdi high;
            hold (us 12500);
            drive rec_sdi low;
            hold (us 8400);
            since_break := vdd;
            goto Send ]
      | Send -> [ out := cmd; goto Char ]
      | Char ->
          [ c := out.:[6, 0];
            out := zero 7 @: out.:[83, 7];
            inv := ~:c;
            send rec_tx (sent_char inv);
            branch (c ==:. bang) [ goto Reply ];
            branch (out ==:. 0) [ fail Bad_command ];
            goto Char ]
      | Retry ->
          [ tries := tries +:. 1;
            branch (tries ==: tries_max) [ fail No_response ];
            branch asleep_r [ goto Break ];
            drive rec_sdi low (* marking: the line was marking anyway *);
            hold (us 8400);
            goto Send ]
      | s -> reply_states ~retry:Retry s) ]

(* a service request: wait for an unprompted "a<CR><LF>" *)
let%transaction listen =
  [ machine Reply (function
      | Retry -> [ fail No_response ]
      | Reply -> [ nin := zero 8; bad := gnd; wait (rises rec_sdi) ~timeout:(cycles_of listen_ms) ~else_:[ goto Retry ]; goto Got ]
      | s -> reply_states ~retry:Retry s) ]

let%process recorder = [ transact; listen ]

(* ---------------- Sensor ---------------- *)

let%pin sen_sdi = inout
let sen_tx = line ~tx:sen_sdi ~bit_order:Lsb_first (Timing.period bit)
let sen_rx = line ~rx:sen_sdi ~bit_order:Lsb_first (Timing.period bit)

let%param address = bits 7
let%from_host response = bits 7 ~depth:80 (* the host's answer to a command, ending with LF *)
let%from_host srq = bits 7 ~depth:4 (* a service request's characters, ending with LF *)
let%to_host commands = bits 8 (* each addressed command's characters (bit 7: last) *)

let%var s7 = bits 7 and sc = bits 7 and so = bits 7 and n = bits 4 and ours = bits 1 and awake = bits 1 and talking = bits 1
let%var spok = bits 1

(* spacing for 9 ms: a break (>= 6.5, <= 12) *)
let break_seen = stable (is sen_sdi high) ~for_:(ms 9)
(* 100 ms of marking: back to sleep *)
let dozed = stable (awake &: is sen_sdi low) ~for_:(ms 100)

type sstate = Sleep | Woke | Cmd | First | More | Rx | Check | Ack | Host | Mark | Talk | Srq_mark | Srq_talk

let%transaction serve =
  [ machine Sleep ~on:[ (break_seen, Woke); (dozed, Sleep); (has_data srq &: awake &: ~:talking, Srq_mark) ] (function
      | Sleep -> [ awake := gnd; talking := gnd; wait break_seen; goto Woke ]
      | Woke -> [ awake := gnd; wait (is sen_sdi low); awake := vdd; goto Cmd ]
      | Cmd -> [ n := zero 4; ours := gnd; talking := gnd; goto First ]
      | First -> [ wait (rises sen_sdi); goto Rx ]
      | More -> [ wait (rises sen_sdi) ~timeout:(us 2100) ~else_:[ goto Cmd ]; goto Rx ]
      | Rx ->
          [ receive sen_rx (read_char ~ok:spok ~else_:[ goto Cmd ] s7);
            sc := ~:s7;
            branch (~:spok) [ goto Cmd ] (* a parity error: no answer *);
            branch (n ==:. 0) [ ours := (sc ==: address) |: (sc ==:. 0x3F) ];
            branch ours [ push commands ((sc ==:. bang) @: sc) ];
            n := n +:. 1;
            branch (sc ==:. bang) [ goto Check ];
            branch (n ==:. 15) [ goto Cmd ];
            goto More ]
      | Check ->
          [ awake := vdd (* restarts the 100 ms *);
            branch (~:ours) [ goto Cmd ];
            branch (n ==:. 2) [ goto Ack ] (* "a!" or "?!" *);
            goto Host ]
      | Host -> [ wait (has_data response) ~timeout:(us 5500) ~else_:[ goto Cmd ]; goto Mark ]
      | Mark ->
          [ talking := vdd;
            drive sen_sdi low;
            hold (us 8850) (* 8.33 ms counted from the stop bit's end: the receive ends mid-stop *);
            goto Talk ]
      | Talk ->
          [ pop response ~into:so;
            s7 := ~:so;
            send sen_tx (sent_char s7);
            branch (so ==:. lf) [ awake := vdd; goto Cmd ];
            goto Talk ]
      | Ack ->
          [ talking := vdd;
            drive sen_sdi low;
            hold (us 8850);
            s7 := ~:address;
            send sen_tx (sent_char s7);
            s7 := of_int ~width:7 (lnot cr land 0x7F);
            send sen_tx (sent_char s7);
            s7 := of_int ~width:7 (lnot lf land 0x7F);
            send sen_tx (sent_char s7);
            awake := vdd;
            goto Cmd ]
      | Srq_mark -> [ talking := vdd; drive sen_sdi low; hold (us 8400); goto Srq_talk ]
      | Srq_talk ->
          [ pop srq ~into:so;
            s7 := ~:so;
            send sen_tx (sent_char s7);
            branch (so ==:. lf) [ awake := vdd; goto Cmd ];
            goto Srq_talk ]) ]

let%process sensor = [ serve ]

(* recorder on uio 0, sensor on uio 1: one wire on the board *)
let%program sdi12_board = chip [ place recorder [ rec_sdi => uio 0 ]; place sensor [ sen_sdi => uio 1 ] ]

let programs = [ ("sdi12", sdi12_board) ]
