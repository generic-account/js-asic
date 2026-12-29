(* SDI-12 (SDI-12 Support Group, "SDI-12 A Serial-Digital Interface
   Standard for Microprocessor-Based Sensors", v1.4), as I remember it;
   rewritten with the language extensions (docs/studies/lang-ext.md; v1:
   docs/studies/heldout-2-src/sdi12.ml).

   One data line, 1200 baud, 7E1 (start, 7 data LSB first, even parity,
   stop), negative logic: marking (a 1, and the idle line) is low (< 1 V),
   spacing (a 0, and a start bit) is high (> 3.5 V): a [line ~inverted:true]
   with [chars ~data:7 ~parity:`Even]. Tri-state: whoever is not talking
   lets the line float (the lines' idle is released); the sensors'
   pull-downs keep it marking.

   Recorder (master):
     break: spacing >= 12 ms; then marking >= 8.33 ms; then the command,
     "a...!" (a = sensor address, '?' = any), characters at most 1.66 ms
     of marking apart. A response starts within 15 ms of the command's end:
     the sensor marks 8.33 ms, then sends "a...<CR><LF>". No valid response
     in 16.67 ms: the recorder retries (at least 3 times; a new break once
     more than 87 ms of marking have passed). Each bound is a [receive ~at]
     window from an anchor (the last character's start bit).
   Sensor: wakes on a break (it must take one of 12 ms, and never take
     spacing under 6.5 ms as one), takes a command, answers if addressed,
     listens for 100 ms of marking more, then sleeps until a break.
     "a!" (acknowledge active) and "?!" (address query) answer "a<CR><LF>".
     Service request (after "aM!"): "a<CR><LF>" sent unprompted.
     CRC (aMC!, aDn! after it): the host marks the CR of its answer (bit
     7); the sensor sends the 3-character CRC before it: CRC-16 (0xA001
     reflected, init 0) over the answer's characters, as 0x40 | 6 bits.

   1200 baud is 50000 cycles a bit. *)
open Protodsl.Proto

let bit_cycles = 50000
let bit = cycles bit_cycles
let char_len = 10 * bit_cycles
let bang = 0x21 and cr = 0x0D and lf = 0x0A
let ch7 ?ok ?else_ items = chars ~data:7 ~parity:`Even ~stop:1 ?ok ?else_ items

(* The next character's start bit, from the last one's: within 1.66 ms of
   marking after its stop bit. *)
let next_char = window (cycles 0) (cycles (char_len + 99_600))

(* GAP (G-AT-CONT, as MDB): a receive right after another on its line
   continues its grid and may not have ~at; a 1-cycle hold makes the next
   one fresh (the receive before ended at the stop bit's read). *)
let fresh = hold (cycles 1)

(* CRC-16/ARC (poly 0xA001 reflected, init 0) over the answer's characters.
   GAP (G-FEED-WORD): the CRC is over the characters as 8-bit bytes (bit 7
   = 0), but a [feed] in [chars ~data:7] gives a crc_acc the 7 data bits
   only, so a crc_acc cannot compute it; done in software, a [loop] of 8
   shifts a character (a 256-entry constant table, one lookup a character,
   is the other way: its 256 words put the sensor past every engine
   class's program words, which the interpreter's benches check). *)

(* ---------------- Recorder ---------------- *)

let%pin rec_sdi = inout
let rec_tx = line ~tx:rec_sdi ~inverted:true ~bit_order:Lsb_first (Timing.period bit)
let rec_rx = line ~rx:rec_sdi ~inverted:true ~bit_order:Lsb_first (Timing.period bit)

type rec_error = No_response | Bad_command

(* the command, 7-bit characters, first in bits 6:0, ending with '!' (at most 12) *)
let%from_host command = bits 84

(* every character of every attempt's answer: end of attempt (1), bad (1), char (7) *)
let%to_host answer = bits 9
let%param tries_max = bits 3 (* attempts, at least 4 (1 + 3 retries) *)
let%param listen_ms = bits 26 (* listen: how long to wait for a service request, in cycles *)
let%result chars_in = bits 8
let%anchor rm = anchor (* the start bit of the last character read *)

let%var cmd = bits 84 and out = bits 84 and c = bits 7 and rc = bits 7
let%var pok = bits 1 and tries = bits 3 and nin = bits 8 and bad = bits 1 and since_break = bits 1

(* the line marking (low) for 87 ms since the last activity: a new break is needed *)
let asleep_r = stable (since_break &: is rec_sdi low) ~for_:(ms 87)

type rstate = Break | Send | Char | Reply | Next | Got | Done | Retry | Garbled

let end_attempt ok = push answer (concat_msb [ vdd; ok; zero 7 ])
let rchar = [ ch7 ~ok:pok ~else_:[ goto Garbled ] [ field rc ] ]

let reply_states ~retry ~first = function
  | Reply ->
      [ nin := zero 8;
        bad := gnd;
        (* the first start bit: the response within 16.67 ms (15 ms and a margin) *)
        receive ~mark:rm ~at:(window (cycles 0) first) ~else_:[ goto retry ] rec_rx rchar;
        goto Got ]
  | Next ->
      [ fresh;
        receive ~from:rm ~mark:rm ~at:next_char ~else_:[ goto Garbled ] rec_rx rchar;
        goto Got ]
  | Got ->
      [ branch (~:pok) [ bad := vdd ];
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
            send rec_tx [ ch7 [ field c ] ];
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
      | s -> reply_states ~retry:Retry ~first:(us 16670) s) ]

(* a service request: wait for an unprompted "a<CR><LF>".
   GAP (G-AT-CONST): a window's bounds are constants, so the run-time
   listening time is a [stable] timer in an [~on], as in v1 (stopped by
   the first character). *)
let%var listening = bits 1

let%transaction listen =
  [ listening := vdd;
    machine Reply ~on:[ (stable listening ~for_:(cycles_of listen_ms), Retry) ] (function
      | Retry -> [ fail No_response ]
      | Reply ->
          [ nin := zero 8;
            bad := gnd;
            receive ~mark:rm rec_rx rchar;
            listening := gnd;
            goto Got ]
      | s -> reply_states ~retry:Retry ~first:(us 16670) s) ]

let%process recorder = [ transact; listen ]

(* ---------------- Sensor ---------------- *)

let%pin sen_sdi = inout
let sen_tx = line ~tx:sen_sdi ~inverted:true ~bit_order:Lsb_first (Timing.period bit)
let sen_rx = line ~rx:sen_sdi ~inverted:true ~bit_order:Lsb_first (Timing.period bit)
let%param address = bits 7

(* the host's answer to a command, ending with LF; bit 7: send the CRC before this character *)
let%from_host response = bits 8 ~depth:80
let%from_host srq = bits 7 ~depth:4 (* a service request's characters, ending with LF *)
let%to_host commands = bits 8 (* each addressed command's characters (bit 7: last) *)
let%anchor sm = anchor (* the start bit of the last command character *)

let%var sc = bits 7 and s7 = bits 7 and so = bits 8 and n = bits 4 and ours = bits 1 and awake = bits 1 and talking = bits 1
let%var spok = bits 1 and crc = bits 16 and kb = bits 3

(* spacing for 9 ms: a break (>= 6.5, <= 12) *)
let break_seen = stable (is sen_sdi high) ~for_:(ms 9)

(* 100 ms of marking: back to sleep *)
let dozed = stable (awake &: is sen_sdi low) ~for_:(ms 100)

type sstate = Sleep | Woke | Cmd | First | More | Rx | Check | Ack | Host | Talk | Srq_mark | Srq_talk

let schar = [ ch7 ~ok:spok ~else_:[ goto Cmd ] [ field sc ] ]

(* an answer's start bit 8.4 to 15 ms after the command's stop bit (from
   the '!' character's start bit: marking 8.33 ms at least, as the
   standard asks; at once if the host answered later than 8.4 ms) *)
let answer_at = window (cycles (char_len + 504_000)) (cycles (char_len + 900_000))
let crc_step x =
  seq [ crc := crc ^: (zero 9 @: x); loop ~index:kb (of_int ~width:4 8) [ crc := mux2 crc.:[0, 0] (srl crc 1 ^: of_int ~width:16 0xA001) (srl crc 1) ] ]
let crc_char k = vdd @: crc.:[(6 * k) + 5, 6 * k] (* 0x40 | 6 bits *)
let crc_hi = vdd @: zero 2 @: crc.:[15, 12]

let%transaction serve =
  [ machine Sleep ~on:[ (break_seen, Woke); (dozed, Sleep); (has_data srq &: awake &: ~:talking, Srq_mark) ] (function
      | Sleep -> [ awake := gnd; talking := gnd; wait break_seen; goto Woke ]
      | Woke ->
          [ awake := gnd;
            wait (is sen_sdi low) (* the break's end: marking *);
            (* GAP (G-TOOK-START-INV): the checker takes this wait as one
               that can end on a chars start bit's fall, but the line is
               inverted (its start bit is a rise); a hold between *)
            fresh;
            awake := vdd;
            goto Cmd ]
      | Cmd -> [ n := zero 4; ours := gnd; talking := gnd; goto First ]
      | First -> [ receive ~mark:sm sen_rx schar; goto Rx ]
      | More -> [ fresh; receive ~from:sm ~mark:sm ~at:next_char ~else_:[ goto Cmd ] sen_rx schar; goto Rx ]
      | Rx ->
          [ branch (~:spok) [ goto Cmd ] (* a parity error: no answer *);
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
      | Host ->
          [ (* the host answers within 5.5 ms of the '!' character's stop bit *)
            wait ~from:sm ~timeout:(cycles (char_len + 330_000)) ~else_:[ goto Cmd ] (has_data response);
            talking := vdd;
            crc := zero 16;
            drive sen_sdi low;
            pop response ~into:so;
            send ~from:sm ~at:answer_at sen_tx [ ch7 [ field so.:[6, 0] ] ];
            crc_step so.:[6, 0];
            goto Talk ]
      | Talk ->
          [ pop response ~into:so;
            branch so.:[7, 7] [ send sen_tx [ ch7 [ field crc_hi; field (crc_char 1); field (crc_char 0) ] ] ];
            send sen_tx [ ch7 [ field so.:[6, 0] ] ];
            crc_step so.:[6, 0];
            branch (so.:[6, 0] ==:. lf) [ awake := vdd; goto Cmd ];
            goto Talk ]
      | Ack ->
          [ talking := vdd;
            drive sen_sdi low;
            send ~from:sm ~at:answer_at sen_tx [ ch7 [ field address; reserved (of_int ~width:7 cr); reserved (of_int ~width:7 lf) ] ];
            awake := vdd;
            goto Cmd ]
      | Srq_mark ->
          [ talking := vdd;
            drive sen_sdi low;
            hold (us 8400) (* marking 8.33 ms *);
            pop srq ~into:s7;
            send sen_tx [ ch7 [ field s7 ] ];
            goto Srq_talk ]
      | Srq_talk ->
          [ branch (s7 ==:. lf) [ awake := vdd; goto Cmd ];
            pop srq ~into:s7;
            send sen_tx [ ch7 [ field s7 ] ];
            goto Srq_talk ]) ]

let%process sensor = [ serve ]
