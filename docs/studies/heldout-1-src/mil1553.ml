(* MIL-STD-1553B remote terminal (Notice 2), one bus (A), 1 Mbit/s.

     word = 20 bit times: sync (3) | 16 bits, MSB first | odd parity
     sync: command/status = 1.5 us positive, 1.5 us negative;
           data           = 1.5 us negative, 1.5 us positive
           (not valid Manchester: no transition at 0.5 / 2.5 us)
     bits: Manchester II, a 1 = positive then negative
     command: RT address(5) T/R(1) subaddress/mode(5) word count/mode code(5)
     status:  RT address(5) ME INSTR SR 000 BCR BUSY SSF DBCA TF

   BC->RT (T/R 0): command, N data words contiguous; RT answers status.
   RT->BC (T/R 1): command; RT answers status, then N data words.
   N = word count (0 = 32). RT response time 4..12 us, mid-parity bit of
   the last word to mid-sync of the status. Broadcast (address 31): no
   status; BCR is set. Mode codes (subaddress 0 or 31): 0..15 no data
   word, 16..31 one data word in the T/R direction. The status word's ME
   and BCR keep until the next valid command other than Transmit Status
   (2) and Transmit Last Command (18).

   Transceiver (e.g. HI-1573): [tx] high drives the bus positive, low
   negative, while [tx_en]; [rx] / [rx_n] are high while the bus is
   positive / negative (both low when idle).

   The DSL's Manchester is IEEE 802.3's (a 1 = low then high), 1553's is
   the other way round, so every word goes on the wire complemented: sent
   as ~w, read into r = ~w. Odd parity of w is then exactly the even 1-bit
   crc of ~w (16 bits: parity(~w) = parity(w), and the bit sent as x is
   1553's ~x).

   WORKAROUND (sync): the sync is not Manchester, so it is two [drive]s
   and [hold]s; the first lands at the release of the word before (the end
   of its parity bit), so data words stay contiguous. A sync is read by a
   [stable] of rx (command) or rx_n (data) over 75 cycles (1.25 us; data
   holds a level at most 1 us), the mid-sync edge times a [hold] that
   starts the Manchester reader after the sync, before the first bit's
   middle (a 30-cycle window).
   GAP: the reader reports no Manchester error (a bit without a middle
   transition); 1553 4.4.1.1 / 4.4.3.6 require the RT to reject the word.
   GAP: one bus; a dual-redundant RT needs bus B on another engine and the
   two engines share no state ("superseding command on the other bus"). *)
open Protodsl.Proto

let%pin tx = output and tx_en = output
let%pin rx = input and rx_n = input

let manch = line ~tx ~rx ~idle:low ~coding:Manchester (Timing.period (us 1))
let cmd_sync = stable (is rx high) ~for_:(cycles 75)
let data_sync = stable (is rx_n high) ~for_:(cycles 75)
let mid_sync = rises rx |: falls rx
let parity ?ok items = crc ~width:1 ~poly:1 ?ok items

let env n d = match Sys.getenv_opt n with Some s -> int_of_string s | None -> d

(* sync drives: the first lands at the release, the second 90 cycles on;
   the Manchester send starts the cycle after its run *)
let h1 = env "H1" 89 and h2 = env "H2" 80

(* from the mid-sync edge (seen 2 late, the wait acting 1 later) to a
   start in the window after the sync's end, before the first middle *)
let hr = env "HR" 100

let tx_word ~cmd w =
  seq
    [ drive tx (if cmd then high else low);
      hold (cycles h1);
      drive tx (if cmd then low else high);
      hold (cycles h2);
      send manch [ parity [ field (~:w) ] ] ]

(* after a sync's [stable]: the rest of the sync and the word, into r *)
let rx_word_into r pok = seq [ wait mid_sync; hold (cycles hr); receive manch [ parity ~ok:pok [ field r ] ] ]
let%var r = bits 16 and pok = bits 1
let rx_word = rx_word_into r pok

(* ---------------- Remote terminal ---------------- *)

let%param rt_addr = bits 5
let%param status_flags = bits 5 (* SR, BUSY, SSF, DBCA, TF as the subsystem sets them *)
let%param bit_word = bits 16 and vector_word = bits 16
let%from_host tx_words = bits 16 ~depth:32 (* data for RT->BC transfers, in order *)
let%to_host rx_words = bits 18 ~depth:40 (* tag(2): 0 command, 1 data, 2 message error; word *)

let%var cmd = bits 16 and last_cmd = bits 16 and n = bits 6 and w = bits 16
let%var me = bits 1 and bcr = bits 1 and busy = bits 1 and mode = bits 1 and tr = bits 1 and data_word = bits 1 and more = bits 1

(* mid-parity of the last word to mid-sync: 6 us *)
let response = env "RESP" 265

type st = Idle | Command | Rx_data | Respond | Tx_data | Bad

let field_addr = cmd.:[15, 11]
let code = cmd.:[4, 0]

let status = rt_addr @: me @: gnd @: status_flags.:[4, 4] @: zero 3 @: bcr @: (busy |: status_flags.:[3, 3]) @: status_flags.:[2, 0]

let rt = function
  | Idle -> [ wait cmd_sync; rx_word; branch (~:pok) [ goto Idle ]; cmd := ~:r; goto Command ]
  | Command ->
      [ branch ((field_addr <>: rt_addr) &: (field_addr <>:. 31)) [ goto Idle ];
        push rx_words (of_int ~width:2 0 @: cmd);
        mode := (cmd.:[9, 5] ==:. 0) |: (cmd.:[9, 5] ==:. 31);
        tr := cmd.:[10, 10];
        (* the status keeps ME and BCR for Transmit Status and Last Command *)
        branch (~:(mode &: tr &: ((code ==:. 2) |: (code ==:. 18)))) [ me := gnd; bcr := gnd ];
        busy := gnd;
        branch mode
          [ data_word := msb code; n := of_int ~width:6 1 ]
          ~else_:[ data_word := vdd; n := mux2 (code ==:. 0) (of_int ~width:6 32) (gnd @: code) ];
        branch (data_word &: ~:tr) [ goto Rx_data ];
        goto Respond ]
  | Rx_data ->
      [ wait data_sync ~timeout:(cycles 140) ~else_:[ goto Bad ];
        rx_word;
        branch (~:pok) [ goto Bad ];
        push rx_words (of_int ~width:2 1 @: ~:r);
        n := n -:. 1;
        branch (n <>:. 0) [ goto Rx_data ];
        goto Respond ]
  | Respond ->
      [ branch (field_addr ==:. 31) [ bcr := vdd; last_cmd := cmd; goto Idle ] (* broadcast: no status *);
        (* RT->BC data must all be there, or the RT answers busy, no data *)
        branch (data_word &: tr &: ~:mode &: ~:(has_data tx_words ~words:n)) [ busy := vdd ];
        more := data_word &: tr &: ~:busy;
        hold (cycles response);
        drive tx_en high;
        tx_word ~cmd:true status;
        (* the release ends the parity bit 14 cycles after the send: tx_en
           goes low with it if this run is shorter *)
        branch more [ goto Tx_data ];
        drive tx_en low;
        branch (~:(mode &: (code ==:. 18))) [ last_cmd := cmd ];
        goto Idle ]
  | Tx_data ->
      [ branch mode [ w := mux2 (code ==:. 18) last_cmd (mux2 (code ==:. 19) bit_word vector_word) ] ~else_:[ pop tx_words ~into:w ];
        n := n -:. 1;
        tx_word ~cmd:false w;
        branch (n <>:. 0) [ goto Tx_data ];
        drive tx_en low;
        branch (~:(mode &: (code ==:. 18))) [ last_cmd := cmd ];
        goto Idle ]
  | Bad -> [ me := vdd; push rx_words (of_int ~width:2 2 @: cmd); goto Idle ]

let%transaction serve = [ machine Idle rt ]
let%process remote_terminal = [ serve ]

(* ---------------- A bus controller / monitor, for the bench ---------------- *)

let%from_host bc_words = bits 17 (* bit 16: command sync; words of one message, back to back *)
let%param bc_count = bits 6
let%var bw = bits 17 and bn = bits 6

type bst = Word

let%transaction send_words =
  [ bn := bc_count;
    drive tx_en high;
    machine Word (function
      | Word ->
          [ pop bc_words ~into:bw;
            branch (msb bw) [ tx_word ~cmd:true bw.:[15, 0] ] ~else_:[ tx_word ~cmd:false bw.:[15, 0] ];
            bn := bn -:. 1;
            branch (bn <>:. 0) [ goto Word ] ]);
    drive tx_en low ]

let%process bus_controller = [ send_words ]

let%to_host heard = bits 18 (* 1 command/status sync, parity ok, word *)
let%var csync = bits 1 and mr = bits 16 and mpok = bits 1

let%transaction monitor =
  [ forever [ wait (cmd_sync |: data_sync); csync := is rx high; rx_word_into mr mpok; push heard (csync @: mpok @: ~:mr) ] ]

let%process bus_monitor = [ monitor ]

let%program rt_board = chip [ place remote_terminal [ tx => uo 0; tx_en => uo 1; rx => ui 0; rx_n => ui 1 ] ]

let%program bench_board =
  chip ~engines:Chip.[ times 3 std ]
    [ place remote_terminal [ tx => uo 0; tx_en => uo 1; rx => ui 0; rx_n => ui 1 ];
      place bus_controller [ tx => uo 2; tx_en => uo 3 ];
      place bus_monitor [ rx => ui 2; rx_n => ui 3 ] ]

let programs = [ ("mil1553_rt", rt_board); ("mil1553_bench", bench_board) ]
