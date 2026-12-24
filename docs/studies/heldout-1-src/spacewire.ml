(* SpaceWire link (ECSS-E-ST-50-12C), 10 Mbit/s (the start-up rate).

     data-strobe: D carries the bits (NRZ); S changes in every bit time in
     which D does not, so D xor S toggles every bit (the receiver's clock).
     characters (bits LSB first after the flag):
       data     P 0 d0..d7               (10 bits)
       control  P 1 c0 c1                (4 bits): FCT 00, EOP 10 (c0=1),
                                          EEP 01, ESC 11
       NULL = ESC FCT, time-code = ESC + data char
     P: odd parity over the previous character's data/control bits, P and
     this character's flag.
     link state machine (8.5.2): ErrorReset (6.4 us) -> ErrorWait (12.8 us)
     -> Ready -> [LinkEnabled] Started (send NULLs; gotNULL within 12.8 us)
     -> Connecting (send FCTs + NULLs; gotFCT within 12.8 us) -> Run.
     Errors (disconnect: no D/S edge for 850 ns, parity, ESC errors, a
     character other than NULL before gotNULL) -> ErrorReset.

   GAP (DS coding): no data-strobe coding. TX WORKAROUND: a 2-pin [lanes]
   line (D, S) with every bit sent as a 2-bit item (d, d xor phase): every
   character has an even length, so the phase of bit j is fixed (S = ~D on
   even j, S = D on odd j). RX WORKAROUND: no line can read D at the edges
   of D xor S (a [clocked_by] clock is one pin, and reads one edge), so the
   receiver is a software loop, one [wait] on (D xor S xor phase) per bit.
   GAP (levels between transfers): a line's tx goes idle at the end of a
   transfer that does not continue its grid, but D and S must hold. The
   run between characters (parity, the next character) outlasts a bit, so
   every character is a fresh transfer, and the run right after it drives
   D and S back to their last levels; its drives land in the release
   cycle, which they win. The pause between characters (no edge) is a
   slow bit to the receiver; it stays far under the 850 ns disconnect.
   GAP (one process, half duplex): a process runs one timed step at a
   time; a link sends and receives at once, so TX and RX are two
   processes. They share no state, and the state machine needs gotNULL,
   gotFCT and the RX errors, and RX needs to be held in reset: four
   status nets go through four uio pins (an output of one process read as
   an input by the other). FCT credit is the host's: RX pushes each FCT,
   the host only pushes N-chars it has credit for, and pushes an FCT token
   when it has room for 8 more. *)
open Protodsl.Proto

let bit = match Sys.getenv_opt "BIT" with Some s -> int_of_string s | None -> 6 (* cycles: 10 Mbit/s *)

(* ---------------- transmitter + link state machine ---------------- *)

let%pin dout = output and sout = output
let%pin got_null_in = input and got_fct_in = input and rx_err_in = input
let%pin rx_enable = output

let ds = line ~tx:(lanes [ dout; sout ]) (Timing.period ~sample:(cycles 1) (cycles bit))

(* tokens: bit 8 = control (code in bits 1..0: 0 FCT, 1 EOP, 2 EEP, 3 ESC), else a data byte *)
let%from_host tx_chars = bits 9
let%param link_enabled = bits 1
let%result state_now = bits 3
let%var tok = bits 9 and f = bits 1 and par = bits 1 and p = bits 1 and lastd = bits 1 and timer = bits 1 and en = bits 1

(* bit j of a character as its (D, S) pair, D first *)
let pair j d =
  (* a mux of constants, not a concatenation: on lanes each part of a
     concatenation must be whole bit times *)
  let c v = of_int ~width:2 v in
  field (if j mod 2 = 0 then mux2 d (c 0b10) (c 0b01) else mux2 d (c 0b11) (c 0b00))

let after_char = seq [ branch lastd [ drive dout high; drive sout high ] ~else_:[ drive dout low; drive sout low ]; hold (cycles 1) ]

(* P = ~(parity of the previous character's data bits xor this flag) *)
let control c =
  (* c: a constant 2-bit code, c0 first *)
  let c0 = c land 1 and c1 = (c lsr 1) land 1 in
  seq
    [ p := ~:(par ^: vdd);
      send ds [ pair 0 p; reserved (of_int ~width:2 (if 1 = 0 then 0 else 0b11)) (* flag 1, phase 1: S = D = 1 *);
                reserved (of_int ~width:2 ((c0 lsl 1) lor (1 - c0))) (* j 2: S = ~D *);
                reserved (of_int ~width:2 ((c1 lsl 1) lor c1)) (* j 3: S = D *) ];
      lastd := (if c1 = 1 then vdd else gnd);
      after_char;
      par := (if c0 lxor c1 = 1 then vdd else gnd) ]

let data_char =
  let b i = select tok i i in
  seq
    [ p := ~:par;
      send ds ([ pair 0 p; reserved (of_int ~width:2 0b00) (* flag 0, j 1: S = D = 0 *) ] @ List.init 8 (fun i -> pair (i + 2) (b i)));
      lastd := b 7;
      after_char;
      par := reduce ~f:( ^: ) (List.init 8 b) ]

let null = seq [ control 3; control 0 ]

let fct = control 0
let next_token =
  seq
    [ pop tx_chars ~into:tok;
      branch (msb tok)
        [ branch (tok.:[1, 0] ==:. 0) [ fct ];
          branch (tok.:[1, 0] ==:. 1) [ control 1 ];
          branch (tok.:[1, 0] ==:. 2) [ control 2 ];
          branch (tok.:[1, 0] ==:. 3) [ control 3 ] ]
        ~else_:[ data_char ] ]

type link = Error_reset | Error_wait | Ready | Started | Connecting | Run | Send

let expired = stable timer ~for_:(ns 12_800)
let restart_timer = timer := ~:timer

type sub = Loop | To_error | To_next

(* Started, Connecting and Run share one sending machine (built once: the
   characters are unrolled code, ~100 words each on the barrel): NULLs, or
   in Run the host's tokens, until gotNULL / gotFCT (go = 1), an RX error
   or the 12.8 us timer (go = 0). Which applies is in vars. *)
let%var go = bits 1 and want_null = bits 1 and want_fct = bits 1 and timed = bits 1 and running = bits 1

let sending =
  machine Loop
    ~on:
      [ (is rx_err_in high, To_error);
        (expired &: timed, To_error);
        ((is got_null_in high &: want_null) |: (is got_fct_in high &: want_fct), To_next) ]
    (function
      | Loop -> [ branch (running &: has_data tx_chars) [ next_token ] ~else_:[ null ]; goto Loop ]
      | To_error -> [ go := gnd ]
      | To_next -> [ go := vdd ])

let tx_off = seq [ drive dout low; drive sout low ]
let set s = state_now := of_int ~width:3 s
let mode n f t r = seq [ want_null := n; want_fct := f; timed := t; running := r ]

let link_fsm = function
  | Error_reset -> [ set 0; tx_off; drive rx_enable low; par := gnd; hold (ns 6_400); goto Error_wait ]
  | Error_wait ->
      [ set 1;
        drive rx_enable high;
        wait (is rx_err_in high) ~timeout:(ns 12_800) ~else_:[ goto Ready ];
        goto Error_reset ]
  | Ready ->
      (* LinkEnabled = link_enabled, or autostart on a NULL received
         (params are not watchable: copy to a var) *)
      [ set 2;
        en := link_enabled;
        wait (is rx_err_in high |: en |: is got_null_in high);
        branch (is rx_err_in high) [ goto Error_reset ];
        goto Started ]
  | Started -> [ set 3; restart_timer; mode vdd gnd vdd gnd; goto Send ]
  | Connecting -> [ set 4; restart_timer; fct; mode gnd vdd vdd gnd; goto Send ]
  | Run -> [ set 5; mode gnd gnd gnd vdd; goto Send ]
  | Send ->
      [ sending;
        hold (cycles 1);
        branch (~:go) [ goto Error_reset ];
        branch want_null [ goto Connecting ];
        goto Run ]

(* an inner machine's ~on goes to its own states: it sets [go] and ends,
   the outer state jumps on it (no ~on to an outer state) *)
let%transaction link = [ machine Error_reset link_fsm ]
let%process spw_tx = [ link ]

(* ---------------- receiver ---------------- *)

let%pin din = input and sin = input
let%pin got_null = output and got_fct = output and rx_err = output
let%pin enabled = input

(* to host: 0 + data byte, 1 + 0 FCT, 1 + 1 EOP, 1 + 2 EEP, 1 + 4 + byte time-code *)
let%to_host rx_tokens = bits 10
let%var ph = bits 1 and v = bits 1 and acc = bits 1 and rpar = bits 1 and flag = bits 1 and c0 = bits 1 and c1 = bits 1
let%var esc = bits 1 and sh = bits 7 and byte_ = bits 8 and k = bits 4 and nulled = bits 1

let x = is din high ^: is sin high

type rx = Reset | Hunt | Par | Flag | Ctrl | Data | Fail

(* one bit: D xor S toggles; no edge for 850 ns is a disconnect *)
let get r = seq [ wait (x ^: ph) ~timeout:(ns 850) ~else_:[ goto Fail ]; r := is din high; ph := ~:ph ]

let tok_ t = push rx_tokens t

let rx_fsm = function
  | Reset ->
      [ drive got_null low; drive got_fct low; drive rx_err low; esc := gnd; nulled := gnd; sh := zero 7;
        wait (is enabled high);
        ph := x;
        (* the first edge may take as long as the other side's start-up *)
        wait (x ^: ph);
        goto Hunt ]
  | Hunt (* the first NULL: ...1 1 1 | 0 1 0 0 (ESC's flag d0 d1, FCT's P flag d0 d1) *) ->
      [ get v;
        sh := sh.:[5, 0] @: v;
        branch (sh ==:. 0b1110100) [ drive got_null high; nulled := vdd; rpar := gnd; goto Par ];
        goto Hunt ]
  | Par -> [ get v; acc := rpar ^: v; goto Flag ]
  | Flag ->
      [ get flag;
        branch (~:(acc ^: flag)) [ goto Fail (* parity *) ];
        branch flag [ goto Ctrl ];
        k := of_int ~width:4 8;
        rpar := gnd;
        goto Data ]
  | Ctrl ->
      [ get c0;
        get c1;
        rpar := c0 ^: c1;
        branch (c0 &: c1) [ branch esc [ goto Fail (* ESC ESC *) ]; esc := vdd; goto Par ];
        branch (~:(c0 |: c1))
          [ branch esc [ esc := gnd; goto Par (* NULL *) ];
            drive got_fct high;
            tok_ (of_int ~width:10 0x200);
            goto Par ];
        branch esc [ goto Fail (* ESC EOP / ESC EEP *) ];
        tok_ (of_int ~width:8 0x80 @: c1 @: c0);
        goto Par ]
  | Data ->
      [ get v;
        byte_ := v @: byte_.:[7, 1];
        rpar := rpar ^: v;
        k := k -:. 1;
        branch (k <>:. 0) [ goto Data ];
        branch esc [ esc := gnd; tok_ (of_int ~width:2 0b11 @: byte_) (* time-code *); goto Par ];
        tok_ (gnd @: gnd @: byte_);
        goto Par ]
  | Fail -> [ drive rx_err high; wait (is enabled low); goto Reset ]

let%transaction receive_link = [ machine Reset ~on:[ (is enabled low, Reset) ] rx_fsm ]
let%process spw_rx = [ receive_link ]

(* one link end: TX and RX, the status nets on uio 3..6 *)
(* TX's unrolled characters take 321 program words: a full engine *)
let%program spacewire_board =
  chip ~engines:Chip.[ std; full ]
    [ place spw_tx
        [ dout => uo 0; sout => uo 1; got_null_in => uio 3; got_fct_in => uio 4; rx_err_in => uio 5; rx_enable => uio 6 ];
      place spw_rx [ din => ui 0; sin => ui 1; got_null => uio 3; got_fct => uio 4; rx_err => uio 5; enabled => uio 6 ] ]

let programs = [ ("spacewire", spacewire_board) ]
