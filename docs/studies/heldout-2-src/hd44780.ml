(* HD44780U LCD controller, 4-bit interface, MPU side (Hitachi HD44780U
   datasheet ADE-207-272(Z) '99.9 Rev 0.0: "Interfacing to the MPU",
   Figure 9 (4-bit transfer), "Initializing by Instruction" Figure 24,
   Table 6 (instructions, execution times), AC characteristics
   VCC = 4.5-5.5 V, Figures 25/26 (write/read timing)).

     pins: RS, R/W, E (ours, push-pull), DB7..DB4 (bidirectional; DB3..DB0
           unconnected). Data is latched by the LCD on E's fall; on a read
           the LCD drives DB tDDR <= 160 ns after E's rise and holds it
           tDHR >= 5 ns after the fall.
     4-bit: every byte is two E cycles, high nibble first (Figure 9).
     timing (5 V): tcycE >= 500 ns, PWEH >= 230 ns, tAS >= 40 ns (RS, R/W
           before E rise), tAH >= 10 ns, tDSW >= 80 ns (data before E
           fall), tH >= 10 ns.
     busy flag: RS=0 R/W=1 reads BF on DB7 with the address counter
           (AC6..4 in the first nibble, AC3..0 in the second); the next
           instruction may be written only once BF = 0.
     init by instruction (4-bit): > 15 ms after VCC; 0x3 (8-bit write: one
           E cycle); > 4.1 ms; 0x3; > 100 us; 0x3; 0x2 (now 4-bit); then
           with BF checking: function set 0x28, display off 0x08, clear
           0x01, entry mode 0x06 (and display on 0x0C here).

   E is the line's clock: ~sample:Fall ~idle:low, so a bit (a nibble on
   4 lanes) is E high (data changes t_hold in) then E low (latched at the
   fall). *)
open Protodsl.Proto

type error = Busy_timeout

let%pin rs = output and rw = output and e = output
let%pin d4 = inout and d5 = inout and d6 = inout and d7 = inout

let t_e_high = ns 240 (* PWEH 230 *)
let t_e_low = ns 270 (* tcycE 500 - PWEH *)
let t_gap = ns 270 (* between transfers: E low for tcycE, and tAS (40) before the next rise *)

let bus = lanes [ d7; d6; d5; d4 ]
let lcd = line ~tx:bus ~rx:bus (Timing.clocked ~sample:Fall ~idle:low e ~t_low:t_e_low ~t_high:t_e_high ~t_hold:(ns 20))

let%param power_wait = bits 24 (* cycles: 15 ms at 5 V, 40 ms at 2.7 V *)
let%param max_polls = bits 16 (* BF reads before Busy_timeout *)
let%param count = bits 8 (* bytes for read_data *)
let%result status = bits 8 (* BF and AC from [read_status] *)
let%from_host tokens = bits 9 (* bit 8: RS (1 data, 0 instruction); bits 7..0: the byte *)
let%to_host data_out = bits 8
let%var bf = bits 8 and polls = bits 16 and tok = bits 9 and rd = bits 8 and left = bits 8

type poll = Poll | Free

(* Read BF/AC (RS=0, R/W=1: two E cycles) until BF = 0. Ends with R/W
   low and RS low. *)
let busy_wait =
  seq
    [ polls := max_polls;
      machine Poll (function
        | Poll ->
            [ drive rs low;
              drive rw high;
              hold t_gap;
              receive lcd [ field bf ];
              branch (~:(msb bf)) [ goto Free ];
              branch (polls ==:. 0) [ fail Busy_timeout ];
              polls := polls -:. 1;
              goto Poll ]
        | Free -> [ drive rw low; hold t_gap ]) ]

let nibble v = seq [ send lcd [ reserved (of_int ~width:4 v) ] ]

let instr v = seq [ busy_wait; send lcd [ reserved (of_int ~width:8 v) ] ]

let%transaction init =
  [ drive rs low;
    drive rw low;
    hold (cycles_of ~min:(ms 15) power_wait);
    nibble 0x3;
    hold (us 4200);
    nibble 0x3;
    hold (us 110);
    nibble 0x3;
    hold (us 40) (* BF cannot be checked yet: the execution time *);
    nibble 0x2 (* function set, 8-bit form: now 4-bit; BF can be checked from here *);
    instr 0x28 (* 4-bit, 2 lines, 5x8 *);
    instr 0x08 (* display off *);
    instr 0x01 (* clear *);
    instr 0x06 (* entry mode: increment, no shift *);
    instr 0x0C (* display on *) ]

type wstate = Next | Done

(* Every token in [tokens]: wait for BF = 0, then write it (RS from bit 8). *)
let%transaction write =
  [ machine Next (function
      | Next ->
          [ branch (~:(has_data tokens)) [ goto Done ];
            pop tokens ~into:tok;
            busy_wait;
            branch (msb tok) [ drive rs high ] ~else_:[ drive rs low ];
            hold t_gap;
            send lcd [ field (tok.:[7, 0]) ];
            goto Next ]
      | Done -> []) ]

(* [count] bytes of DDRAM/CGRAM from the address counter (RS=1, R/W=1). *)
let%transaction read_data =
  [ left := count;
    machine Next (function
      | Next ->
          [ branch (left ==:. 0) [ goto Done ];
            busy_wait;
            drive rs high;
            drive rw high;
            hold t_gap;
            receive lcd [ field rd ];
            push data_out rd;
            left := left -:. 1;
            goto Next ]
      | Done -> []) ]

let%transaction read_status = [ drive rs low; drive rw high; hold t_gap; receive lcd [ field status ] ]

let%process lcd_controller = [ init; write; read_data; read_status ]

let%program hd44780_board =
  chip
    [ place lcd_controller
        [ rs => uo 0; rw => uo 1; e => uo 2; d4 => uio 0; d5 => uio 1; d6 => uio 2; d7 => uio 3 ] ]

let programs = [ ("hd44780", hd44780_board) ]
