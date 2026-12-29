(* STM8 SWIM host (ST UM0470 "STM8 SWIM communication protocol and debug
   module"; section numbers as recalled, not re-checked against the text).

   One open-drain wire with a pull-up, and the target's NRST (open drain).
   - Entry (3.1, "SWIM entry"): with NRST low, the host sends 4 pulses at
     1 kHz (500 us low, 500 us high) then 4 at 2 kHz (250 us low, 250 us
     high); the target answers with a synchronisation pulse, the line low
     for 128 SWIM clock periods (16 us at HSI = 8 MHz).
   - Bits (4.1, "bit format"), the SWIM clock HSI = 8 MHz (125 ns = 7.5
     cycles at 60 MHz):
       low speed  22 periods (2.75 us): 0 = 20 low + 2 high, 1 = 2 low + 20 high
       high speed 10 periods (1.25 us): 0 =  8 low + 2 high, 1 = 2 low +  8 high
     each bit starts with a fall by its sender; a receiver tells them by
     the low time.
   - Frames (4.2): a header bit (0 from the host, 1 from the target), the
     data MSB first (a command: 3 bits; a byte: 8), an even parity bit over
     the data, then the receiver's ACK bit (1 = ACK, 0 = NACK: the sender
     sends the frame again).
   - Commands (4.3): SRST 000 (system reset), ROTF 001 (read on the fly),
     WOTF 010 (write on the fly). ROTF / WOTF: the command, then N (bytes),
     @E @H @L (24-bit address), then N data frames (WOTF: from the host;
     ROTF: from the target, each ACKed by the host).
   - SWIM_CSR at 0x7F80 (5.x): SAFE_MASK bit 7, SWIM_DM bit 5, HS bit 4.
   High speed is selected by writing HS; the host then uses the 10-period
   bits ([hs] param). *)
open Protodsl.Proto

type error = No_sync | Bad_sync | No_ack | Nacked | Parity

let%pin swim = open_drain and nrst = open_drain

(* 4.1: 1 SWIM clock = 7.5 cycles; every length below is a whole number
   of cycles. A receiver reads at the middle of the longest low time it
   could see as a 1 and the shortest it could see as a 0. *)
let low_speed =
  line ~tx:swim ~rx:swim
    (Timing.pulses ~zero:[ (low, cycles 150); (released, cycles 15) ] ~one:[ (low, cycles 15); (released, cycles 150) ] ~read:(cycles 82) ())
let high_speed =
  line ~tx:swim ~rx:swim
    (Timing.pulses ~zero:[ (low, cycles 60); (released, cycles 15) ] ~one:[ (low, cycles 15); (released, cycles 60) ] ~read:(cycles 37) ())

let%param hs = bits 1
let%param n = bits 8 (* ROTF / WOTF bytes, 1..255 *)
let%param address = bits 24
let%param retries = bits 4 (* NACKs tolerated per frame *)
let%from_host wdata = bits 8 ~depth:32 (* WOTF data; [connect] takes SWIM_CSR's value (0xA0) from here *)
let%to_host rdata = bits 8 ~depth:32
let%var b = bits 8 and hdr = bits 1 and ack = bits 1 and par_ok = bits 1 and armed = bits 1 and left = bits 8 and tries = bits 4
let%var k = bits 2 and wn = bits 8 and wa = bits 24
let%result sync_len = bits 12 (* the sync pulse, cycles *)

let parity ?ok v = crc ?ok ~width:1 ~poly:1 v (* even parity over the data bits *)

(* A pulses receive ends at its read; a send right after it on the line
   continues its grid, so its first symbol starts as the target's ends. *)
let line_of = function `Hs -> high_speed | `Ls -> low_speed

(* A frame from the host, then the target's ACK; on a NACK it is sent
   again, up to [retries] times. [self] is the state to repeat. *)
let with_ack l ~self ~next =
  [ armed := vdd (* restarts the ACK timeout *);
    receive (line_of l) [ field ack ];
    branch ack [ tries := zero 4; goto next ]
      ~else_:[ branch (tries ==: retries) [ fail Nacked ]; tries := tries +:. 1; goto self ] ]
let host_frame l data ~self ~next = send (line_of l) [ reserved gnd (* header: host *); parity data ] :: with_ack l ~self ~next

(* the command frames: header 0, 3 bits, their parity, as constants *)
let cmd_bits c = of_int ~width:5 ((c lsl 1) lor (((c lsr 2) lxor (c lsr 1) lxor c) land 1))
let cmd_frame l c ~self ~next = send (line_of l) [ reserved (cmd_bits c) ] :: with_ack l ~self ~next

type st = Cmd | Hdr | Next_hdr | Data | Next

(* the ACK timeout, 1 ms, around a transaction's frames: one [~on] (an
   engine class has at most 6 entries) *)
type tm = Go | Timeout
(* WORKAROUND (bit ends): a transaction ends at the read of the target's
   last ACK bit; the next one could start its first bit inside that
   symbol. So each starts with a low-speed bit time. *)
let with_timeout body =
  [ hold (cycles 165);
    machine Go ~on:[ (stable armed ~for_:(ms 1), Timeout) ] (function
      | Go -> (tries := zero 4) :: body @ [ armed := gnd ]
      | Timeout -> [ armed := gnd; fail No_ack ]) ]

(* the command, N and the address (one frame state for the 4 bytes),
   then [data] *)
let otf l ~cmd ~(data : st -> (st, error) step list) =
  machine Cmd (function
    | Cmd -> (k := zero 2) :: cmd_frame l cmd ~self:Cmd ~next:Hdr
    | Hdr -> (b := mux k [ wn; wa.:[23, 16]; wa.:[15, 8]; wa.:[7, 0] ]) :: host_frame l [ field b ] ~self:Hdr ~next:Next_hdr
    | Next_hdr -> [ branch (k ==:. 3) [ left := wn; goto Data ]; k := k +:. 1; goto Hdr ]
    | (Data | Next) as s -> data s)

(* WOTF: each byte from the host FIFO (popped once, sent again on a
   NACK); Data counts the bytes left *)
let wotf l =
  otf l ~cmd:0b010 ~data:(function
    | Data -> [ branch (left ==:. 0) [] ~else_:[ pop wdata ~into:b; left := left -:. 1; goto Next ] ]
    | _ -> host_frame l [ field b ] ~self:Next ~next:Data)

(* ROTF: each byte from the target: header 1, 8 bits, parity; our ACK is
   whether the parity held (a NACK: the target sends it again). The
   header is checked after the frame: as an [expect] it is a decision
   the barrel cannot make at high speed. *)
let rotf l =
  otf l ~cmd:0b001 ~data:(function
    | Data -> [ branch (left ==:. 0) [] ~else_:[ goto Next ] ]
    | _ ->
        [ armed := vdd;
          receive (line_of l) [ field hdr; parity ~ok:par_ok [ field b ] ];
          par_ok := par_ok &: hdr;
          send (line_of l) [ field par_ok ];
          branch par_ok [ push rdata b; left := left -:. 1; tries := zero 4; goto Data ]
            ~else_:[ branch (tries ==: retries) [ fail Parity ]; tries := tries +:. 1; goto Next ] ])

let speed f = branch hs [ f `Hs ] ~else_:[ f `Ls ]
let from_params = seq [ wn := n; wa := address ]

let%transaction wotf_tr = from_params :: with_timeout [ speed wotf ]
let%transaction rotf_tr = from_params :: with_timeout [ speed rotf ]

let srst l = machine Cmd (function Cmd -> cmd_frame l 0b000 ~self:Cmd ~next:Next | _ -> [])

let%transaction srst_tr = with_timeout [ speed srst ]

(* Entry under reset (3.1), then SWIM_CSR := SAFE_MASK | SWIM_DM (0xA0,
   from the FIFO: a WOTF of one byte at 0x7F80, low speed), then NRST
   released.
   WORKAROUND: one transaction, since pins rest (NRST released) when a
   transaction ends: NRST cannot be held low across transactions. *)
let pulse t = [ drive swim low; hold t; drive swim released ]

let%transaction connect =
  [ drive nrst low;
    hold (us 100);
    seq (List.concat (List.init 4 (fun _ -> pulse (us 500) @ [ hold (us 500) ])));
    seq (List.concat (List.init 3 (fun _ -> pulse (us 250) @ [ hold (us 250) ])));
    seq (pulse (us 250));
    (* the sync pulse: 128 SWIM clocks low (16 us = 960 cycles) *)
    (* [falls], not [is swim low]: our own release is seen 3 cycles late *)
    wait (falls swim) ~timeout:(ms 1) ~else_:[ fail No_sync ];
    wait (is swim high) ~elapsed:sync_len ~timeout:(us 100) ~else_:[ fail Bad_sync ];
    branch ((sync_len <:. 860) |: (sync_len >:. 1060)) [ fail Bad_sync ];
    hold (us 1);
    wn := of_int ~width:8 1;
    wa := of_int ~width:24 0x7F80;
    seq (with_timeout [ wotf `Ls ]);
    drive nrst released;
    hold (ms 1) ]

let%process swim_host = [ connect; srst_tr; wotf_tr; rotf_tr ]

(* 365 program words: the full engine class (std has 256) *)
let%program swim_board = chip ~engines:Chip.[ full ] [ place swim_host [ swim => uio 0; nrst => uio 1 ] ]
let programs = [ ("swim", swim_board) ]
