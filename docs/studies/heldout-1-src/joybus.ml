(* Nintendo joybus (N64 and GameCube controller port), console (host) and
   controller (device) sides. Not a published standard: the community
   descriptions (e.g. "N64 controller protocol", "GameCube controller
   protocol" write-ups) agree on:

     one data line, open drain, pulled up to 3.3 V; 4 us bit cells
       0: 3 us low, 1 us high      1: 1 us low, 3 us high
     console: command bytes MSB first, then a stop bit (1 us low, released)
     controller: answers ~2..4 us after the console's stop bit, MSB first,
       then its stop bit (2 us low, released)

     N64:  0x00 info / 0xFF reset -> 3 bytes (type 0x0500, pak status)
           0x01 buttons           -> 4 bytes (buttons 16, stick x, stick y)
     GC:   0x00 info              -> 3 bytes (type 0x0900, status)
           0x40 0x03 0x0r poll    -> 8 bytes (buttons 16, sticks, triggers)

   A bit is read 2 us into its cell: high for a 1, low for a 0, which is
   the raw level the pulses reader returns. *)
open Protodsl.Proto

type error = No_device | Bad_length

let cell = Timing.pulses ~zero:[ (low, us 3); (released, us 1) ] ~one:[ (low, us 1); (released, us 3) ] ~read:(us 2) ()

(* ---------------- Console ---------------- *)

let%pin data = open_drain
let bus = line ~tx:data ~rx:data ~bit_order:Msb_first cell

let%param command = bits 24 (* the command bytes, first in bits 23..16 *)
let%param command_bytes = bits 2 (* 1..3 *)
let%param reply_bytes = bits 4 (* 1..8 *)
let%to_host reply = bits 8 ~depth:8
let%var nbits = bits 5

(* No answer: the line has stayed high for 40 us after the stop bit. *)
let silent = stable (is data high) ~for_:(us 40)

type poll_state = Reply | Silent

let%transaction poll =
  [ branch ((command_bytes ==:. 0) |: (reply_bytes ==:. 0)) [ fail Bad_length ];
    nbits := mux command_bytes [ of_int ~width:5 0; of_int ~width:5 8; of_int ~width:5 16; of_int ~width:5 24 ];
    (* the command and the console stop bit, a 1 *)
    send bus [ field ~bits:nbits command; reserved vdd ];
    machine Reply ~on:[ (silent, Silent) ] (function
      | Reply ->
          (* GAP: the reply's stop bit (2 us low) is neither symbol; it is not
             read (the transfer ends with the last data bit) *)
          [ receive bus [ stream reply ~words:reply_bytes ] ]
      | Silent -> [ fail No_device ]) ]

let%process console = [ poll ]

(* ---------------- Controller ---------------- *)

let%pin pad = open_drain
let pad_bus = line ~tx:pad ~rx:pad ~bit_order:Msb_first cell

(* The pad's state from the host: buttons 16, stick x 8, stick y 8 (N64);
   the GC answer adds c-stick x/y and triggers l/r. *)
let%param gamecube = bits 1
let%from_host pad_state = bits 64
let%var state = bits 64 and cmd = bits 8 and arg = bits 16 and stop = bits 1

let reply_items items = items @ [ reserved gnd (* see the stop bit below *) ]

(* the controller's stop bit: 2 us low, then released *)
let stop_bit = seq [ drive pad low; hold (us 2); drive pad released ]

(* ~2 us after the console stop bit's 4 us cell (its read is 2 us into it) *)
let turnaround = hold (us 4)

type pad_state_ = Command | Info | Buttons | Gc_poll | Skip

let answer items = seq [ turnaround; send pad_bus items; stop_bit; goto Command ]

let%transaction controller =
  [ machine Command (function
      | Command ->
          [ branch (has_data pad_state) [ pop pad_state ~into:state ];
            receive pad_bus [ field cmd ];
            branch ((cmd ==:. 0x00) |: (cmd ==:. 0xFF)) [ goto Info ];
            branch ((cmd ==:. 0x01) &: ~:gamecube) [ goto Buttons ];
            branch ((cmd ==:. 0x40) &: gamecube) [ goto Gc_poll ];
            goto Skip ]
      | Info ->
          [ receive pad_bus [ field stop ];
            answer
              [ branch gamecube [ reserved (of_int ~width:16 0x0900) ] ~else_:[ reserved (of_int ~width:16 0x0500) ];
                reserved (zero 8) (* no pak / status *) ] ]
      | Buttons -> [ receive pad_bus [ field stop ]; answer [ field state.:[63, 32] ] ]
      | Gc_poll -> [ receive pad_bus [ field arg; field stop ]; answer [ field state ] ]
      | Skip (* an unknown command: wait until the line is quiet *) -> [ wait (stable (is pad high) ~for_:(us 20)); goto Command ]) ]

let%process pad_device = [ controller ]

let%program joybus_board = chip [ place console [ data => uio 0 ]; place pad_device [ pad => uio 0 ] ]
let programs = [ ("joybus", joybus_board) ]
