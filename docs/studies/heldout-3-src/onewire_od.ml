(* 1-Wire overdrive master (Maxim AN126 "1-Wire Communication Through
   Software", Table 1 "Recommended delays", overdrive column; ROM
   commands as in the DS2431 data sheet: 3C Overdrive Skip ROM, 69
   Overdrive Match ROM, CC Skip ROM).

     standard reset/presence | 3C at standard speed | (devices now in overdrive)
     overdrive reset/presence | CC | function bytes | read bytes   (all at overdrive)

   AN126 Table 1 (us)        A    B    C    D    E    F    G    H    I    J
     standard                6   64   60   10    9   55    0  480   70  410
     overdrive             1.0  7.5  7.5  2.5  1.0    7  2.5   70  8.5   40
   Write 1: low A, released B. Write 0: low C, released D. Read: low A,
   released, sample at A + E, then F. Reset: G, low H, release, sample
   presence after I, then J.

   dq is open drain with a pull-up. Bytes go bit 0 first. *)
open Protodsl.Proto

type error = Bus_short | No_presence

let%pin dq = open_drain

(* AN126 Table 1, standard: write 1 = A low + B released (70 us slot),
   write 0 = C low + D released (70 us), read at A + E = 15 us. *)
let standard =
  line ~tx:dq ~rx:dq ~bit_order:Lsb_first
    (Timing.pulses ~zero:[ (low, us 60); (released, us 10) ] ~one:[ (low, us 6); (released, us 64) ] ~read:(us 15) ())

(* AN126 Table 1, overdrive: write 1 = A 1.0 low + B 7.5 released (8.5 us),
   write 0 = C 7.5 low + D 2.5 released (10 us). Read slot = a write-1
   that a device holds low; the master samples at A + E = 2.0 us.
   Read slots: the read slot's F (7 us) is shorter than the write-1
   symbol's B (7.5 us); the language has one symbol for both (the read
   slot is a 1 a device may pull low), so read slots are 8.5 us, not 9:
   inside the spec (tSLOT od 6..16 us, DS2431 table "overdrive"). *)
let overdrive =
  line ~tx:dq ~rx:dq ~bit_order:Lsb_first
    (Timing.pulses ~zero:[ (low, ns 7_500); (released, ns 2_500) ] ~one:[ (low, ns 1_000); (released, ns 7_500) ] ~read:(ns 2_000) ())

let%var present = bits 1

(* AN126 "Reset": wait G, drive low H, release, sample after I, wait J. *)
let reset_presence ~g ~h ~i ~j =
  seq
    [ branch (is dq low) [ fail Bus_short ];
      hold g;
      drive dq low;
      hold h;
      drive dq released;
      hold i;
      present := is dq low;
      hold j;
      branch (is dq low) [ fail Bus_short ];
      branch (~:present) [ fail No_presence ] ]

(* Table 1 standard G 0 (a hold takes at least a cycle: 1 cycle), H 480, I 70, J 410 *)
let std_reset = reset_presence ~g:(cycles 1) ~h:(us 480) ~i:(us 70) ~j:(us 410)

(* Table 1 overdrive G 2.5, H 70, I 8.5, J 40 *)
let od_reset = reset_presence ~g:(ns 2_500) ~h:(us 70) ~i:(ns 8_500) ~j:(us 40)

let%param writes = bits 8 and reads = bits 8
let%from_host tx_bytes = bits 8 ~depth:64
let%to_host rx_bytes = bits 8 ~depth:64

(* One frame per speed: the ROM command, the writes, the read slots.
   WORKAROUND (barrel): split into a transfer per part (behind a [branch]
   on writes/reads), the barrel model finds the next transfer's first
   symbol 60-90 cycles late after the one before at 8.5 us a bit; one
   frame keeps the grid (a 0-word stream sends nothing). *)
let od_frame rom = send overdrive [ reserved (of_int ~width:8 rom); stream tx_bytes ~words:writes; by_receiver [ stream rx_bytes ~words:reads ] ]

(* DS2431 "Overdrive Skip ROM [3Ch]": issued at standard speed, it puts
   every device in overdrive; what follows is at overdrive. *)
let%transaction enter_overdrive = [ std_reset;
    send standard [ reserved (of_int ~width:8 0x3C) ];
    (* WORKAROUND (barrel): the overdrive frame right after the standard one is
       late on the barrel (a fresh transfer queued after the last one's
       release, 22 cycles late with 1 us between); AN126 allows any recovery
       time between slots (tREC od >= 1 us): 2 us here *)
    hold (us 2);
    send overdrive [ stream tx_bytes ~words:writes; by_receiver [ stream rx_bytes ~words:reads ] ] ]

(* AN126: an overdrive reset (H 70 us) keeps devices in overdrive. Skip
   ROM (CC) at overdrive, then the function bytes. *)
let%transaction od_command = [ od_reset; od_frame 0xCC ]

(* AN126: a standard reset (480 us) returns every device to standard speed. *)
let%transaction to_standard = [ std_reset ]

let%process onewire_od_master = [ enter_overdrive; od_command; to_standard ]
let%program onewire_od_board = chip [ place onewire_od_master [ dq => uio 0 ] ]
let programs = [ ("onewire_od_board", onewire_od_board) ]
