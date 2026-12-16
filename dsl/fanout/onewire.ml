(* 1-Wire bus master, standard speed and overdrive (Maxim AN126 "1-Wire
   Communication Through Software"; AN187 "1-Wire Search Algorithm"; AN27
   for the CRC; ROM commands as in the DS18B20 and DS2431 data sheets).

     reset/presence | ROM command | [ROM id, 64 bits] | function bytes ...

   ROM commands: 55 Match, CC Skip, F0 Search, EC Alarm Search, 3C
   Overdrive Skip, 69 Overdrive Match. Bytes go bit 0 first. The master
   starts every time slot by pulling the bus low; how long it stays low is
   the bit (AN126 "1-Wire operations"). A device sends a 0 by holding the
   bus low through a read slot the master started.

   dq is open drain with a 4.7k pull-up. spu (high = on) drives an
   external pFET: the strong pullup that powers parasite devices during a
   conversion or an EEPROM copy. *)
open Protodsl.Proto

type error = Bus_short | No_presence | No_devices | Rom_crc | Search_done

let%pin dq = open_drain
let%pin spu = output

(* AN126 Table 1, recommended times. A 1 is low for A, then released for
   B; a 0 low for C, released for D. A read slot is a 1 that a device may
   hold low; the master reads it A + E after the slot starts (a little
   less than 15 us, 2 us: the device lets go then). *)
let standard =
  line ~tx:dq ~rx:dq ~bit_order:Lsb_first
    (Timing.pulses ~zero:[ (low, us 60); (released, us 10) ] ~one:[ (low, us 6); (released, us 64) ] ~read:(ns 14_900) ())

let overdrive =
  line ~tx:dq ~rx:dq ~bit_order:Lsb_first
    (Timing.pulses ~zero:[ (low, ns 7_500); (released, ns 2_500) ] ~one:[ (low, ns 1_000); (released, ns 7_500) ] ~read:(ns 1_950) ())

(* Devices are in overdrive: after 3C or 69, until a standard-speed reset. *)
let%var fast = bits 1

let on_bus frame = branch fast [ send overdrive frame ] ~else_:[ send standard frame ]

(* AN126 "Reset": wait G, low for H, release, read after I (devices pull
   the bus low: presence), wait J. A bus that is low before the reset or
   after the presence pulse is shorted. *)
let%var present = bits 1

let reset_and_presence h i j =
  seq [ drive dq low; hold h; drive dq released; hold i; present := is dq low; hold j ]

let reset_pulse =
  seq
    [ branch (is dq low) [ fail Bus_short ];
      branch fast [ hold (ns 2_500); reset_and_presence (us 70) (ns 8_500) (us 40) ]
        ~else_:[ reset_and_presence (us 480) (us 70) (us 410) ];
      branch (is dq low) [ fail Bus_short ];
      branch (~:present) [ fail No_presence ] ]

(* ---------------- A command ---------------- *)

(* Reset, a ROM command, [writes] bytes from tx_bytes, then the strong
   pullup for [pullup] cycles, then [reads] bytes into rx_bytes. *)
let%param rom_command = bits 2 (* 0 Skip ROM, 1 Match ROM, 2 Overdrive Skip, 3 Overdrive Match *)
let%param rom = bits 64 (* for Match: family code in bits 7..0 *)
let%param writes = bits 8 and reads = bits 8
let%param crc_last = bits 1 (* 1: the last byte read is the AN27 CRC-8 of the others (a scratchpad) *)
let%param pullup = bits 26 (* cycles; 0: none. DS18B20 Convert T at 12 bits: 750 ms = 45_000_000 *)
let%from_host tx_bytes = bits 8 ~depth:256
let%to_host rx_bytes = bits 8 ~depth:32
let%result crc_ok = bits 1 (* with crc_last: the CRC byte matched (it is not pushed) *)

let rom_byte = mux rom_command [ of_int ~width:8 0xCC; of_int ~width:8 0x55; of_int ~width:8 0x3C; of_int ~width:8 0x69 ]

(* AN27: CRC-8, x^8 + x^5 + x^4 + 1, bits in wire order. *)
let read_block =
  by_receiver
    [ branch crc_last [ crc ~width:8 ~poly:0x31 ~ok:crc_ok [ stream rx_bytes ~words:(reads -:. 1) ] ]
        ~else_:[ stream rx_bytes ~words:reads ] ]

let%transaction command =
  [ reset_pulse;
    on_bus [ field rom_byte ];
    (* DS2431 "Overdrive Skip ROM", "Overdrive Match ROM": the command goes
       at standard speed, the ROM id of 69 and all that follows at overdrive *)
    branch (msb rom_command) [ fast := vdd ];
    branch (lsb rom_command) [ on_bus [ field rom ] ];
    branch (writes <>:. 0) [ on_bus [ stream tx_bytes ~words:writes ] ];
    (* DS18B20 "Powering the DS18B20": the strong pullup goes on within 10 us
       of the end of Convert T (44) or Copy Scratchpad (48), once the last
       slot lets the bus go. *)
    branch (pullup <>:. 0) [ wait (is dq high); drive spu high; hold (cycles_of pullup); drive spu low ];
    branch (reads <>:. 0) [ on_bus [ read_block ] ] ]

(* ---------------- ROM search ---------------- *)

(* AN187 "Search algorithm": each pass finds one ROM id. Per id bit: read
   the bit and its complement from every device still taking part, pick a
   direction, write it (devices with the other value drop out). Both 0 is
   a discrepancy: below the last one, follow the previous id; at it, take
   1; above it, take 0 and remember where. Both 1: nobody is left.

   The previous id stays in rom_no between passes; it rotates by one bit
   per id bit, so id bit idx of the previous pass is always its bit 0. *)
let%param alarm = bits 1 (* 1: Alarm Search (EC), only devices with an alarm set *)
let%result found = bits 64 and last = bits 1 (* last: no more ids; start again with search_first *)
let%var rom_no = bits 64 and last_discrepancy = bits 7 and last_zero = bits 7 and last_device = bits 1
let%var id_bit = bits 1 and cmp_bit = bits 1 and dir = bits 1 and idx = bits 7 and crc8 = bits 8

(* GAP: the CRC unit runs only on frame items, and each id bit is its own
   transfer, so the ROM id's CRC-8 (AN27) is worked out bit by bit here. *)
let crc_bit b = crc8 := mux2 (b ^: lsb crc8) (srl crc8 1 ^: of_int ~width:8 0x8C) (srl crc8 1)

type search_state = Bit

(* AN187: after a failed pass the search starts again from the top. *)
let restart = seq [ last_discrepancy := zero 7; last_device := gnd ]

let search =
  seq
    [ branch last_device [ fail Search_done ];
      reset_pulse;
      on_bus [ field (mux2 alarm (of_int ~width:8 0xEC) (of_int ~width:8 0xF0)) ];
      idx := of_int ~width:7 1;
      last_zero := zero 7;
      crc8 := zero 8;
      machine Bit (function
        | Bit ->
            [ on_bus [ by_receiver [ field id_bit; field cmp_bit ] ];
              branch (id_bit &: cmp_bit) [ restart; fail No_devices ];
              branch (id_bit ^: cmp_bit) [ dir := id_bit ]
                ~else_:
                  [ branch (idx <: last_discrepancy) [ dir := lsb rom_no ] ~else_:[ dir := idx ==: last_discrepancy ];
                    branch (~:dir) [ last_zero := idx ] ];
              on_bus [ field dir ];
              crc_bit dir;
              rom_no := dir @: rom_no.:[63, 1];
              idx := idx +:. 1;
              branch (idx <>:. 65) [ goto Bit ] ]);
      (* AN187: a bad CRC, or family code 0 (a bus held low), fails the pass *)
      branch ((crc8 <>:. 0) |: (rom_no.:[7, 0] ==:. 0)) [ restart; fail Rom_crc ];
      last_discrepancy := last_zero;
      last_device := last_zero ==:. 0;
      found := rom_no;
      last := last_device ]

let%transaction search_first = [ restart; search ]
let%transaction search_next = [ search ]

(* ---------------- Resets ---------------- *)

(* At the current speed: an overdrive reset keeps devices in overdrive. *)
let%transaction reset = [ reset_pulse ]

(* AN126: a reset at standard speed brings every device back to it. *)
let%transaction standard_speed = [ fast := gnd; reset_pulse ]

let%process onewire_master = [ reset; standard_speed; command; search_first; search_next ]
let%program onewire_board = chip [ place onewire_master [ dq => uio 0; spu => uo 0 ] ]
