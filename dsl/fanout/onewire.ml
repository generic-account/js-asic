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
   conversion or an EEPROM copy.

   The bits are steps, not frames: no line coding sends a bit as the
   length of a low pulse. *)
open Protodsl.Proto

type error = Bus_short | No_presence | No_devices | Rom_crc | Search_done

let%pin dq = open_drain
let%pin spu = output

(* Devices are in overdrive: after 3C or 69, until a standard-speed reset. *)
let%var fast = bits 1

(* AN126 Table 1, recommended times in ns: standard speed, overdrive. *)
(* GAP: a time cannot be picked at run time except through [cycles_of] an
   expression, so the ns -> cycles rounding of [ns] is repeated here by
   hand (and what the mux in a [hold] costs is not stated). *)
let cyc t = of_int ~width:15 ((t * 60 + 999) / 1000)
let slot standard overdrive = cycles_of (mux2 fast (cyc overdrive) (cyc standard))
let t_a = slot 6000 1000
let t_b = slot 64000 7500
let t_c = slot 60000 7500
let t_d = slot 10000 2500

(* AN126: E = 9 and 1. A little less here: the read must land before the
   device's data stops being valid, 15 us (2 us) after the slot starts,
   and the drives, the step that reads and the synchroniser add cycles. *)
let t_e = slot 8900 950
let t_f = slot 55000 7000
let t_g = slot 0 2500 (* 0 at standard speed: a hold of 1 cycle *)
let t_h = slot 480000 70000
let t_i = slot 70000 8500
let t_j = slot 410000 40000

(* ---------------- Slots ---------------- *)

let%var tx_bit = bits 1 and rx_bit = bits 1 and n = bits 7 and pullup = bits 1

(* DS18B20 "Powering the DS18B20": the strong pullup must be on within
   10 us of the end of Convert T (44) or Copy Scratchpad (48), so it goes
   on as the last bit's slot releases the bus. n counts the bits left in
   [write_bits]. *)
let release = seq [ drive dq released; branch (pullup &: (n ==:. 1)) [ drive spu high ] ]

(* AN126 "Write 1 bit" (low for A, release, wait B) and "Write 0 bit"
   (low for C, release, wait D). *)
let write_bit b =
  seq [ drive dq low; branch b [ hold t_a; release; hold t_b ] ~else_:[ hold t_c; release; hold t_d ] ]

(* AN126 "Read bit": low for A, release, read after E, wait F. *)
let read_bit = seq [ drive dq low; hold t_a; drive dq released; hold t_e; rx_bit := is dq high; hold t_f ]

(* AN126 "Reset": wait G, low for H, release, read after I (devices pull
   the bus low: presence), wait J. A bus that is low before the reset or
   after the presence pulse is shorted. *)
let%var present = bits 1

let reset_pulse =
  seq
    [ branch (is dq low) [ fail Bus_short ];
      hold t_g;
      drive dq low;
      hold t_h;
      drive dq released;
      hold t_i;
      present := is dq low;
      hold t_j;
      branch (is dq low) [ fail Bus_short ];
      branch (~:present) [ fail No_presence ] ]

(* AN27: CRC-8, x^8 + x^5 + x^4 + 1, bit by bit in wire order. Over a ROM
   id, or over a block that ends in its CRC byte, it leaves 0. *)
(* GAP: the CRC unit runs only on frame items ([crc]); bits sent by steps
   go through the ALU. *)
let%var crc8 = bits 8

let crc_bit b = crc8 := mux2 (b ^: lsb crc8) (srl crc8 1 ^: of_int ~width:8 0x8C) (srl crc8 1)

(* ---------------- Bytes ---------------- *)

let%var sr = bits 64 and byte = bits 8

type bit_state = Next

(* [count] bits of sr, bit 0 first. *)
let write_bits count =
  seq
    [ n := of_int ~width:7 count;
      machine Next (function
        | Next ->
            [ tx_bit := lsb sr;
              write_bit tx_bit;
              sr := srl sr 1;
              n := n -:. 1;
              branch (n <>:. 0) [ goto Next ] ]) ]

let write_byte b = seq [ sr := zero 56 @: b; write_bits 8 ]

let read_byte =
  seq
    [ n := of_int ~width:7 8;
      machine Next (function
        | Next ->
            [ read_bit;
              crc_bit rx_bit;
              byte := rx_bit @: byte.:[7, 1];
              n := n -:. 1;
              branch (n <>:. 0) [ goto Next ] ]) ]

let command_byte b = of_int ~width:8 b

(* ---------------- A command ---------------- *)

(* Reset, a ROM command, [writes] bytes from tx_bytes, then the strong
   pullup for [pullup_ms], then [reads] bytes into rx_bytes. *)
let%param rom_command = bits 2 (* 0 Skip ROM, 1 Match ROM, 2 Overdrive Skip, 3 Overdrive Match *)
let%param rom = bits 64 (* for Match: family code in bits 7..0 *)
let%param writes = bits 8 and reads = bits 8
let%param pullup_ms = bits 10 (* 0: none *)
let%from_host tx_bytes = bits 8 ~depth:32
let%to_host rx_bytes = bits 8 ~depth:32
let%result rx_crc = bits 8 (* CRC-8 of the bytes read: 0 when they end in their CRC, as a scratchpad does *)
let%var k = bits 10

type command_state = Writing | Powering | Reading

let%transaction command =
  [ pullup := gnd;
    reset_pulse;
    write_byte (mux rom_command [ command_byte 0xCC; command_byte 0x55; command_byte 0x3C; command_byte 0x69 ]);
    (* DS2431 "Overdrive Skip ROM", "Overdrive Match ROM": the command goes
       at standard speed, the ROM id of 69 and all that follows at overdrive *)
    branch (msb rom_command) [ fast := vdd ];
    branch (lsb rom_command) [ sr := rom; write_bits 64 ];
    k := zero 10;
    machine Writing (function
      | Writing ->
          [ branch (k ==: uresize writes 10) [ k := zero 10; goto Powering ];
            pop tx_bytes ~into:byte;
            k := k +:. 1;
            pullup := (k ==: uresize writes 10) &: (pullup_ms <>:. 0);
            write_byte byte;
            goto Writing ]
      | Powering ->
          [ pullup := gnd;
            branch (k ==: pullup_ms) [ drive spu low; k := zero 10; crc8 := zero 8; goto Reading ];
            drive spu high (* already on, unless nothing was written *);
            hold (ms 1);
            k := k +:. 1;
            goto Powering ]
      | Reading ->
          [ branch (k ==: uresize reads 10) [ rx_crc := crc8 ]
              ~else_:[ read_byte; push rx_bytes byte; k := k +:. 1; goto Reading ] ]) ]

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
let%var id_bit = bits 1 and cmp_bit = bits 1 and dir = bits 1 and idx = bits 7

type search_state = Bit

(* AN187: after a failed pass the search starts again from the top. *)
let restart = seq [ last_discrepancy := zero 7; last_device := gnd ]

let search =
  seq
    [ branch last_device [ fail Search_done ];
      pullup := gnd;
      reset_pulse;
      write_byte (mux2 alarm (command_byte 0xEC) (command_byte 0xF0));
      idx := of_int ~width:7 1;
      last_zero := zero 7;
      crc8 := zero 8;
      machine Bit (function
        | Bit ->
            [ read_bit;
              id_bit := rx_bit;
              read_bit;
              cmp_bit := rx_bit;
              branch (id_bit &: cmp_bit) [ restart; fail No_devices ];
              branch (id_bit ^: cmp_bit) [ dir := id_bit ]
                ~else_:
                  [ branch (idx <: last_discrepancy) [ dir := lsb rom_no ] ~else_:[ dir := idx ==: last_discrepancy ];
                    branch (~:dir) [ last_zero := idx ] ];
              write_bit dir;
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
let%transaction reset = [ pullup := gnd; reset_pulse ]

(* AN126: a reset at standard speed brings every device back to it. *)
let%transaction standard_speed = [ pullup := gnd; fast := gnd; reset_pulse ]

let%process onewire_master = [ reset; standard_speed; command; search_first; search_next ]
let%program onewire_board = chip [ place onewire_master [ dq => uio 0; spu => uo 0 ] ]
