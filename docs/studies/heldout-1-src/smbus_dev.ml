(* SMBus 3.x targets (100 kHz class), see smbus_ctl.ml for the formats:
   - [smbus_device]: a target at [my_addr]. Written bytes (command and
     data, and the PEC if on) go to the host, then at STOP a status word
     with "PEC good" (the CRC-8 over the whole message, the PEC byte
     included, is 0). Read bytes come from the host FIFO; with none
     there the device stretches SCL (holds it low) until the host pushes
     one; after the host's bytes, a controller that still ACKs gets the
     PEC (with [pec_en]). SCL low for t_timeout (25 ms) resets it.
   - [arp_agent]: a device's ARP side (spec 6.6) at 0x61: Prepare to ARP
     (0x01) clears "address resolved" (AR); Get UDID (general, 0x03; a
     block read) is answered only while AR is clear: count 0x11, the 16
     UDID bytes MSB first, its address byte (addr << 1 | 1), PEC, every
     byte under [arbitration]: the device with a 1 where another has a 0
     loses and stops at that bit; Assign Address (0x04; a block write of
     count 0x11, UDID, address, PEC) sets the address and AR if the UDID is
     its own and the PEC is good.
   Same GAP (PEC in software) as the controller. *)
open Protodsl.Proto

let t_hd_dat = ns 300

(* SMBus 3 classes: 10 us (100 kHz), 2500 ns (400 kHz), 1000 ns (1 MHz) *)
let period_ns = match Sys.getenv_opt "SMB_PERIOD_NS" with Some s -> int_of_string s | None -> 10_000

(* ---------------- Register device ---------------- *)

let%pin sda = open_drain and scl = open_drain
let%param my_addr = bits 7 and pec_en = bits 1
let%from_host read_data = bits 8 ~depth:32
let%to_host written = bits 9 ~depth:40 (* 0 and a byte; or at STOP 1, 0000000, PEC good *)

let tgt = line ~tx:sda ~rx:sda (Timing.clocked_by ~sample:Rise ~t_hold:t_hd_dat ~min_period:(ns period_ns) scl)

let%var dback = bits 2 and a = bits 7 and rw = bits 1 and b = bits 8 and nack = bits 1 and pec = bits 8 and in_msg = bits 1

let started = falls sda &: is scl high
let stopped = rises sda &: is scl high
(* targets reset at 25..35 ms; 30 lets the controller see its own 25 first *)
let scl_stuck = stable (is scl low) ~for_:(ms 30)

type st = Idle | Address | Crc | Write | Read | Read_next | Stop | Reset

let pec_byte x = seq ((pec := pec ^: x) :: List.init 8 (fun _ -> pec := mux2 (msb pec) (sll pec 1 ^: of_int ~width:8 0x07) (sll pec 1)))

(* SCL held low by us until there is a byte: data set up, then let go *)
let stretch =
  seq
    [ (* HAZARD: our ACK (the receive's last bit) is released as the next
         timed step that does not continue the grid starts: here, with SCL
         still high, which is a STOP. Keep SDA low over the wait (a drive
         landing with a release wins). *)
      drive sda low;
      wait (falls scl);
      drive scl low;
      wait (has_data read_data);
      pop read_data ~into:b;
      branch (msb b) [ drive sda released ] ~else_:[ drive sda low ];
      hold (ns 250) (* t_su:dat *);
      drive scl released ]

let device = function
  | Idle -> [ drive sda released; drive scl released; in_msg := gnd; wait started; goto Address ]
  | Reset -> [ drive sda released; drive scl released; in_msg := gnd; wait (is scl high); goto Idle ]
  | Address ->
      [ branch (~:in_msg) [ pec := zero 8 ];
        in_msg := vdd;
        receive tgt [ field a; field rw ];
        receive tgt [ by_receiver [ branch (a ==: my_addr) [ reserved gnd ] ~else_:[ reserved vdd ] ] ];
        branch (a <>: my_addr) [ goto Idle ];
        b := a @: rw;
        dback := zero 2;
        goto Crc ]
  | Crc ->
      ((pec := pec ^: b) :: List.init 8 (fun _ -> pec := mux2 (msb pec) (sll pec 1 ^: of_int ~width:8 0x07) (sll pec 1)))
      @ [ branch (dback ==:. 1) [ goto Write ];
          branch (dback ==:. 2) [ branch nack [ goto Idle ]; goto Read_next ];
          branch rw [ goto Read ] ~else_:[ goto Write ] ]
  | Write ->
      [ receive tgt [ field b; by_receiver [ reserved gnd ] ];
        push written (gnd @: b);
        dback := of_int ~width:2 1;
        goto Crc ]
  | Read ->
      [ branch (has_data read_data) [ pop read_data ~into:b ] ~else_:[ stretch ];
        send tgt [ field b; by_receiver [ field nack ] ];
        dback := of_int ~width:2 2;
        goto Crc ]
  | Read_next ->
      [ branch (has_data read_data) [ pop read_data ~into:b ] ~else_:[ b := mux2 pec_en pec (of_int ~width:8 0xFF) ];
        send tgt [ field b; by_receiver [ field nack ] ];
        dback := of_int ~width:2 2;
        goto Crc ]
  | Stop ->
      [ branch (in_msg &: ~:rw) [ push written (vdd @: zero 7 @: (pec ==:. 0)) ];
        in_msg := gnd;
        goto Idle ]

let%transaction serve = [ machine Idle ~on:[ (scl_stuck, Reset); (stopped, Stop); (started, Address) ] device ]
let%process smbus_device = [ serve ]

(* ---------------- ARP agent ---------------- *)

let%pin asda = open_drain and ascl = open_drain
let%param udid = bits 128 and default_addr = bits 7
let%result assigned = bits 7 and resolved = bits 1
let%var aa = bits 7 and arw = bits 1 and c = bits 8 and x = bits 8 and an = bits 1 and won = bits 1
let%var apec = bits 8 and amsg = bits 1 and i = bits 5 and match_ = bits 1 and u = bits 128 and back = bits 3

let atgt = line ~tx:asda ~rx:asda (Timing.clocked_by ~sample:Rise ~t_hold:t_hd_dat ~min_period:(ns period_ns) ascl)
let astarted = falls asda &: is ascl high
let astopped = rises asda &: is ascl high
let astuck = stable (is ascl low) ~for_:(ms 30)

type ast =
  | A_idle | A_addr | A_addr2 | A_cmd | A_cmd2 | A_prep | A_prep2 | A_udid | A_udid2 | A_assign | A_assign2 | A_assign_next
  | A_stop | A_reset | A_crc | A_wait

(* WORKAROUND (size): the PEC update once, as a state; [back] says where
   to go on (no subroutines in the language) *)
(* HAZARD (see [stretch]): after our ACK, a step that does not continue the
   grid releases SDA as it starts, with SCL high: a STOP on the wire. Hold
   it to SCL's fall first. *)
let ack_done = seq [ drive asda low; wait (falls ascl) ] (* then a release *)

let crc_then n st = seq [ back := of_int ~width:3 n; goto st ]
(* the next UDID byte to the top; the top byte is in [t] (a 128-bit
   rotate that reads its own top word would need 8 temps) *)
let%var t = bits 8
let rotate = seq [ t := u.:[127, 120]; u := u.:[119, 0] @: t ]

let arp = function
  | A_idle -> [ drive asda released; amsg := gnd; wait astarted; goto A_addr ]
  | A_reset -> [ drive asda released; amsg := gnd; wait (is ascl high); goto A_idle ]
  | A_crc ->
      ((apec := apec ^: x) :: List.init 8 (fun _ -> apec := mux2 (msb apec) (sll apec 1 ^: of_int ~width:8 0x07) (sll apec 1)))
      @ [ branch (back ==:. 0) [ goto A_addr2 ];
          branch (back ==:. 1) [ goto A_cmd2 ];
          branch (back ==:. 2) [ goto A_prep2 ];
          branch (back ==:. 3) [ goto A_udid2 ];
          goto A_assign2 ]
  | A_addr ->
      [ branch (~:amsg) [ apec := zero 8; c := zero 8 ];
        amsg := vdd;
        receive atgt [ field aa; field arw ];
        receive atgt [ by_receiver [ branch (aa ==:. 0x61) [ reserved gnd ] ~else_:[ reserved vdd ] ] ];
        branch (aa <>:. 0x61) [ goto A_idle ];
        x := aa @: arw;
        crc_then 0 A_crc ]
  | A_addr2 ->
      [ branch arw
          [ branch ((c ==:. 0x03) &: ~:resolved) [ i := zero 5; x := of_int ~width:8 0x11; u := udid; goto A_udid ]; goto A_idle ];
        goto A_cmd ]
  | A_cmd -> [ receive atgt [ field c; by_receiver [ reserved gnd ] ]; x := c; crc_then 1 A_crc ]
  | A_cmd2 ->
      [ branch (c ==:. 0x01) [ goto A_prep ];
        branch (c ==:. 0x04) [ i := zero 5; match_ := vdd; u := udid; goto A_assign ];
        (* 0x03: the read follows the Sr (the ~on takes it) *)
        goto A_wait ]
  | A_wait -> [ ack_done; drive asda released; wait astopped; goto A_idle ]
  | A_prep -> [ receive atgt [ field x; by_receiver [ reserved gnd ] ] (* the PEC *); crc_then 2 A_crc ]
  | A_prep2 -> [ branch (apec ==:. 0) [ resolved := gnd ]; ack_done; goto A_idle ]
  | A_udid ->
      [ send atgt [ arbitration ~won [ field x ]; by_receiver [ field an ] ];
        branch (~:won) [ goto A_idle ] (* another device's UDID won: wait for the next START *);
        crc_then 3 A_crc ]
  | A_udid2 ->
      [ branch (an |: (i ==:. 18)) [ goto A_idle ];
        i := i +:. 1;
        branch (i ==:. 18) [ x := apec; goto A_udid ];
        branch (i ==:. 17) [ x := assigned @: vdd; goto A_udid ];
        x := u.:[127, 120];
        rotate;
        goto A_udid ]
  (* count, 16 UDID bytes, the new address, PEC *)
  | A_assign -> [ receive atgt [ field x; by_receiver [ reserved gnd ] ]; crc_then 4 A_crc ]
  | A_assign2 ->
      [ branch ((i >=:. 1) &: (i <=:. 16)) [ branch (x <>: u.:[127, 120]) [ match_ := gnd ]; rotate ];
        branch (i ==:. 17) [ aa := x.:[7, 1] ];
        i := i +:. 1;
        branch (i ==:. 19) [ goto A_assign_next ];
        goto A_assign ]
  | A_assign_next -> [ branch (match_ &: (apec ==:. 0)) [ assigned := aa; resolved := vdd ]; ack_done; goto A_idle ]
  | A_stop -> [ amsg := gnd; goto A_idle ]

let%transaction arp_serve =
  [ assigned := default_addr;
    machine A_idle ~on:[ (astuck, A_reset); (astopped, A_stop); (astarted, A_addr) ] arp ]

let%process arp_agent = [ arp_serve ]

let%program smbus_device_board = chip [ place smbus_device [ sda => uio 0; scl => uio 1 ] ]
let%program arp_agent_board = chip [ place arp_agent [ asda => uio 0; ascl => uio 1 ] ]
let programs = [ ("smbus_device", smbus_device_board); ("arp_agent", arp_agent_board) ]
