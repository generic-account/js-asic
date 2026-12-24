(* SMBus 3.x controller (System Management Bus Specification 3.1/3.2,
   100 kHz class), with PEC and the clock-low timeout.

     Quick        S addr+rw A P
     Send Byte    S addr+W A data A [PEC A] P
     Receive Byte S addr+R A data [A PEC] N P
     Write B/W    S addr+W A cmd A data(1|2, low first) A [PEC A] P
     Read B/W     S addr+W A cmd A Sr addr+R A data(1|2) [A PEC] N P
     Block Write  S addr+W A cmd A count A data x count [PEC A] P
     Block Read   S addr+W A cmd A Sr addr+R A count A data x count [A PEC] N P
   PEC: CRC-8, x^8+x^2+x+1, init 0, MSB first, over every byte of the
   message (address bytes with their R/W bit), across the Sr.
   Timing (100 kHz): t_low >= 4.7 us, 4.0 <= t_high <= 50 us, t_hd:dat
   300 ns, t_su:sta 4.7, t_hd:sta 4.0, t_su:sto 4.0, t_buf 4.7 us; the bus
   is idle once SCL and SDA have been high for t_high,max = 50 us.
   t_timeout 25..35 ms: SCL low that long aborts the message (a target
   resets). t_low:sext 25 ms: a target's cumulative clock stretch over a
   message; t_low:mext 10 ms: the controller's own, per byte.
   ARP (spec 6.6): devices answer at 0x61. Prepare to ARP = command 0x01 +
   PEC (a Send Byte of 0x01); Get UDID (general) = Block Read, command
   0x03: count 0x11, 16 UDID bytes (MSB first), the device's address byte,
   PEC; the devices arbitrate over it, the controller just reads.

   One transaction runs any of them: [proto] picks a script of actions
   (one nibble each, first in the low bits). WORKAROUND (size): written
   as 7 transactions with the PEC update after every byte, the process is
   943 program words (std holds 256) and 7.6k on the barrel (SRAM 1024):
   steps have no subroutines, so each byte site repeats the 9-step PEC
   update. Here each primitive (address, put, get, PEC) exists once and
   a script sequences them.
   GAP (PEC): a [crc] covers the bits of the items inside it, so it would
   also take the ACK slots (by_receiver) and cannot span the Sr of a read;
   PEC is worked out a byte at a time in software (9 steps a byte, while
   SCL is held low between bytes: our clock pauses).
   GAP (t_low:sext / mext): no condition accumulates time across a
   message; bounded only by t_timeout (a [stable] of 25 ms per SCL low). *)
open Protodsl.Proto

type error = Bus_busy | Arbitration_lost | Nack | Clock_timeout | Pec_error | Bad_count

let%pin sda = open_drain and scl = open_drain

let t_hd_dat = ns 300
let bus = line ~tx:sda ~rx:sda (Timing.clocked ~sample:Rise scl ~t_low:(ns 4700) ~t_high:(ns 4000) ~t_hold:t_hd_dat)

(* proto: 0 Quick, 1 Send Byte, 2 Receive Byte, 3 Write Byte/Word, 4 Read
   Byte/Word, 5 Block Write, 6 Block Read *)
let%param proto = bits 3 and addr = bits 7 and rw = bits 1 and cmd = bits 8 and data = bits 16 and wide = bits 1
let%param use_pec = bits 1 and count = bits 8
let%result rdata = bits 16
let%from_host tx_block = bits 8 ~depth:255
let%to_host rx_block = bits 8 ~depth:255
let%var a = bits 8 and b = bits 8 and pec = bits 8 and won = bits 1 and n = bits 8 and k = bits 4 and nack = bits 1
let%var script = bits 32 and act = bits 4 and lo = bits 8 and blk = bits 1

(* actions *)
let a_stop = 0 and a_start = 1 and a_addr_w = 2 and a_addr_r = 3 and a_sr = 4 and a_cmd = 5 and a_lo = 6 and a_hi = 7
let a_count = 8 and a_put_block = 9 and a_get_data = 10 and a_get_block = 11 and a_put_pec = 12 and a_addr_rw = 13

let script_of l = of_int ~width:32 (List.fold_left (fun (v, s) x -> (v lor (x lsl s), s + 4)) (0, 0) l |> fst)

let scripts =
  [ script_of [ a_start; a_addr_rw; a_stop ];
    script_of [ a_start; a_addr_w; a_lo; a_put_pec; a_stop ];
    script_of [ a_start; a_addr_r; a_get_data; a_stop ];
    script_of [ a_start; a_addr_w; a_cmd; a_lo; a_hi; a_put_pec; a_stop ];
    script_of [ a_start; a_addr_w; a_cmd; a_sr; a_addr_r; a_get_data; a_stop ];
    script_of [ a_start; a_addr_w; a_cmd; a_count; a_put_block; a_put_pec; a_stop ];
    script_of [ a_start; a_addr_w; a_cmd; a_sr; a_addr_r; a_get_block; a_stop ];
    script_of [ a_stop ] ]

let idle_bus = stable (is scl high &: is sda high) ~for_:(us 50)
let scl_stuck = stable (is scl low) ~for_:(ms 25)
let release_scl = seq [ drive scl released; wait (is scl high) ]
type st =
  | Next | Start | Addr | Sr | Put | Put_block | Get | Got | Get_data | Get_block | Block_more | Pec | Check | Stop | Nacked | Crc
  | Timeout | Lost

let ack = by_receiver [ expect gnd ~else_:[ goto Nacked ] ]

(* after a byte is read or sent, b goes into the PEC; then on *)
let pec_byte = (pec := pec ^: b) :: List.init 8 (fun _ -> pec := mux2 (msb pec) (sll pec 1 ^: of_int ~width:8 0x07) (sll pec 1))

(* [ret] says where a Get returns: 0 Next, 1 Get_data, 2 Block_more *)
let%var ret = bits 2 and cret = bits 2

let smbus = function
  | Next ->
      [ act := script.:[3, 0];
        script := srl script 4;
        branch (act ==:. a_start) [ goto Start ];
        branch ((act ==:. a_addr_w) |: (act ==:. a_addr_r) |: (act ==:. a_addr_rw)) [ goto Addr ];
        branch (act ==:. a_sr) [ goto Sr ];
        branch (act ==:. a_cmd) [ b := cmd; goto Put ];
        branch (act ==:. a_lo) [ b := data.:[7, 0]; goto Put ];
        branch (act ==:. a_hi) [ branch wide [ b := data.:[15, 8]; goto Put ]; hold (cycles 1); goto Next ];
        branch (act ==:. a_count) [ b := count; n := count; goto Put ];
        branch (act ==:. a_put_block) [ goto Put_block ];
        branch (act ==:. a_get_data) [ ret := of_int ~width:2 1; k := mux2 wide (of_int ~width:4 2) (of_int ~width:4 1); goto Get_data ];
        branch (act ==:. a_get_block) [ ret := of_int ~width:2 2; k := zero 4; goto Get_block ];
        branch (act ==:. a_put_pec) [ branch use_pec [ b := pec; send bus [ field b; ack ] ] ~else_:[ hold (cycles 1) ]; goto Next ];
        goto Stop ]
  | Start ->
      [ wait idle_bus ~timeout:(ms 1) ~else_:[ fail Bus_busy ];
        drive sda low;
        hold (us 4) (* t_hd:sta *);
        drive scl low;
        pec := zero 8;
        goto Next ]
  | Sr -> [ hold (ns 4700); release_scl; hold (ns 4700); drive sda low; hold (us 4); drive scl low; goto Next ]
  | Addr ->
      [ a := addr @: mux2 (act ==:. a_addr_w) gnd (mux2 (act ==:. a_addr_r) vdd rw);
        send bus [ arbitration ~won [ field a ] ];
        branch (~:won) [ goto Lost ];
        send bus [ ack ];
        b := a;
        cret := zero 2;
        goto Crc ]
  | Put -> [ send bus [ field b; ack ]; cret := zero 2; goto Crc ]
  | Put_block ->
      [ branch (n ==:. 0) [ hold (cycles 1); goto Next ];
        pop tx_block ~into:b;
        send bus [ field b; ack ];
        n := n -:. 1;
        cret := of_int ~width:2 2;
        goto Crc ]
  (* one byte read; ACK unless [nack] *)
  | Get ->
      [ receive bus [ field b; by_receiver [ branch nack [ reserved vdd ] ~else_:[ reserved gnd ] ] ];
        cret := of_int ~width:2 1;
        goto Crc ]
  (* k data bytes, low first, then the PEC (if on) *)
  | Get_data -> [ k := k -:. 1; nack := (k ==:. 0) &: ~:use_pec; goto Get ]
  | Got ->
      [ branch (k <>:. 0) [ lo := b; goto Get_data ];
        rdata := mux2 wide (b @: lo) (zero 8 @: b);
        goto Pec ]
  | Get_block -> [ nack := gnd; blk := gnd; goto Get ]
  | Block_more ->
      [ branch (~:blk) [ blk := vdd; n := b; branch ((b ==:. 0) |: (b >:. 32)) [ fail Bad_count ]; rdata := zero 8 @: b ]
          ~else_:[ push rx_block b; n := n -:. 1 ];
        branch (n ==:. 0) [ goto Pec ];
        nack := (n ==:. 1) &: ~:use_pec;
        goto Get ]
  | Pec ->
      [ branch use_pec [ nack := vdd; ret := zero 2; receive bus [ field b; by_receiver [ reserved vdd ] ]; cret := of_int ~width:2 3; goto Crc ];
        hold (cycles 1);
        goto Next ]
  (* the PEC update, once in the program; [cret] says where to go on *)
  | Crc ->
      pec_byte
      @ [ branch (cret ==:. 2) [ goto Put_block ];
          branch (cret ==:. 3) [ goto Check ];
          branch (cret ==:. 1) [ branch (ret ==:. 2) [ goto Block_more ]; branch (ret ==:. 1) [ goto Got ] ];
          goto Next ]
  | Check -> [ branch (pec <>:. 0) [ script := zero 32; act := of_int ~width:4 15; goto Stop ]; goto Next ]
  | Stop ->
      [ hold t_hd_dat;
        drive sda low;
        hold (ns 4700);
        release_scl;
        hold (us 4);
        drive sda released;
        hold (ns 4700) (* t_buf *);
        branch (act ==:. 15) [ fail Pec_error ];
        branch (act ==:. 14) [ fail Nack ] ]
  | Nacked -> [ act := of_int ~width:4 14; goto Stop ]
  | Lost -> [ drive sda released; drive scl released; fail Arbitration_lost ]
  | Timeout -> [ drive scl released; drive sda released; fail Clock_timeout ]

let%transaction message =
  [ branch ((proto ==:. 5) &: ((count ==:. 0) |: (count >:. 32))) [ fail Bad_count ];
    branch (proto ==:. 5) [ wait (has_data tx_block ~words:count) ];
    script := mux proto scripts;
    machine Next ~on:[ (scl_stuck, Timeout) ] smbus ]

let%process smbus_controller = [ message ]
let%program smbus_ctl_board = chip [ place smbus_controller [ sda => uio 0; scl => uio 1 ] ]
let programs = [ ("smbus_ctl", smbus_ctl_board) ]
