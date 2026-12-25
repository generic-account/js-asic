(* I2C, Fast-mode 400 kHz (NXP UM10204). One process, two transactions:
   the host either reads a register of another device as the controller,
   or serves as a target at [my_addr] (register writes and reads).

     controller:  S  dev+W A  reg A  Sr  dev+R A  value NACK  P
     target:      S  addr+W A  reg A  data A ...  P
                  S  addr+R A  data A  data A ... data NACK  P

   A controller that loses arbitration in an address byte becomes a target
   at once, as the winner may be addressing it (UM10204 3.1.8); after the
   winner's STOP it reports Arbitration_lost. One that loses in the
   register byte (both address the same device) releases SDA at that bit,
   releases SCL after the byte and reports Arbitration_lost. *)
open Protodsl.Proto

type error = Bus_busy | Nack | Arbitration_lost | Stretch_timeout

let t_low = ns 1300 (* UM10204 Table 10; t_low + t_high = 2.5 us *)
let t_hd_dat = ns 300 (* covers SCL's fall time *)
let t_hd_sta = ns 600
let t_su_sta = ns 600
let t_su_sto = ns 600
let t_buf = ns 1300
let t_rise = ns 300

let%pin sda = open_drain and scl = open_drain

(* We drive SCL (controller); a target may stretch it. Between transfers
   SCL stays low; at rest (reset, a transaction's end) it is released. *)
let i2c = line ~tx:sda ~rx:sda (Timing.clocked ~sample:Rise scl ~t_low ~t_high:(ns 1200) ~t_hold:t_hd_dat)

(* Someone else drives SCL (target); 2.5 us is Fast-mode's shortest period. *)
let i2c_target = line ~tx:sda ~rx:sda (Timing.clocked_by ~sample:Rise ~t_hold:t_hd_dat ~min_period:(ns 2500) scl)

(* ---------------- Target ---------------- *)

let%param my_addr = bits 7
let%var addr = bits 7 and rw = bits 1 and reg = bits 8 and data = bits 8 and nack = bits 1
let%from_host read_data = bits 8
let%to_host writes = bits 16 (* register, data *)

let started = falls sda &: is scl high
let stopped = rises sda &: is scl high

type state = Idle | Address | Address_ack | Reading | Writing_reg | Writing_data | Lost

let serve = function
  | Idle -> [ wait started; goto Address ]
  | Address -> [ receive i2c_target [ field addr; field rw ]; goto Address_ack ]
  | Address_ack ->
      [ receive i2c_target [ by_receiver [ branch (addr ==: my_addr) [ reserved gnd ] ~else_:[ reserved vdd ] ] ];
        branch (addr <>: my_addr) [ goto Idle ];
        branch rw [ goto Reading ] ~else_:[ goto Writing_reg ] ]
  | Reading ->
      [ send i2c_target [ stream read_data; by_receiver [ field nack ] ];
        branch nack [ goto Idle ] ~else_:[ goto Reading ] ]
  | Writing_reg -> [ receive i2c_target [ field reg; by_receiver [ reserved gnd ] ]; goto Writing_data ]
  | Writing_data ->
      [ receive i2c_target [ field data; by_receiver [ reserved gnd ] ];
        push writes (reg @: data);
        reg := reg +:. 1;
        goto Writing_data ]
  | Lost -> [] (* the winner's STOP: the machine ends *)

let%transaction target = [ machine Idle ~on:[ (stopped, Idle); (started, Address) ] serve ]

(* ---------------- Controller ---------------- *)

let%param device = bits 7 and register = bits 8
let%result value = bits 8
let%var won = bits 1

let release_scl = seq [ drive scl released; wait (is scl high) ~timeout:(ms 25) ~else_:[ fail Stretch_timeout ] ]
let start_condition = seq [ drive sda low; hold t_hd_sta; drive scl low ]

(* SDA falls t_hd_dat after SCL's fall (the release that ends the last
   bit), as a data change does: never with SCL high. *)
let stop =
  seq
    [ hold t_hd_dat;
      drive sda low;
      hold t_low;
      release_scl;
      hold t_su_sto;
      drive sda released;
      wait (is sda high) ~timeout:t_rise ~else_:[ fail Arbitration_lost ] ]

let repeated_start =
  seq
    [ hold t_low;
      release_scl;
      hold t_su_sta;
      branch (is sda low) [ fail Arbitration_lost ];
      start_condition ]

let ack = by_receiver [ expect gnd ~else_:[ stop; fail Nack ] ]

(* An address byte; a controller pulling SDA low where we send 1 wins, and
   we read the rest of its address and serve it as a target. *)
let address_byte r =
  seq
    [ addr := device;
      rw := r;
      send i2c [ arbitration ~won [ field addr; field rw ] ];
      branch (~:won)
        [ drive scl released;
          machine Address_ack ~on:[ (stopped, Lost); (started, Address) ] serve;
          fail Arbitration_lost ];
      send i2c [ ack ] ]

let%transaction read_register =
  [ wait (stable (is scl high &: is sda high) ~for_:t_buf) ~timeout:(ms 1) ~else_:[ fail Bus_busy ];
    start_condition;
    address_byte gnd (* W *);
    (* another controller writing a lower register of the same device wins
       here: we switch our output off at the bit we lose (UM10204 3.1.8),
       clock out the rest of the byte as a reader (into reg, the target
       side's var: free here), and give the bus up *)
    reg := register;
    send i2c [ arbitration ~won [ field reg ] ];
    branch (~:won) [ drive scl released; fail Arbitration_lost ];
    send i2c [ ack ];
    repeated_start;
    address_byte vdd (* R *);
    receive i2c [ field value; by_receiver [ reserved vdd (* NACK: the last byte *) ] ];
    stop ]

let%process i2c_node = [ read_register; target ]
