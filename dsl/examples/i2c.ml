(* I2C, Fast-mode 400 kHz (NXP UM10204). One process, two transactions:
   the host either reads a register of another device as the controller,
   or serves as a target at [my_addr] (register writes and reads).

     controller:  S  dev+W A  reg A  Sr  dev+R A  value NACK  P
     target:      S  addr+W A  reg A  data A ...  P
                  S  addr+R A  data A  data A ... data NACK  P

   A controller that loses arbitration reports Arbitration_lost; it does
   not switch to target mode within the same transfer (UM10204 3.1.8), so
   the winner must not address it. *)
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

(* We drive SCL (controller); a target may stretch it. *)
let i2c = line ~tx:sda ~rx:sda (Timing.clocked scl ~t_low ~t_high:(ns 1200) ~t_hold:t_hd_dat)

(* Someone else drives SCL (target). *)
let i2c_target = line ~tx:sda ~rx:sda (Timing.clocked_by ~sample:Rise ~t_hold:t_hd_dat scl)

(* ---------------- Controller ---------------- *)

let%param device = bits 7 and register = bits 8
let%result value = bits 8

let release_scl = seq [ drive scl released; wait (is scl high) ~timeout:(ms 25) ~else_:[ fail Stretch_timeout ] ]
let start_condition = seq [ drive sda low; hold t_hd_sta; drive scl low ]

let stop =
  seq
    [ drive sda low;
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

(* 8 bits we send (another controller pulling SDA low wins), then the
   target's ACK. *)
let byte_out items =
  [ monitored ~else_:[ fail Arbitration_lost ] items; by_receiver [ expect gnd ~else_:[ stop; fail Nack ] ] ]

let%transaction read_register =
  [ wait (stable (is scl high &: is sda high) ~for_:t_buf) ~timeout:(ms 1) ~else_:[ fail Bus_busy ];
    start_condition;
    send i2c (byte_out [ field device; reserved gnd (* W *) ]);
    send i2c (byte_out [ field register ]);
    repeated_start;
    send i2c (byte_out [ field device; reserved vdd (* R *) ]);
    receive i2c [ field value; by_receiver [ reserved vdd (* NACK: the last byte *) ] ];
    stop ]

(* ---------------- Target ---------------- *)

let%param my_addr = bits 7
let%var addr = bits 7 and rw = bits 1 and reg = bits 8 and data = bits 8 and nack = bits 1
let%from_host read_data = bits 8
let%to_host writes = bits 16 (* register, data *)

let started = falls sda &: is scl high
let stopped = rises sda &: is scl high

type state = Idle | Address | Reading | Writing_reg | Writing_data

let%transaction target =
  [ machine Idle ~on:[ (stopped, Idle); (started, Address) ] (function
      | Idle -> [ wait started; goto Address ]
      | Address ->
          [ receive i2c_target
              [ field addr;
                field rw;
                by_receiver [ branch (addr ==: my_addr) [ reserved gnd ] ~else_:[ reserved vdd ] ] ];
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
            goto Writing_data ]) ]

let%process i2c_node = [ read_register; target ]
