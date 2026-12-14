(* I2C, Fast-mode 400 kHz (NXP UM10204). One process, two transactions:
   the host either reads a register of another device as the controller,
   or serves as a target at [my_addr] (register writes and reads).

     controller:  S  dev+W A  reg A  Sr  dev+R A  value NACK  P
     target:      S  addr+RW A  ( reg A  data A ... | value A/N )  P      *)
open Protodsl.Proto

type error = Bus_busy | Nack | Arbitration_lost | Stretch_timeout

let t_low = ns 1300 (* UM10204 Table 10 minimums *)
let t_hd_sta = ns 600
let t_su_sta = ns 600
let t_su_sto = ns 600
let t_buf = ns 1300
let t_rise = ns 300

let%pin sda = open_drain and scl = open_drain

(* We drive SCL (controller). *)
let i2c =
  Line.create ~tx:sda ~rx:sda ~start:Immediately
    (Timing.clocked scl ~period:(ns 2500) ~low:t_low ~high:(ns 600) ~setup:(ns 100) ~hold:(ns 0)
       ~stretch:(ms 25, [ fail Stretch_timeout ]))

(* Someone else drives SCL (target). *)
let i2c_target = Line.create ~tx:sda ~rx:sda ~start:Immediately ~sample:Clock_rise (Timing.clocked_by scl)

(* 8 bits, then the ACK bit from whoever receives the byte. *)
let byte items ~ack = [ monitored ~on_loss:Listen ~else_:[ fail Arbitration_lost ] items; by_receiver ack ]
let ack = field gnd ~else_:[ fail Nack ]
let release_scl = seq [ drive scl released; wait (is scl high) ~timeout:(ms 25) ~else_:[ fail Stretch_timeout ] ]
let start_condition = seq [ drive sda low; hold t_hd_sta; drive scl low ]

let repeated_start =
  seq [ drive sda released; hold t_low; release_scl; hold t_su_sta;
        check (is sda high) ~else_:[ fail Arbitration_lost ]; start_condition ]

let stop =
  seq [ drive sda low; hold t_low; release_scl; hold t_su_sto; drive sda released;
        wait (is sda high) ~timeout:t_rise ~else_:[ fail Arbitration_lost ] ]

(* ---------------- Controller ---------------- *)

let%param device = bits 7 and register = bits 8
let%result value = bits 8

let%transaction read_register =
  [ check (stable (is scl high &: is sda high) ~for_:t_buf) ~else_:[ fail Bus_busy ];
    start_condition;
    catch
      [ send i2c (byte [ field device; field gnd (* W *) ] ~ack);
        send i2c (byte [ field register ] ~ack);
        repeated_start;
        send i2c (byte [ field device; field vdd (* R *) ] ~ack);
        receive i2c (byte [ field value ] ~ack:(field vdd (* NACK: last byte *)));
        stop ]
      ~on_error:(function
        | Nack -> [ stop; fail Nack ]
        | e -> [ fail e ]) ]

(* ---------------- Target ---------------- *)

let%param my_addr = bits 7
let%var addr = bits 7 and rw = bits 1 and reg = bits 8 and data = bits 8 and more = bits 1
let%from_host read_data = bits 8
let%to_host writes = bits 16 (* register, data *)

let started = falls sda &: is scl high
let stopped = rises sda &: is scl high
let ack_if c = by_receiver (branch c [ field gnd ] ~else_:[ field vdd ])

let%transaction target =
  [ forever
      [ wait started;
        receive i2c_target [ field addr; field rw; ack_if (addr ==: my_addr) ];
        branch (addr ==: my_addr)
          [ branch rw
              [ (* read: send bytes until the controller NACKs *)
                more := vdd;
                while_ more
                  [ pop read_data ~into:data;
                    send i2c_target [ field data; by_receiver (field more) ];
                    more := ~:more (* ACK (0) = more *) ] ]
              ~else_:
                [ receive i2c_target (byte [ field reg ] ~ack:(field gnd));
                  receive i2c_target (byte [ field data ] ~ack:(field gnd));
                  push writes (reg @: data) ] ];
        wait stopped ] ]

let%process i2c_node = [ read_register; target ]
