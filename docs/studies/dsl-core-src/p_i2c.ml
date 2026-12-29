(* dsl/examples/i2c.ml (I2C Fast-mode node: a controller transaction that
   reads a register, with arbitration, and a target transaction) in core +
   library. Times in cycles at 60 MHz (UM10204 Table 10).

   The controller's SDA port drives SCL with its clock out (open drain);
   a target that stretches SCL pauses the clock (the coder's [pause]: a
   coder field, not a keyword). The target's SDA port is clocked by SCL. *)
open Dslcore
open Core
open Lib

let proc = P_uart.proc
let t_low = 78 and t_high = 72 and t_hd_dat = 18 and t_hd_sta = 36 and t_su_sta = 36 and t_su_sto = 36 and t_buf = 78 and t_rise = 18
let bus_busy = 0 and nack_err = 1 and arb_lost = 2 and stretch_timeout = 3

let node () =
  let sda = pin "sda" and scl = pin "scl" in
  proc "i2c_node" [ (sda, `Od, 0); (scl, `Od, 1) ] (fun () ->
      let my_addr = param "my_addr" 7 and device = param "device" 7 and register = param "register" 8 and value = result "value" 8 in
      let addr = var "addr" 7 and rw = var "rw" 1 and reg = var "reg" 8 and data = var "data" 8 and w = var "w" 8 and nack = var "nack" 1 and me = var "me" 7 in
      let read_data = chan ~to_host:false "read_data" and writes = chan ~to_host:true "writes" in
      let started = edge_while sda ~rising:false scl ~level:true and stopped = edge_while sda ~rising:true scl ~level:true in
      let scl_high = is_high scl and sda_high = is_high sda in
      let free = stable_for (levels2 scl sda (fun a b -> a && b)) t_buf in
      let target_c = coder ~od:true ~msb:true (Clock_in { clock = scl; sample = Rise; hold = t_hd_dat; min_period = 150 }) in
      let ctl_c = coder ~od:true ~msb:true (Clock_out { clock = scl; a = t_low; b = t_high; cpol = false; cpha = false; od_clock = true; pause = (if Sys.getenv_opt "EXACT" <> None then None else Some 1_500_000) }) in
      (* ---- target: a machine with ~on (stopped -> Idle, started -> Address) ---- *)
      let serve ~pre ~on_stop =
        let l s = pre ^ s in
        let rearm = [ Abort (`Cond stopped); Abort (`Cond started); On [ (Fired stopped, l "Stop"); (Fired started, l "Start") ] ] in
        let ack = Put (sda, tx_word (K 0) 1, None) in
        [ { name = l "Stop"; body = [ Abort (`Port sda) ] @ rearm @ [ Goto (l on_stop) ] };
          { name = l "Start"; body = [ Abort (`Port sda) ] @ rearm @ [ Goto (l "Address") ] };
          { name = l "Address"; body = [ Put (sda, rx_word 8, None); Get (sda, w, 8); Set (addr, Op (Shr, R w, K 1)) ] };
          (* the ACK is due half a clock after the address's last bit: the test and the ACK first *)
          { name = l "Address_ack"; body = [ If (Op (Ne, R addr, R me), [ Goto (l "Idle") ], []); ack; If (Ext (R w, 0, 1), [ Goto (l "Reading") ], [ Goto (l "Writing_reg") ]) ] };
          { name = l "Reading";
            body = [ Pop (read_data, data); Put (sda, tx_word (R data) 8, None); Put (sda, rx_word 1, None); Get (sda, nack, 1); If (R nack, [ Goto (l "Idle") ], [ Goto (l "Reading") ]) ] };
          { name = l "Writing_reg"; body = [ Put (sda, rx_word 8, None); ack; Get (sda, reg, 8) ] };
          { name = l "Writing_data";
            body = [ Put (sda, rx_word 8, None); ack; Get (sda, data, 8); Push (writes, Op (Or, Op (Shl, R reg, K 8), R data)); Set (reg, Op (Add, R reg, K 1)); Goto (l "Writing_data") ] };
          { name = l "Idle"; body = [ Abort (`Port sda); Set (me, R my_addr); Wait ([ (Fired started, Some (l "Start")) ], None) ] } ]
      in
      (* ---- controller ---- *)
      let scl_release = [ Put (sda, Seg { level = Released; len = K 0 }, None); Config (sda, { ctl_c with timing = Rate { a = K 4; b = K 4 } }) ] in
      let release_scl = scl_release @ [ Wait ([ (Level scl_high, None) ], Some (Within 30000, "c:stretch")) ] in
      let start_condition = [ Config (sda, ctl_c); Put (sda, Seg { level = Low; len = K 0 }, None); delay t_hd_sta ] in
      let stop =
        [ delay t_hd_dat; Put (sda, Seg { level = Low; len = K 0 }, None); delay t_low ] @ release_scl
        @ [ delay t_su_sto; Put (sda, Seg { level = Released; len = K 0 }, None); Wait ([ (Level sda_high, None) ], Some (Within t_rise, "c:lost")) ]
      in
      let byte_arb v ~lost =
        [ Put (sda, Word { v; n = K 8; drive = true; read = true; check = `Arb; rep = false; last = false }, None);
          Get (sda, w, 8);
          If (Ev (Flag sda), [ Goto lost ], []);
          Put (sda, rx_word 1, None);
          Get (sda, nack, 1);
          If (R nack, stop @ [ End (Some nack_err) ], []) ]
      in
      let address_byte rwv =
        [ Set (addr, R device); Set (rw, K rwv) ] @ byte_arb (Op (Or, Op (Shl, R addr, K 1), K rwv)) ~lost:(if rwv = 0 then "c:addr_lost" else "c:addr_lost") in
      let read_register =
        [ { name = "c:go";
            body =
              [ Wait ([ (Level free, None) ], Some (Within 30000, "c:busy")) ] @ start_condition @ address_byte 0
              @ [ Set (reg, R register) ] @ byte_arb (R reg) ~lost:"c:reg_lost"
              @ [ delay t_low ] @ release_scl @ [ delay t_su_sta; If (Op (Eq, Pin sda, K 0), [ End (Some arb_lost) ], []) ] @ start_condition @ address_byte 1
              @ [ Put (sda, rx_word 8, None); Put (sda, tx_word ~last:true (K 1) 1, None); Get (sda, value, 8) ]
              @ stop @ [ End None ] };
          { name = "c:busy"; body = [ End (Some bus_busy) ] };
          { name = "c:stretch"; body = [ End (Some stretch_timeout) ] };
          { name = "c:lost"; body = [ End (Some arb_lost) ] };
          { name = "c:reg_lost"; body = [ Abort (`Port sda) ] @ scl_release @ [ End (Some arb_lost) ] };
          (* lost in an address byte: the rest of the winner's address was read into w; serve it as a target *)
          { name = "c:addr_lost";
            body = [ Abort (`Port sda); Config (sda, target_c); Set (addr, Op (Shr, R w, K 1)); Set (me, R my_addr); On [ (Fired stopped, "l:Stop"); (Fired started, "l:Start") ]; Goto "l:Address_ack" ] };
          { name = "l:Lost"; body = [ End (Some arb_lost) ] } ]
        @ serve ~pre:"l:" ~on_stop:"Lost"
      in
      [ { tr_name = "read_register"; blocks = read_register };
        { tr_name = "target"; blocks = { name = "t:init"; body = [ Config (sda, target_c); Goto "t:Stop" ] } :: serve ~pre:"t:" ~on_stop:"Idle" } ])
