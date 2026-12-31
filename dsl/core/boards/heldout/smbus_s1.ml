(* Held-out set 1: SMBus 3.x, 100 kHz class, with PEC, clock stretching,
   the clock-low timeout and ARP (docs/studies/heldout-1-src/smbus_ctl.ml,
   smbus_dev.ml, their notes; smbus_core.ml: each target on its own pins,
   tied on the board: a chip pin has one driver, Core.Wiring) in the
   core. Times in cycles at 60 MHz (t_low 4.7 us, t_high 4.0, t_hd:dat
   0.3, t_hd:sta 4.0, t_su:sta 4.7, t_su:sto 4.0, t_buf 4.7).
   Host names, as the old ones: controller params proto addr rw cmd data
   wide use_pec count, result rdata, FIFOs tx_block rx_block, pins sda
   scl, transaction message, fail codes Bus_busy 0, Arbitration_lost 1,
   Nack 2, Clock_timeout 3, Pec_error 4, Bad_count 5; device params
   my_addr pec_en, FIFOs read_data written (9 bits), pins sda scl,
   transaction serve; ARP agent params udid (128 bits: udid .. udid#7)
   default_addr, results assigned resolved, pins asda ascl, transaction
   arp_serve.

   How the old behaviour maps (no new statement or field):
   - every node: SDA one open-drain port clocked by SCL's net (Clock_in:
     read at the rise, changed t_hd:dat after the fall; i2c.ml's), a byte
     one word MSB first, the ACK slot a 1-bit word queued behind it
     (it starts at the change edge after the byte: the old hazard, a
     release with SCL high, cannot happen); START, Sr and STOP of the
     controller SDA segments with SCL high;
   - the controller drives SCL by segments, in the old's shape: one
     script (proto picks a list of actions: a table, 8 a proto) through
     one copy of each primitive (start, address, put byte, get byte, Sr,
     PEC, stop), the clock one loop block returning by [cret]. Between
     bytes OUR clock is held low (the dispatch runs there, no exact time
     to meet); each cycle: released at least t_low after the fall, read
     high (a stretching target holds it: the t_timeout deadline, 25 ms,
     Clock_timeout), our fall exactly t_high after that read (At). Every
     byte we send is under arbitration (check Arb; the old only the
     address): a loss ends the message (Arbitration_lost);
   - PEC: the barrel's CRC op (Crc, CRC-8 x^8+x^2+x+1, the register
     top-aligned: pec >> 8 is the PEC) once a byte, in all three: the
     old's G-CRC-SCOPE (9 software steps a byte) is gone;
   - START / STOP seen by a target: ONE entry (an SDA edge with SCL high)
     and its On; the handler reads SDA for which (the entry budget: 8, 4
     with a counter or a net; the targets chip has 3 Clock_in nets);
   - the device's stretch (no byte from the host when one is due): SCL
     held low by a segment from the fall after our ACK until the host
     pushes one (its first bit set up, then released);
   - ARP: the UDID in a table of its 8 words (copied from the params at
     each Get UDID / Assign Address), byte i by index; the UDID bytes
     sent under arbitration (a loss: the word goes on as a read, the agent
     is idle to the next START).
   Gaps / differences: the targets' "SCL low 30 ms" reset is only the
   device's own stretch (a deadline on the host's byte), not a watch of
   the line (the agents have none: an On and a counter entry each more
   than the budget); "all count bytes in tx_block" before a block write
   is "pop when needed" (the core has no channel level: our clock waits
   low); no t_low:sext / mext accumulation (as the old); no clock
   synchronisation with another controller pulling SCL early (the old's
   clocked line did not either). A target's Idle does not abort its port
   (an ACK queued runs out by itself; the START / STOP handler aborts).
   Shaped for the schedule check (core_time): the agent's Assign Address
   is three blocks (count; the UDID loop; address and PEC), not one loop
   with a branch per phase (that ran > 15 min, path states doubling per
   If in the loop); the controller's do-nothing actions (hi without wide,
   PEC off, an empty block) delay a cycle, as the old's hold (a script
   pass with no blocking statement: an unbounded loop to the check). *)
open Jscore
open Core
open Lib

let bus_busy = 0 and arb_lost = 1 and nack_e = 2 and clock_timeout = 3 and pec_e = 4 and bad_count = 5
let t_low = 282 and t_high = 240 and t_hd_dat = 18 and t_hd_sta = 240 and t_su_sta = 282 and t_su_sto = 240 and t_buf = 282
let ms n = n * 60_000
let crc8 = { width = 8; poly = 0x07; lsb = false }
let low0 = Seg { level = `Low; len = K 0 } and rel0 = Seg { level = `Released; len = K 0 }
let data_coder scl = Lib_od.od_coder ~msb:true (Clock_in { clock = scl; sample = Rise; hold = t_hd_dat })
let ack0 sda = Put (sda, tx_word ~last:true (K 0) 1, None)
let b name body = { name; body }

(* a sent byte read back under arbitration *)
let arb_word v = Word { v; n = K 8; drive = true; read = true; check = `Arb; rep = false; last = true; raw = false; alt = false }

(* START or STOP seen by a target: an SDA edge with SCL high *)
let start_stop sda scl = entry ~b:(Spin scl) (Spin sda) (fun a a' s _ -> a <> a' && s)

(* actions, the old's *)
let a_stop = 0 and a_start = 1 and a_addr_w = 2 and a_addr_r = 3 and a_sr = 4 and a_cmd = 5 and a_lo = 6 and a_hi = 7
let a_count = 8 and a_put_block = 9 and a_get_data = 10 and a_get_block = 11 and a_put_pec = 12 and a_addr_rw = 13

let scripts =
  [ [ a_start; a_addr_rw; a_stop ];
    [ a_start; a_addr_w; a_lo; a_put_pec; a_stop ];
    [ a_start; a_addr_r; a_get_data; a_stop ];
    [ a_start; a_addr_w; a_cmd; a_lo; a_hi; a_put_pec; a_stop ];
    [ a_start; a_addr_w; a_cmd; a_sr; a_addr_r; a_get_data; a_stop ];
    [ a_start; a_addr_w; a_cmd; a_count; a_put_block; a_put_pec; a_stop ];
    [ a_start; a_addr_w; a_cmd; a_sr; a_addr_r; a_get_block; a_stop ];
    [ a_stop ] ]

let smbus_controller () =
  let sda = pin "sda" and scl = pin "scl" in
  proc "smbus_controller" [ (sda, `Od); (scl, `Od) ] (fun () ->
      let proto = param "proto" 3 and addr = param "addr" 7 and rw = param "rw" 1 and cmd = param "cmd" 8 and data = param "data" 16 and wide = param "wide" 1 in
      let use_pec = param "use_pec" 1 and count = param "count" 8 and rdata = result "rdata" 16 in
      let tx_block = chan ~depth:255 ~to_host:false "tx_block" and rx_block = chan ~depth:255 ~to_host:true "rx_block" in
      let bt = var "b" 8 and w = var "w" 8 and pec = var "pec" 16 and n = var "n" 4 and nn = var "nn" 8 and k = var "k" 2 and nack = var "nack" 1 in
      let pc = var "pc" 3 and act = var "act" 4 and lo = var "lo" 8 and blk = var "blk" 1 and ret = var "ret" 3 and cret = var "cret" 2 and err = var "err" 3 and t = var "t" 16 in
      let script = table "scripts" (Array.init 64 (fun i -> match List.nth_opt (List.nth scripts (i / 8)) (i mod 8) with Some a -> a | None -> a_stop)) in
      let idle_bus = entry ~b:(Spin sda) (Spin scl) ~mode:(Held 2999) (fun c _ d _ -> c && d) in
      let scl_high = is_high scl in
      let eq x v = Op (Eq, R x, K v) in
      let not_ x = Op (Xor, R x, K 1) in
      (* SCL released (at least t_low after the fall: now), read high
         (stretched: up to t_timeout), t := that read *)
      let high_phase = [ delay t_low; Put (scl, rel0, None); Wait ([ (Level scl_high, None) ], Some (Within (ms 25), Some "tmo")); Stamp t ] in
      (* our fall exactly d after t; now is the fall *)
      let fall_after d = [ Set (t, Op (Add, R t, K d)); Put (scl, low0, Some t); Wait ([], Some (At_t t, None)) ] in
      let fin = [ Abort (`Port sda); Abort (`Port scl) ] in
      let go_tx v = [ Set (bt, v); Goto "tx" ] in
      (* an action that does nothing: a cycle's delay (the old's hold), so
         that each pass of the script's loop blocks (the schedule check
         cannot bound a loop through the script table without one) *)
      let skip = [ delay 1; Goto "next" ] in
      [ { tr_name = "message";
          blocks =
            [ b "go"
                ([ Config (sda, data_coder scl); Config (scl, Lib_od.seg_coder ()) ]
                @ [ If (Op (And, eq proto 5, Op (Or, eq count 0, Op (Ltu, K 32, R count))), [ End (Some bad_count) ], []); Set (pc, K 0); Set (err, K 0) ]);
              b "next"
                [ Set (act, Idx (script, Op (Or, Op (Shl, R proto, K 3), R pc))); Set (pc, Op (Add, R pc, K 1)); Set (ret, K 0);
                  If (eq act a_start, [ Goto "start" ], []);
                  If (Op (Or, eq act a_addr_w, Op (Or, eq act a_addr_r, eq act a_addr_rw)), [ Goto "addr" ], []);
                  If (eq act a_sr, [ Goto "sr" ], []);
                  If (eq act a_cmd, go_tx (R cmd), []);
                  If (eq act a_lo, go_tx (Ext (R data, 0, 8)), []);
                  If (eq act a_hi, [ If (R wide, go_tx (Ext (R data, 8, 8)), skip) ], []);
                  If (eq act a_count, [ Set (nn, R count) ] @ go_tx (R count), []);
                  If (eq act a_put_block, [ Goto "put_block" ], []);
                  If (eq act a_get_data, [ If (R wide, [ Set (k, K 2) ], [ Set (k, K 1) ]); Goto "gd" ], []);
                  If (eq act a_get_block, [ Set (blk, K 0); Set (nack, K 0); Set (ret, K 2); Goto "rx" ], []);
                  If (eq act a_put_pec, [ If (R use_pec, go_tx (Ext (R pec, 8, 8)), skip) ], []);
                  Goto "stop" ];
              (* START: SDA low with SCL high, SCL's fall t_hd:sta later *)
              b "start" ([ Wait ([ (Level idle_bus, None) ], Some (Within (ms 1), Some "busy")); Set (pec, K 0); Put (sda, low0, None); Stamp t ] @ fall_after (t_hd_sta + 3) @ [ Goto "next" ]);
              b "addr"
                [ Set (bt, Op (Shl, R addr, K 1));
                  If (eq act a_addr_r, [ Set (bt, Op (Or, R bt, K 1)) ], []);
                  If (eq act a_addr_rw, [ Set (bt, Op (Or, R bt, R rw)) ], []);
                  Goto "tx" ];
              (* Sr: SDA released after the ACK, SCL's rise, t_su:sta, SDA's fall, t_hd:sta, SCL's fall *)
              b "sr" ([ Put (sda, rel0, None) ] @ high_phase @ [ Set (t, Op (Add, R t, K t_su_sta)); Put (sda, low0, Some t) ] @ fall_after t_hd_sta @ [ Goto "next" ]);
              b "put_block" [ If (eq nn 0, skip, []); Pop (tx_block, bt); Set (nn, Op (Sub, R nn, K 1)); Set (ret, K 4) ];
              (* a byte sent (in b, under arbitration), then the receiver's ACK *)
              b "tx" [ Crc (pec, None, crc8, R bt, 8); Put (sda, arb_word (R bt), None); Set (n, K 8); Set (cret, K 0); Goto "clk" ];
              b "tx_ack" [ Get (sda, w, 8); If (Ev (Flag sda), [ Goto "lost" ], []); Put (sda, rx_word ~last:true 1, None); Set (n, K 1); Set (cret, K 1); Goto "clk" ];
              b "tx_done" [ Get (sda, nack, 1); If (R nack, [ Set (err, K nack_e); Goto "stop" ], []); If (eq ret 4, [ Goto "put_block" ], []); Goto "next" ];
              (* a byte read into b, then our ACK (nack: 1) *)
              b "rx" [ Put (sda, rx_word ~last:true 8, None); Set (n, K 8); Set (cret, K 2); Goto "clk" ];
              b "rx_ack" [ Get (sda, bt, 8); Crc (pec, None, crc8, R bt, 8); Put (sda, tx_word ~last:true (R nack) 1, None); Set (n, K 1); Set (cret, K 3); Goto "clk" ];
              (* n SCL cycles from our fall (now), then on by cret *)
              b "clk"
                (high_phase @ fall_after t_high
                @ [ Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 0), [ Goto "clk" ], []);
                    If (eq cret 0, [ Goto "tx_ack" ], []); If (eq cret 1, [ Goto "tx_done" ], []); If (eq cret 2, [ Goto "rx_ack" ], []) ]);
              (* after a read byte's ACK, by ret: 1 data, 2 block, 3 the PEC *)
              b "rx_done" [ If (eq ret 1, [ Goto "got" ], []); If (eq ret 2, [ Goto "block_more" ], []); If (Op (Ne, R pec, K 0), [ Set (err, K pec_e); Goto "stop" ], []); Goto "next" ];
              (* k data bytes, low first, then the PEC (if on) *)
              b "gd" [ Set (k, Op (Sub, R k, K 1)); Set (nack, Op (And, eq k 0, not_ use_pec)); Set (ret, K 1); Goto "rx" ];
              b "got"
                [ If (Op (Ne, R k, K 0), [ Set (lo, R bt); Goto "gd" ], []);
                  If (R wide, [ Set (rdata, Op (Or, Op (Shl, R bt, K 8), R lo)) ], [ Set (rdata, R bt) ]);
                  Goto "pec_rd" ];
              b "block_more"
                [ If (R blk, [ Push (rx_block, R bt); Set (nn, Op (Sub, R nn, K 1)) ],
                    [ Set (blk, K 1); Set (nn, R bt); If (Op (Or, eq bt 0, Op (Ltu, K 32, R bt)), fin @ [ End (Some bad_count) ], []); Set (rdata, R bt) ]);
                  If (eq nn 0, [ Goto "pec_rd" ], []);
                  Set (nack, Op (And, eq nn 1, not_ use_pec)); Set (ret, K 2); Goto "rx" ];
              b "pec_rd" ([ If (R use_pec, [ Set (nack, K 1); Set (ret, K 3); Goto "rx" ], []) ] @ skip);
              (* STOP: SDA low after the last ACK, SCL's rise, t_su:sto, SDA released, t_buf *)
              b "stop"
                ([ Put (sda, low0, None) ] @ high_phase
                @ [ Set (t, Op (Add, R t, K t_su_sto)); Put (sda, rel0, Some t); Set (t, Op (Add, R t, K t_buf)); Wait ([], Some (At_t t, None)) ]
                @ fin @ [ If (eq err nack_e, [ End (Some nack_e) ], []); If (eq err pec_e, [ End (Some pec_e) ], []); End None ]);
              b "lost" (fin @ [ End (Some arb_lost) ]);
              b "tmo" (fin @ [ End (Some clock_timeout) ]);
              b "busy" [ Abort (`Port sda); Abort (`Port scl); End (Some bus_busy) ] ] } ])

let smbus_device () =
  let sda = pin "sda" and scl = pin "scl" in
  proc "smbus_device" [ (sda, `Od); (scl, `Od) ] (fun () ->
      let my_addr = param "my_addr" 7 and pec_en = param "pec_en" 1 in
      let read_data = chan ~depth:32 ~to_host:false "read_data" and written = chan ~depth:40 ~to_host:true "written" in
      let w = var "w" 8 and bt = var "b" 8 and rw = var "rw" 1 and nack = var "nack" 1 and pec = var "pec" 16 and in_msg = var "in_msg" 1 in
      let edge = start_stop sda scl and fall = falls scl in
      [ { tr_name = "serve";
          blocks =
            [ b "init" [ Config (sda, data_coder scl); Config (scl, Lib_od.seg_coder ()); Set (in_msg, K 0); Set (rw, K 0); On [ (Fired edge, "Edge") ] ];
              b "Idle" [ Wait ([ (Fired edge, Some "Edge") ], None) ];
              (* START (SDA low) or STOP *)
              b "Edge" [ Abort (`Port sda); Abort (`Cond edge); On [ (Fired edge, "Edge") ]; If (Op (Ne, Pin sda, K 0), [ Goto "Stop" ], []) ];
              b "Address"
                [ If (R in_msg, [], [ Set (pec, K 0) ]); Set (in_msg, K 1);
                  Put (sda, rx_word ~last:true 8, None); Get (sda, w, 8); Set (rw, Ext (R w, 0, 1));
                  If (Op (Ne, Op (Shr, R w, K 1), R my_addr), [ Goto "Idle" ], []);
                  ack0 sda; Crc (pec, None, crc8, R w, 8);
                  If (R rw, [ If (Ev (Data read_data), [ Pop (read_data, bt); Goto "Send" ], [ Goto "Stretch" ]) ], []) ];
              b "Write" [ Put (sda, rx_word ~last:true 8, None); Get (sda, bt, 8); ack0 sda; Push (written, R bt); Crc (pec, None, crc8, R bt, 8); Goto "Write" ];
              (* no byte: SCL held low from the fall after our ACK until the host has one *)
              b "Stretch"
                (Wait ([ (Taken sda, None) ], None) :: wait_edge fall
                @ [ Put (scl, low0, None); Wait ([ (Data read_data, None) ], Some (Within (ms 30), Some "Reset")); Pop (read_data, bt);
                    Put (sda, tx_word ~last:true (R bt) 8, None); delay 60; Put (scl, rel0, None); Goto "Ack_rd" ]);
              b "Send" [ Put (sda, tx_word ~last:true (R bt) 8, None) ];
              b "Ack_rd" [ Put (sda, rx_word ~last:true 1, None); Get (sda, nack, 1); Crc (pec, None, crc8, R bt, 8); If (R nack, [ Goto "Idle" ], []) ];
              b "Read_next" [ If (Ev (Data read_data), [ Pop (read_data, bt) ], [ If (R pec_en, [ Set (bt, Ext (R pec, 8, 8)) ], [ Set (bt, K 0xFF) ]) ]); Goto "Send" ];
              b "Stop" [ If (Op (And, R in_msg, Op (Xor, R rw, K 1)), [ Push (written, Op (Or, K 0x100, Op (Eq, R pec, K 0))) ], []); Set (in_msg, K 0); Goto "Idle" ];
              b "Reset" [ Abort (`Port scl); Abort (`Port sda); Set (in_msg, K 0); Goto "Idle" ] ] } ])

let arp_agent () =
  let sda = pin "asda" and scl = pin "ascl" in
  proc "arp_agent" [ (sda, `Od); (scl, `Od) ] (fun () ->
      let udid = Array.init 8 (fun k -> param (Host.name "udid" k) 16) and default_addr = param "default_addr" 7 in
      let assigned = result "assigned" 7 and resolved = result "resolved" 1 in
      let w = var "w" 8 and aa = var "aa" 7 and arw = var "arw" 1 and c = var "c" 8 and x = var "x" 8 and an = var "an" 1 and apec = var "apec" 16 in
      let amsg = var "amsg" 1 and i = var "i" 5 and match_ = var "match" 1 and uw = var "uw" 16 in
      let ut = table "ut" (Array.make 8 0) in
      let edge = start_stop sda scl in
      let crc v = Crc (apec, None, crc8, v, 8) in
      (* the UDID from the params, word 7 first on the wire *)
      let load = Set (i, K 0) :: List.init 8 (fun k -> Store (ut, K k, R udid.(k))) in
      (* byte i (1..16) of the UDID (MSB first) into uw *)
      let ubyte =
        [ Set (uw, Idx (ut, Op (Sub, K 7, Op (Shr, Op (Sub, R i, K 1), K 1))));
          If (Ext (R i, 0, 1), [ Set (uw, Op (Shr, R uw, K 8)) ], [ Set (uw, Op (And, R uw, K 0xFF)) ]) ]
      in
      (* a byte read into x and ACKed, into the PEC *)
      let rcv = [ Put (sda, rx_word ~last:true 8, None); Get (sda, x, 8); ack0 sda; crc (R x) ] in
      [ { tr_name = "arp_serve";
          blocks =
            [ b "init" [ Config (sda, data_coder scl); Set (assigned, R default_addr); Set (amsg, K 0); On [ (Fired edge, "Edge") ] ];
              b "Idle" [ Wait ([ (Fired edge, Some "Edge") ], None) ];
              b "Edge" [ Abort (`Port sda); Abort (`Cond edge); On [ (Fired edge, "Edge") ]; If (Op (Ne, Pin sda, K 0), [ Set (amsg, K 0); Goto "Idle" ], []) ];
              b "Addr"
                [ If (R amsg, [], [ Set (apec, K 0); Set (c, K 0) ]); Set (amsg, K 1);
                  Put (sda, rx_word ~last:true 8, None); Get (sda, w, 8); Set (aa, Op (Shr, R w, K 1)); Set (arw, Ext (R w, 0, 1));
                  If (Op (Ne, R aa, K 0x61), [ Goto "Idle" ], []);
                  ack0 sda; crc (R w);
                  If (R arw, [ If (Op (And, Op (Eq, R c, K 3), Op (Xor, R resolved, K 1)), load @ [ Set (x, K 0x11); Goto "Udid" ], [ Goto "Idle" ]) ], []) ];
              b "Cmd"
                [ Put (sda, rx_word ~last:true 8, None); Get (sda, c, 8); ack0 sda; crc (R c);
                  If (Op (Eq, R c, K 0x01), [ Goto "Prep" ], []);
                  If (Op (Eq, R c, K 0x04), load @ [ Set (match_, K 1); Goto "Assign" ], []);
                  (* 0x03: the read follows the Sr (the handler takes it) *)
                  Goto "Idle" ];
              b "Prep" (rcv @ [ If (Op (Eq, R apec, K 0), [ Set (resolved, K 0) ], []); Goto "Idle" ]);
              (* count, 16 UDID bytes, our address, PEC: each under arbitration *)
              b "Udid"
                ([ Put (sda, arb_word (R x), None); Put (sda, rx_word ~last:true 1, None); Get (sda, w, 8); If (Ev (Flag sda), [ Goto "Idle" ], []); Get (sda, an, 1); crc (R x);
                   If (Op (Or, R an, Op (Eq, R i, K 18)), [ Goto "Idle" ], []);
                   Set (i, Op (Add, R i, K 1));
                   If (Op (Eq, R i, K 18), [ Set (x, Ext (R apec, 8, 8)); Goto "Udid" ], []);
                   If (Op (Eq, R i, K 17), [ Set (x, Op (Or, Op (Shl, R assigned, K 1), K 1)); Goto "Udid" ], []) ]
                @ ubyte @ [ Set (x, R uw); Goto "Udid" ]);
              (* count, 16 UDID bytes (each compared), the new address, PEC *)
              b "Assign" (rcv @ [ Set (i, K 1) ]);
              b "As_udid" (rcv @ ubyte @ [ If (Op (Ne, R x, R uw), [ Set (match_, K 0) ], []); Set (i, Op (Add, R i, K 1)); If (Op (Ne, R i, K 17), [ Goto "As_udid" ], []) ]);
              b "As_end"
                (rcv @ [ Set (aa, Op (Shr, R x, K 1)) ] @ rcv
                @ [ If (Op (And, R match_, Op (Eq, R apec, K 0)), [ Set (assigned, R aa); Set (resolved, K 1) ], []); Goto "Idle" ]) ] } ])

let all = [ ("smbus_controller", smbus_controller, [ ("scl", 500) ]); ("smbus_device", smbus_device, [ ("scl", 500) ]); ("arp_agent", arp_agent, [ ("ascl", 500) ]) ]
