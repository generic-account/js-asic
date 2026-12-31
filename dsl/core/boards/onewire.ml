(* dsl/fanout/onewire.ml (1-Wire master, standard speed and overdrive,
   AN126 / AN187 / AN27) and dsl/interp/test/protos.ml's Onewire_device
   in the core, with the old host names: master params rom_command (2),
   rom (64: rom, rom#1, rom#2, rom#3, Core.Host), writes, reads, crc_last,
   pullup (26: pullup, pullup#1), alarm; results crc_ok, found (64),
   last; FIFOs tx_bytes / rx_bytes; pins dq (open drain), spu (out);
   transactions reset, standard_speed, command, search_first,
   search_next; fail codes Bus_short 0, No_presence 1, No_devices 2,
   Rom_crc 3, Search_done 4. Device: params d0 d1, vars cmd func, pin dq,
   transaction serve.

   The master's slots are port items, queued back to back (so a slot is
   exactly its length, wherever the thread is): a write slot is a low
   segment and a released one (the bit's lengths); a read slot is the
   write-1 low and a 1-bit read word on the port's Rate timing, read [a]
   after the low (AN126's 14.9 us from the fall), the slot's rest [b]
   released. Speed (fast) picks the lengths (constants: the schedule
   check times constant segments) and the Rate. The reset's low is segments (each <= 4095 cycles), the
   presence read and the bus checks by time (from a stamp at the low's
   start).
   The strong pullup: spu high from idle at t, low after a wait to t + pullup, the
   26-bit wait counted down in two registers (At_t chunks).

   The device reads on a Rate line started by dq's fall (start_on), a
   repeating 1-bit word (each repeat at the next fall, read 30 us after
   it); it sends a 0 by holding dq low from a seen fall. *)
open Jscore
open Core
open Lib
open Lib_od

let bus_short = 0 and no_presence = 1 and no_devices = 2 and rom_crc = 3 and search_done = 4

(* AN27 CRC-8 (x^8 + x^5 + x^4 + 1), bits in wire order (LSB first): the reflected form *)
let crc8_spec = { width = 8; poly = 0x31; lsb = true }

(* code as blocks: straight-line pieces, a label where a loop starts *)
type code = { mutable blocks : block list; mutable cur : stmt list; mutable name : string; mutable n : int; pre : string }

let code pre = { blocks = []; cur = []; name = pre ^ "go"; n = 0; pre }
let emit c l = c.cur <- c.cur @ l
let label c name = c.blocks <- c.blocks @ [ { name = c.name; body = c.cur } ]; c.cur <- []; c.name <- name
let fresh c s = c.n <- c.n + 1; Printf.sprintf "%s%s%d" c.pre s c.n
let finish c = label c ""; c.blocks

(* a loop of [n] (a reg) times over [body] (n > 0) *)
let times c cnt n body =
  let l = fresh c "loop" in
  emit c [ Set (cnt, n) ];
  label c l;
  body ();
  emit c [ Set (cnt, R cnt -: K 1); If (R cnt <>: K 0, [ Goto l ], []) ]

(* a segment of [len] cycles (any), as port segments of at most 4095 *)
let segs pn level len =
  let k = (len + 4094) / 4095 in
  List.init k (fun i -> Put (pn, Seg { level; len = K ((len / k) + if i < len mod k then 1 else 0) }, None))

(* a segment's level holds after it (the port's last level): a release ends a low *)
(* the port's last item done: two last segments (len 0) behind it, the
   second taken. A queued item leaves the buffer at the last read of the
   word before (Port_spec), a segment at its start: so the second leaves
   it as the first starts, at the end of the item before *)
let drain pn =
  let rel = Put (pn, Seg { level = `Released; len = K 0 }, None) in
  [ rel; rel; Wait ([ (Taken pn, None) ], None) ]

(* AN126 Table 1 (cycles): a 1 low lo1 then released rel1, a 0 low lo0
   then rel0; a read slot is a 1, read 14.9 us (1.95 us) after its fall:
   [ra] after the low, the rest [rb] *)
type speed = { lo1 : int; rel1 : int; lo0 : int; rel0 : int; ra : int; rb : int }

let standard = { lo1 = 360; rel1 = 3840; lo0 = 3600; rel0 = 600; ra = 534; rb = 3306 }
let overdrive = { lo1 = 60; rel1 = 450; lo0 = 450; rel0 = 150; ra = 57; rb = 393 }
let slot_coder sp = coder ~od:true (rate (K sp.ra) (K sp.rb))

let master () =
  let dq = pin "dq" and spu = pin "spu" in
  proc "onewire_master" [ (dq, `Od); (spu, `Out) ] (fun () ->
      let rom_command = param "rom_command" 2 and writes = param "writes" 8 and reads = param "reads" 8 and crc_last = param "crc_last" 1 in
      let rom = List.init 4 (fun k -> param (Host.name "rom" k) 16) in
      let pullup = param "pullup" 16 and pullup1 = param (Host.name "pullup" 1) 10 and alarm = param "alarm" 1 in
      let crc_ok = result "crc_ok" 1 and last = result "last" 1 and found = List.init 4 (fun k -> result (Host.name "found" k) 16) in
      let fast = var "fast" 1 and present = var "present" 1 in
      let rom_no = List.init 4 (fun k -> var (Host.name "rom_no" k) 16) in
      let last_discrepancy = var "last_discrepancy" 7 and last_zero = var "last_zero" 7 and last_device = var "last_device" 1 in
      let id_bit = var "id_bit" 1 and cmp_bit = var "cmp_bit" 1 and dir = var "dir" 1 and idx = var "idx" 7 and crc8 = var "crc8" 8 in
      let tx_bytes = chan ~depth:256 ~to_host:false "tx_bytes" and rx_bytes = chan ~depth:32 ~to_host:true "rx_bytes" in
      let b = var "b" 16 and sh = var "sh" 16 and cnt = var "cnt" 16 and cnt2 = var "cnt2" 16 and t = var "t" 16 and bit_r = var "bit_r" 1 in
      let p_lo = var "p_lo" 16 and p_hi = var "p_hi" 10 in
      let dq_high = is_high dq in
      let rom_bytes = table "rom_bytes" [| 0xCC; 0x55; 0x3C; 0x69 |] in
      (* each slot length a constant, chosen by fast (the schedule check
         times constant segments) *)
      let by_speed f = [ If (R fast, f overdrive, f standard) ] in
      let overdrive_cfg = [ Config (dq, slot_coder overdrive) ] in
      (* the load-time Configs (Core.Load): spu low, dq at standard (no
         DRV: at standard speed the reset's low is the first item, cycle
         0); overdrive's Config after them (with its DRV) *)
      let init = [ Config (spu, coder ~idle:Low (rate (K 1) (K 1))); Config (dq, slot_coder standard); If (R fast, overdrive_cfg, []) ] in
      let slot lo rel = [ Put (dq, Seg { level = `Low; len = K lo }, None); Put (dq, Seg { level = `Released; len = K rel }, None) ] in
      let write_bit e = by_speed (fun sp -> [ If (e, slot sp.lo1 sp.rel1, slot sp.lo0 sp.rel0) ]) in
      let read_bit r = by_speed (fun sp -> [ Put (dq, Seg { level = `Low; len = K sp.lo1 }, None) ]) @ [ Put (dq, rx_word 1, None); Get (dq, r, 1) ] in
      (* [n] bits of [e], LSB first *)
      let write_bits c e n = emit c [ Set (sh, e) ]; times c cnt (K n) (fun () -> emit c (write_bit (bit (R sh) 0) @ [ Set (sh, R sh >>: 1) ])) in
      let read_byte c r = emit c [ Set (r, K 0) ]; times c cnt (K 8) (fun () -> emit c (read_bit bit_r @ [ Set (r, Op (Or, R r >>: 1, R bit_r <<: 7)) ])) in
      (* AN126 "Reset": low H, the presence read I after the release, J more *)
      let reset_at ~g ~h ~i ~j =
        (* from idle (now + 3), timed from the stamp just after *)
        (if g > 0 then [ Put (dq, Seg { level = `Released; len = K g }, None) ] else [])
        @ [ List.hd (segs dq `Low h); Stamp t; Set (t, R t +: K (Window.start_lat + g)) ]
        @ List.tl (segs dq `Low h)
        @ [ Put (dq, Seg { level = `Released; len = K 0 }, None) ]
        @ [ Set (t, R t +: K (h + i)); Wait ([], Some (At_t t, None)); Set (present, Pin dq ==: K 0);
            (* the bus checked a little before J ends (still released: a
               short); the next slot from J's end and 11 cycles more: a
               master beside it whose reset started up to 10 cycles later
               (the old program's steps before it: 4..7 cycles) checks
               the bus at its J's end before this slot's fall (J is a
               minimum: AN126's 410 us recovery). That start is a release
               put At it (the slots queue behind it): the thread's steps
               to the first slot's Put take no time on the wire (on the
               chip, ~14 ops at 1 slot: ~110 cycles) *)
            Set (t, R t +: K (j - 200)); Wait ([], Some (At_t t, None)); If (Pin dq ==: K 0, [ End (Some bus_short) ], []);
            Set (t, R t +: K (200 + 11)); Put (dq, Seg { level = `Released; len = K 0 }, Some t) ]
      in
      let reset_pulse =
        [ If (Pin dq ==: K 0, [ End (Some bus_short) ], []);
          If (R fast, reset_at ~g:150 ~h:4200 ~i:510 ~j:2400, reset_at ~g:0 ~h:28800 ~i:4200 ~j:24600);
          If (R present ==: K 0, [ (* the old program's steps after J, as finish_bus *) Wait ([], Some (At_t t, None)); delay 47; End (Some no_presence) ], []) ]
      in
      (* a transaction ends once its last slot has: the port drained, then
         the old program's own steps after it (its Done no earlier than
         the old one's: a bench writes params once it reads Done) *)
      let finish_bus = drain dq @ [ delay 50; End None ] in
      let restart = [ Set (last_discrepancy, K 0); Set (last_device, K 0) ] in
      (* ---- command ---- *)
      let command =
        let c = code "c:" in
        emit c (init @ reset_pulse @ [ Set (b, Idx (rom_bytes, R rom_command)) ]);
        write_bits c (R b) 8;
        (* 3C / 69: the rest at overdrive *)
        emit c [ If (bit (R rom_command) 1, [ Set (fast, K 1) ] @ overdrive_cfg, []) ];
        let no_rom = fresh c "norom" in
        emit c [ If (bit (R rom_command) 0 ==: K 0, [ Goto no_rom ], []) ];
        List.iter (fun r -> write_bits c (R r) 16) rom;
        label c no_rom;
        let no_w = fresh c "now" in
        emit c [ If (R writes ==: K 0, [ Goto no_w ], []) ];
        times c cnt2 (R writes) (fun () -> emit c [ Pop (tx_bytes, b) ]; write_bits c (R b) 8);
        label c no_w;
        (* DS18B20 "Powering": the strong pullup once the last slot lets the bus go *)
        let no_p = fresh c "nop" in
        emit c [ If (Op (Or, R pullup, R pullup1) ==: K 0, [ Goto no_p ], []) ];
        emit c ([ Set (p_lo, R pullup); Set (p_hi, R pullup1) ] @ drain dq @ [ Wait ([ (Level dq_high, None) ], None) ]);
        (* high from idle at t, low At t + pullup: the wait counted down in
           chunks of 2000 (an At is 5..4098 cycles ahead) *)
        let pl = fresh c "pl" and pe = fresh c "pe" in
        emit c [ Put (spu, Seg { level = `High; len = K 0 }, None); Stamp t; Set (t, R t +: K Window.start_lat) ];
        label c pl;
        emit c
          [ If (Op (And, R p_hi ==: K 0, Op (Ltu, K 4000, R p_lo) ==: K 0), [ Goto pe ], []);
            Set (t, R t +: K 2000);
            Wait ([], Some (At_t t, None));
            If (Op (Ltu, R p_lo, K 2000), [ Set (p_hi, R p_hi -: K 1) ], []);
            Set (p_lo, R p_lo -: K 2000);
            Goto pl ];
        label c pe;
        emit c [ Set (t, R t +: R p_lo); Wait ([], Some (At_t t, None)); Put (spu, Seg { level = `Low; len = K 0 }, None) ];
        label c no_p;
        let fin = fresh c "fin" and lastb = fresh c "lastb" in
        emit c [ If (R reads ==: K 0, [ Goto fin ], []); Set (crc8, K 0); If (R crc_last, [ Set (cnt2, R reads -: K 1) ], [ Set (cnt2, R reads) ]); If (R cnt2 ==: K 0, [ Goto lastb ], []) ];
        times c cnt2 (R cnt2) (fun () -> read_byte c b; emit c [ Crc (crc8, None, crc8_spec, R b, 8); Push (rx_bytes, R b) ]);
        label c lastb;
        emit c [ If (R crc_last ==: K 0, [ Goto fin ], []) ];
        read_byte c b;
        emit c [ Crc (crc8, None, crc8_spec, R b, 8); Set (crc_ok, R crc8 ==: K 0) ];
        label c fin;
        emit c (finish_bus);
        finish c
      in
      (* ---- AN187 search ---- *)
      let search pre ~first =
        let c = code pre in
        let r0, r1, r2, r3 = match rom_no with [ a; b; c; d ] -> (a, b, c, d) | _ -> assert false in
        emit c (init @ (if first then restart else []) @ [ If (R last_device, [ End (Some search_done) ], []) ] @ reset_pulse);
        emit c [ If (R alarm, [ Set (b, K 0xEC) ], [ Set (b, K 0xF0) ]) ];
        write_bits c (R b) 8;
        emit c [ Set (idx, K 1); Set (last_zero, K 0); Set (crc8, K 0) ];
        let l = fresh c "bit" in
        label c l;
        emit c
          (read_bit id_bit @ read_bit cmp_bit
          @ [ If (Op (And, R id_bit, R cmp_bit), restart @ [ End (Some no_devices) ], []);
              If
                ( Op (Xor, R id_bit, R cmp_bit),
                  [ Set (dir, R id_bit) ],
                  [ If (Op (Ltu, R idx, R last_discrepancy), [ Set (dir, bit (R r0) 0) ], [ Set (dir, R idx ==: R last_discrepancy) ]); If (R dir ==: K 0, [ Set (last_zero, R idx) ], []) ] ) ]
          @ write_bit (R dir)
          @ [ Crc (crc8, None, crc8_spec, R dir, 1);
              (* rom_no := dir @: rom_no[63:1] *)
              Set (r0, Op (Or, R r0 >>: 1, R r1 <<: 15));
              Set (r1, Op (Or, R r1 >>: 1, R r2 <<: 15));
              Set (r2, Op (Or, R r2 >>: 1, R r3 <<: 15));
              Set (r3, Op (Or, R r3 >>: 1, R dir <<: 15));
              Set (idx, R idx +: K 1);
              If (R idx <>: K 65, [ Goto l ], []) ]);
        emit c
          [ If (Op (Or, R crc8 <>: K 0, Op (And, R r0, K 0xFF) ==: K 0), restart @ [ End (Some rom_crc) ], []);
            Set (last_discrepancy, R last_zero);
            Set (last_device, R last_zero ==: K 0) ];
        emit c (List.map2 (fun f r -> Set (f, R r)) found rom_no @ [ Set (last, R last_device) ] @ finish_bus);
        finish c
      in
      [ { tr_name = "reset"; blocks = [ { name = "r:go"; body = init @ reset_pulse @ finish_bus } ] };
        { tr_name = "standard_speed"; blocks = [ { name = "s:go"; body = [ Set (fast, K 0) ] @ init @ reset_pulse @ finish_bus } ] };
        { tr_name = "command"; blocks = command };
        { tr_name = "search_first"; blocks = search "f:" ~first:true };
        { tr_name = "search_next"; blocks = search "n:" ~first:false } ])

let device () =
  let dq = pin "dq" in
  proc "onewire_device" [ (dq, `Od) ] (fun () ->
      let d0 = param "d0" 8 and d1 = param "d1" 8 in
      let cmd = result "cmd" 8 and func = result "func" 8 in
      let bit_r = var "bit_r" 1 and sh = var "sh" 16 and cnt = var "cnt" 16 in
      let low400 = stable_for (is_low dq) 24_000 and dq_high = is_high dq and fall = falls dq in
      let c = code "d:" in
      (* the master's slots: read 30 us after each fall *)
      emit c [ Config (dq, coder ~od:true ~start_on:Fall (rate (K 1800) (K 1000))) ];
      label c "d:serve";
      (* presence: 15 us after the reset's release, low 120 us *)
      emit c
        ([ Wait ([ (Level low400, None) ], None); Wait ([ (Level dq_high, None) ], None); Put (dq, Seg { level = `Released; len = K 900 }, None) ]
        @ segs dq `Low 7200 @ drain dq
        @ [ Wait ([ (Level dq_high, None) ], None); Put (dq, rx_word ~rep:true 1, None) ]);
      let byte r = emit c [ Set (r, K 0) ]; times c cnt (K 8) (fun () -> emit c [ Get (dq, bit_r, 1); Set (r, Op (Or, R r >>: 1, R bit_r <<: 7)) ]) in
      byte cmd;
      byte func;
      (* d0, d1 in the master's read slots, the old line's pulses from the
         slot's seen fall: a 0 low 60 us, a 1 low 6 us (inside the
         master's own low) *)
      emit c [ Abort (`Port dq); Set (sh, Op (Or, R d0, R d1 <<: 8)) ];
      times c cnt (K 16) (fun () ->
          emit c (wait_edge fall @ [ If (bit (R sh) 0, low_pulse dq (K 360), low_pulse dq (K 3600)); Set (sh, R sh >>: 1) ]));
      emit c [ Goto "d:serve" ];
      [ { tr_name = "serve"; blocks = finish c } ])
