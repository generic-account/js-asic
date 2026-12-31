(* dsl/examples/i2c.ml (I2C Fast-mode node: a controller transaction that
   reads a register, with arbitration, and a target transaction) in the
   core. Times in cycles at 60 MHz (UM10204 Table 10, as the old file).
   Host names: params my_addr device register, result value, FIFOs
   read_data / writes, pins sda scl (open drain), transactions
   read_register / target; fail codes Bus_busy 0, Nack 1,
   Arbitration_lost 2, Stretch_timeout 3.

   Two ports (freeze.md F11, no new hardware): SCL's, open drain, idle
   released, driven by segments (low t_low, then released); SDA's,
   clocked by SCL's pin net (Clock_in: sampled at the rise, changed
   t_hd_dat after the fall), for the controller and the target alike, so
   the SDA port is configured once, at load. Each SCL cycle the thread
   releases SCL, waits for its rise (a stretching target, or another
   controller: clock synchronisation), stamps it and puts the next fall
   exactly t_high later (At). START / Sr: SDA low by a timed segment with
   SCL high, the first data word queued behind it (it starts t_hd_dat
   after SCL's fall); a data word queued behind an RX word starts at the
   change edge after its read (t_hd_dat after SCL's fall), as does the
   STOP's low segment. Arbitration: the byte's word with check Arb on the
   clocked port (tport computes lost in ck mode as in the plain timer;
   tport_props' legal set has arb only without ck: an open proof item). *)
open Jscore
open Core
open Lib

(* a speed class's times, in cycles; [stretch_max] the longest SCL
   stretch we wait for (a Wait deadline: core_lower chunks a long one) *)
type timing = { t_low : int; t_high : int; t_hd_dat : int; t_hd_sta : int; t_su_sta : int; t_su_sto : int; t_buf : int; t_rise : int; stretch_max : int }

let bus_busy = 0 and nack_err = 1 and arb_lost = 2 and stretch_timeout = 3
let ms n = n * 60_000

(* Fast-mode (400 kHz), the old file's: the longest SCL stretch we wait
   for 0.5 ms (I2C itself sets no bound) *)
let fast = { t_low = 78; t_high = 72; t_hd_dat = 18; t_hd_sta = 36; t_su_sta = 36; t_su_sto = 36; t_buf = 78; t_rise = 18; stretch_max = 30_000 }

(* SMBus 3.x, 100 kHz class (t_LOW 4.7 us, t_HIGH 4.0 us, t_HD;DAT 0.3 us,
   t_HD;STA 4.0 us, t_SU;STA 4.7 us, t_SU;STO 4.0 us, t_BUF 4.7 us, t_R
   1 us): SCL low longer than t_TIMEOUT (35 ms, 2.1M cycles) ends the
   transaction (Stretch_timeout): a chunked deadline, no port feature *)
let smbus = { t_low = 282; t_high = 240; t_hd_dat = 18; t_hd_sta = 240; t_su_sta = 282; t_su_sto = 240; t_buf = 282; t_rise = 60; stretch_max = ms 35 }

let node_of ~name tm =
  let { t_low; t_high; t_hd_dat; t_hd_sta; t_su_sta; t_su_sto; t_buf; t_rise; stretch_max } = tm in
  let sda = pin "sda" and scl = pin "scl" in
  proc name [ (sda, `Od); (scl, `Od) ] (fun () ->
      let my_addr = param "my_addr" 7 and device = param "device" 7 and register = param "register" 8 and value = result "value" 8 in
      let addr = var "addr" 7 and reg = result "reg" 8 and data = var "data" 8 and w = var "w" 8 and nack = var "nack" 1 in
      let read_data = chan ~to_host:false "read_data" and writes = chan ~to_host:true "writes" in
      let started = edge_while sda ~rising:false scl ~level:true and stopped = edge_while sda ~rising:true scl ~level:true in
      let free = entry ~b:(Spin sda) (Spin scl) ~mode:(Held (t_buf - 1)) (fun a _ b _ -> a && b) in
      let target_c = coder ~od:true ~msb:true (Clock_in { clock = scl; sample = Rise; hold = t_hd_dat }) in
      let scl_c = coder ~od:true (rate (K t_low) (K t_high)) in
      (* SCL high: also the net SDA's port is clocked by (one entry) *)
      let scl_high = is_high scl in
      (* the controller's SCL time; its cycle count is the target's [data] (never live at once) *)
      let t = var "t" 16 and sv = var "sv" 16 and n = data in
      let ack0 = Put (sda, tx_word ~last:true (K 0) 1, None) in
      (* ---- target: a machine with ~on (stopped -> on_stop, started -> Address) ---- *)
      let serve ~pre ~on_stop =
        let l s = pre ^ s in
        let rearm = [ Abort (`Cond stopped); Abort (`Cond started); On [ (Fired stopped, l "Stop"); (Fired started, l "Start") ] ] in
        [ { name = l "Stop"; body = [ Abort (`Port sda) ] @ rearm @ [ Goto (l on_stop) ] };
          { name = l "Start"; body = [ Abort (`Port sda) ] @ rearm @ [ Goto (l "Address") ] };
          { name = l "Address"; body = [ Put (sda, rx_word 8, None); Get (sda, w, 8); Set (addr, Op (Shr, R w, K 1)) ] };
          (* the ACK is due at the next SCL fall: the test and the ACK first *)
          { name = l "Address_ack"; body = [ If (Op (Ne, R addr, R my_addr), [ Goto (l "Idle") ], []); ack0; If (Ext (R w, 0, 1), [ Goto (l "Reading") ], [ Goto (l "Writing_reg") ]) ] };
          { name = l "Reading";
            body =
              [ If (Ev (Data read_data), [ Pop (read_data, data) ], [ Set (data, K 0) ]);
                Put (sda, tx_word (R data) 8, None); Put (sda, rx_word 1, None); Get (sda, nack, 1);
                If (R nack, [ Goto (l "Idle") ], [ Goto (l "Reading") ]) ] };
          { name = l "Writing_reg"; body = [ Put (sda, rx_word 8, None); Get (sda, reg, 8); ack0 ] };
          { name = l "Writing_data";
            body =
              [ Put (sda, rx_word 8, None); Get (sda, data, 8); ack0; Push (writes, Op (Or, Op (Shl, R reg, K 8), R data));
                Set (reg, Op (And, Op (Add, R reg, K 1), K 0xFF)); Goto (l "Writing_data") ] };
          { name = l "Idle"; body = [ Abort (`Port sda); Wait ([ (Fired started, Some (l "Start")) ], None) ] } ]
      in
      (* ---- controller ---- *)
      (* one SCL cycle from its fall at t: low t_low, released, the rise
         (stretched as long as the bus holds it low, at most stretch_max), the
         next fall due t_high after the rise *)
      (* after the fall at t: the release is on the pad at t + t_low, read
         from 3 cycles later (pad, synchroniser): wait to then, then for SCL
         read high (stretched while the bus holds it low) *)
      (* [check]: statements run half way through the low phase (their
         latency absorbed by the wait for the release) *)
      let released ?(low = t_low) ?check () =
        (match check with Some c -> [ Set (t, Op (Add, R t, K (low / 2))); Wait ([], Some (At_t t, None)) ] @ c @ [ Set (t, Op (Add, R t, K (low - (low / 2) + 3))) ] | None -> [ Set (t, Op (Add, R t, K (low + 3))) ])
        @ [ Wait ([], Some (At_t t, None)); Wait ([ (Level scl_high, None) ], Some (Within stretch_max, Some "c:stretch")) ]
      in
      (* t := the rise: the release's own read cycle when SCL rose then (a
         window's worth: the stamp is a few cycles later), else the stamp
         (stretched) *)
      let rise = [ Stamp sv; If (Op (Geu, Op (Sub, R sv, R t), K 20), [ Set (t, R sv) ], []) ] in
      let scl_cycle =
        [ Put (scl, Seg { level = `Low; len = K t_low }, Some t); Put (scl, Seg { level = `Released; len = K 0 }, None) ]
        @ released ()
        (* the next fall t_high after the rise: after the release's own
           read cycle (t) when SCL rose then (a window's worth: the stamp is
           the target's cycle, a few later), else after the stamp (stretched) *)
        @ rise @ [ Set (t, Op (Add, R t, K t_high)) ]
      in
      (* START (or Sr), SCL high: SDA low from idle (now + 3), SCL's fall
         t_hd_sta after it (from the stamp: at least that), the first word
         queued behind the low segment (t_hd_sta + 3 + t_hd_dat) starts
         about t_hd_dat after that fall *)
      let start_condition = [ Put (sda, Seg { level = `Low; len = K (t_hd_sta + 3 + t_hd_dat) }, None) ] in
      (* the stamp after the first word's Put (zero time apart: the same
         now), so the RTL's ops before the SCL fall's At count from it *)
      let start_stamp = [ Stamp t; Set (t, Op (Add, R t, K (t_hd_sta + 3 + 3))) ] in
      (* the code: straight-line pieces and loop blocks, in order *)
      let blocks = ref [] and cur = ref [] and cur_name = ref "c:go" in
      let emit l = cur := !cur @ l in
      let flush next = blocks := !blocks @ [ { name = !cur_name; body = !cur } ]; cur := []; cur_name := next in
      (* [k] SCL cycles: a loop block counting n *)
      let sites = ref 0 in
      let clk k =
        if k = 1 then emit scl_cycle
        else (
          incr sites;
          let l = Printf.sprintf "c:clk%d" !sites in
          emit [ Set (n, K k) ];
          flush l;
          emit (scl_cycle @ [ Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 0), [ Goto l ], []) ]);
          flush (l ^ "_"))
      in
      (* a byte we send, with arbitration: 8 cycles, the word read back
         (its tail lasts to the 8th fall + t_hd_dat), a loss goes to [lost];
         then the ACK slot (released) queued in that tail, and its cycle.
         Not queued before the 8 cycles: a Put on a full queue would block
         past the next SCL fall's At. The words are [last]: an item put
         after the change edge (the bus's SCL may fall before ours) starts
         from idle, SDA released t_hd_dat after the fall, no underrun *)
      (* last: nothing need follow (Sr, STOP: no underrun) *)
      let ack_slot = [ Put (sda, Word { v = K 0; n = K 1; drive = false; read = true; check = `No; rep = false; last = true; raw = false; alt = false }, None) ] in
      let byte_arb ?(after = []) v ~lost =
        emit ([ Put (sda, Word { v; n = K 8; drive = true; read = true; check = `Arb; rep = false; last = true; raw = false; alt = false }, None) ] @ after);
        clk 8;
        emit ([ Get (sda, w, 8); If (Ev (Flag sda), [ Goto lost ], []) ] @ ack_slot);
        clk 1;
        emit [ Get (sda, nack, 1); If (R nack, [ Goto "c:nack" ], []) ]
      in
      (* STOP, after a slot's rise: SDA low t_hd_dat after the fall (queued
         behind the slot's word), SCL released t_low after that, t_su_sto,
         SDA released; it must read high within t_rise *)
      (* SCL low stop_low: t_hd_dat (SDA's fall) + t_low and some of the
         old board model's op time (its stop measures 116 on the old
         interpreter; the e2e bus resolves the other side from it); SDA's
         release su_sto after the rise: t_su_sto and room for the ops from
         the rise to the Put (an At must be written 2 cycles ahead, else
         the port underruns after a segment); SDA's fall 8 after the ACK
         bit's hold (the old model's op time again) *)
      (* lost in a byte: the byte's closing fall (due at t, as the winner's)
         and SCL given up shortly after, as the old model's lost path *)
      let give_up = [ Put (scl, Seg { level = `Low; len = K t_hd_dat }, Some t); Put (scl, Seg { level = `Released; len = K 0 }, None) ] in
      let stop_low = t_hd_dat + t_low + 4 and su_sto = t_su_sto + 10 in
      let stop =
        [ Put (sda, Seg { level = `Released; len = K 8 }, None); Put (sda, Seg { level = `Low; len = K 0 }, None); Put (scl, Seg { level = `Low; len = K stop_low }, Some t); Put (scl, Seg { level = `Released; len = K 0 }, None) ]
        @ released ~low:stop_low ()
        @ rise
        (* from the rise, At-timed: SDA released su_sto after it, read
           high t_rise later (else another controller holds it: lost) *)
        @ [ Set (t, Op (Add, R t, K su_sto)); Put (sda, Seg { level = `Released; len = K 0 }, Some t); Set (t, Op (Add, R t, K (t_rise + 3))); Wait ([], Some (At_t t, None));
            If (Op (Eq, Pin sda, K 0), [ End (Some arb_lost) ], []) ]
      in
      emit [ Wait ([ (Level free, None) ], Some (Within (ms 1), Some "c:busy")) ];
      emit start_condition;
      emit [ Set (addr, R device) ];
      byte_arb ~after:start_stamp (Op (Shl, R addr, K 1)) ~lost:"c:addr_lost";
      emit [ Set (reg, R register) ];
      byte_arb (R reg) ~lost:"c:reg_lost";
      (* Sr: SCL's fall, low t_hd_dat + 1 + t_low (SDA released after the
         ACK; the old model's Sr low phase), released, t_su_sta, START *)
      let sr_low = t_hd_dat + 1 + t_low in
      emit [ Put (scl, Seg { level = `Low; len = K sr_low }, Some t); Put (scl, Seg { level = `Released; len = K 0 }, None) ];
      (* SDA must read high half way through the low phase (after the
         ACK's hold; held low by another controller: lost); read before the
         rise, so before any controller's own Sr START, and costing no time
         after the rise *)
      emit (released ~low:sr_low ~check:[ If (Op (Eq, Pin sda, K 0), [ End (Some arb_lost) ], []) ] () @ rise);
      (* from the rise, At-timed (no op latency): SDA's fall at t + 39
         (t_su_sta), SCL's fall t_hd_sta after it *)
      emit
        [ Set (t, Op (Add, R t, K (t_su_sta + 3))); Put (sda, Seg { level = `Low; len = K (t_hd_sta + 3 + t_hd_dat) }, Some t);
          Set (t, Op (Add, R t, K (t_hd_sta + 3))) ];
      byte_arb (Op (Or, Op (Shl, R addr, K 1), K 1)) ~lost:"c:addr_lost";
      emit [ Put (sda, Word { v = K 0; n = K 8; drive = false; read = true; check = `No; rep = false; last = true; raw = false; alt = false }, None) ];
      clk 8;
      emit [ Get (sda, value, 8); Put (sda, tx_word ~last:true (K 1) 1, None) ];
      clk 1;
      emit (stop @ [ End None ]);
      flush "";
      let read_register =
        { name = "c:init"; body = [ Config (sda, target_c); Config (scl, scl_c) ] }
        :: !blocks
        @ [ { name = "c:nack"; body = stop @ [ End (Some nack_err) ] };
            { name = "c:busy"; body = [ End (Some bus_busy) ] };
            { name = "c:stretch"; body = [ End (Some stretch_timeout) ] };
            { name = "c:reg_lost"; body = give_up @ [ Abort (`Port sda); End (Some arb_lost) ] };
            (* lost in an address byte: the rest of the winner's address was
               read into w (the word went on as a read, its tail waits for
               the winner's fall); serve it as a target, the ACK queued
               behind that tail *)
            { name = "c:addr_lost";
              body = give_up @ [ Set (addr, Op (Shr, R w, K 1)); Abort (`Cond stopped); Abort (`Cond started); On [ (Fired stopped, "l:Stop"); (Fired started, "l:Start") ]; Goto "l:Address_ack" ] };
            { name = "l:Lost"; body = [ End (Some arb_lost) ] } ]
        @ serve ~pre:"l:" ~on_stop:"Lost"
      in
      [ { tr_name = "read_register"; blocks = read_register };
        { tr_name = "target"; blocks = { name = "t:init"; body = [ Config (sda, target_c); Goto "t:Stop" ] } :: serve ~pre:"t:" ~on_stop:"Idle" } ])

let node () = node_of ~name:"i2c_node" fast

(* the same node at SMBus's class and clock-low limit (host names as
   i2c_node's; no bench of its own: the held-out SMBus set, W9) *)
let smbus_node () = node_of ~name:"smbus_node" smbus
