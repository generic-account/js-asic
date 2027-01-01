(* Family (e): t_paths.ml's and t_basic.ml's small path benches in the
   core (W7e), by their old process and host names; times in cycles, 20
   a bit on the period lines. *)
open Jscore
open Core
open Lib
open Lib_misc

let word ?(drive = false) ?(read = false) ?(check = `No) ?(rep = false) ?(last = false) v n = Word { v; n; drive; read; check; rep; last; raw = false; alt = false }
let p20 ?idle ?(msb = true) ?hunt ?read_from ?until () = coder ?idle ~msb ?hunt ?read_from ?until (rate (K 10) (K 10))

(* ---- receive ~hunt:0x7E ~within ~else_:[r := ones 8] [field r]: a
   hunting word (it then reads its 8 bits: r); not found within [within]
   bits read: its result is not there within + 8 bit times of its start *)
let hunter () =
  let rx = pin "rx" in
  proc "hunter" [ (rx, `In) ] (fun () ->
      let within = param "within" 8 and r = var "r" 8 and t = var "t" 16 in
      let got = chan ~to_host:true "got" in
      [ { tr_name = "hunt";
          blocks =
            [ { name = "go";
                body =
                  [ Config (rx, p20 ~hunt:true ());
                    If (Op (Eq, R within, K 0), [ Goto "none" ], []);
                    Stamp t; Put (rx, word ~read:true ~last:true (K 0x7E) (K 8), None);
                    (* the word's first read is 3 + 10 cycles after now; bit k's 20 later each *)
                    Set (t, Op (Add, R t, Op (Add, Op (Add, Op (Shl, R within, K 4), Op (Shl, R within, K 2)), K (13 + 140 + 10))));
                    Wait ([ (Result rx, None) ], Some (At_t t, Some "none"));
                    Get (rx, r, 8); Push (got, R r); End None ] };
              { name = "none"; body = [ Abort (`Port rx); Push (got, K 0xFF); End None ] } ] } ])

(* ---- receive lsb_rx [stream got ~until:(is stop high) ~count:n]: a
   repeating read word ended by its until (core.ml "until count": read
   as 9 bits, bit 0 is 1 for a whole word); a partial one is dropped *)
let until_reader () =
  let rx = pin "rx" and stop = pin "stop" in
  proc "until_reader" [ (rx, `In); (stop, `In) ] (fun () ->
      let n = result "n" 4 and w = var "w" 9 in
      let got = chan ~to_host:true "got" in
      let st = is_high stop in
      [ { tr_name = "until_read";
          blocks =
            [ { name = "go"; body = [ Config (rx, p20 ~msb:false ~until:st ()); Set (n, K 0); after_reset; Put (rx, word ~read:true ~rep:true ~last:true (K 0) (K 8), None) ] };
              { name = "next";
                body =
                  [ Wait ([ (Result rx, None); (Level st, Some "fin") ], None);
                    Get (rx, w, 9);
                    If (Ext (R w, 0, 1), [ Push (got, Ext (R w, 1, 8)); Set (n, Op (Add, R n, K 1)); Goto "next" ], []) ] };
              { name = "fin"; body = [ End None ] } ] } ])

(* ---- send [monitored ~else_:[fail Collision] [field b (~into:mrb)]]:
   a word checked against the line (Mon, read from rx); a difference is
   the port's flag. The word is read too: its result is its end *)
let mon ~name ~tr ~into () =
  let tx = pin "tx" and rx = pin "rx" in
  proc name [ (tx, `Out); (rx, `In) ] (fun () ->
      let b = param "b" 8 in
      let into = if into then result "mrb" 8 else var "mrb" 8 in
      [ { tr_name = tr;
          blocks =
            [ { name = "go";
                body =
                  [ Config (tx, p20 ~idle:High ~read_from:rx ()); Put (tx, word ~drive:true ~read:true ~check:`Mon ~last:true (R b) (K 8), None);
                    Wait ([ (Flag tx, Some "bad"); (Result tx, None) ], None);
                    Get (tx, into, 8); End None ] };
              { name = "bad"; body = [ Abort (`Port tx); End (Some 0) ] } ] } ])

let mon_sender = mon ~name:"mon_sender" ~tr:"mon_send" ~into:false
let mon_into_sender = mon ~name:"mon_into_sender" ~tr:"mon_into" ~into:true

(* ---- send lsb_tx [stream one_out]: one word of the FIFO *)
let one_streamer () =
  let tx = pin "tx" in
  proc "one_streamer" [ (tx, `Out) ] (fun () ->
      let x = var "x" 8 in
      let one_out = chan ~depth:4 ~to_host:false "one_out" in
      [ { tr_name = "stream_one";
          blocks = [ { name = "go"; body = [ Config (tx, p20 ~idle:High ~msb:false ()); Pop (one_out, x); Put (tx, tx_word ~last:true (R x) 8, None); End None ] } ] } ])

(* ---- a send (one 400-cycle bit, read at 399), then on another pin: the
   send's end is its read-back (Get) *)
let a_line = coder ~idle:Low (rate (K 399) (K 1))

let after_sender () =
  let aout = pin "aout" and bin = pin "bin" in
  proc "after_sender" [ (aout, `Out); (bin, `In) ] (fun () ->
      let r = var "r" 8 and x = var "x" 1 in
      let got = chan ~to_host:true "got" in
      [ { tr_name = "after_send";
          blocks =
            [ { name = "go";
                body =
                  [ Config (aout, a_line); Config (bin, p20 ~msb:false ());
                    Put (aout, word ~drive:true ~read:true ~last:true (K 1) (K 1), None); Get (aout, x, 1);
                    Put (bin, rx_word ~last:true 8, None); Get (bin, r, 8); Push (got, R r); End None ] } ] } ])

let wait_afterer () =
  let aout = pin "aout" and bin = pin "bin" in
  proc "wait_afterer" [ (aout, `Out); (bin, `In) ] (fun () ->
      let x = var "x" 1 in
      let up = rises bin in
      [ { tr_name = "wait_after";
          blocks =
            [ { name = "go"; body = [ Config (aout, a_line); after_reset ] };
              { name = "loop"; body = wait_edge up @ [ Put (aout, word ~drive:true ~read:true ~last:true (K 1) (K 1), None); Get (aout, x, 1); Goto "loop" ] } ] } ])

(* push_pull (two instances' inouts on one uio pin) is not ported: on
   the RTL a pin is one port, one item queue, so two instances' segments
   on it run one after the other (pp_b's low at 163, not 53), while
   Core_interp gives each instance a port of its own. The core has no
   statement for a second driver of a pin. *)

(* ---- send slow_spi [field b ~into:rb] (W10a): a send's read-back on
   our clock, SPI mode 0, 40-cycle phases, CS by segments *)
let spi_exchanger () =
  let s_sck = pin "s_sck" and s_mosi = pin "s_mosi" and s_miso = pin "s_miso" and s_cs = pin "s_cs" in
  proc "spi_exchanger" [ (s_sck, `Out); (s_mosi, `Out); (s_miso, `In); (s_cs, `Io) ] (fun () ->
      let b = param "b" 8 and rb = result "rb" 8 in
      let spi = Lib_clocked.line ~rx:s_miso ~stretch:None ~sample:Rise ~t_low:(K 40) ~t_high:(K 40) s_sck in
      [ { tr_name = "exchange";
          blocks =
            [ { name = "go";
                body =
                  [ Config (s_mosi, spi); Config (s_cs, Lib_clocked.seg_pin ()); Lib_clocked.set_level s_cs `Low; delay 10;
                    Put (s_mosi, Lib_clocked.xfer_word ~last:true (R b) 8, None); Get (s_mosi, rb, 8);
                    (* the last read is at the last bit's rise: its high phase, then the hold *)
                    delay (40 + 10); Lib_clocked.set_level s_cs `Released; delay 10; End None ] } ] } ])

(* ---- (W10a) a receive continuing a send on our clock, rx on an input
   pin: the command 0110 (4 bits, LSB first), then 8 bits read *)
let oc_master () =
  let ck = pin "ck" and dout = pin "dout" and din = pin "din" in
  proc "oc_master" [ (ck, `Out); (dout, `Out); (din, `In) ] (fun () ->
      let rv = var "rv" 8 in
      let got = chan ~to_host:true "got" in
      let oc = Lib_clocked.line ~msb:false ~rx:din ~stretch:None ~sample:Rise ~t_low:(K 20) ~t_high:(K 20) ck in
      [ { tr_name = "cmd_answer";
          blocks =
            [ { name = "go";
                body =
                  [ Config (dout, oc); Put (dout, tx_word (K 0b0110) 4, None); Put (dout, Lib_clocked.xfer_word ~last:true (K 0xFF) 8, None);
                    Get (dout, rv, 8); Push (got, R rv); End None ] } ] } ])

(* ---- protos.ml Watcher: machine Idle ~on:[(is a high, A); (is b high,
   B)]: the old ~on acts as its condition becomes true (the entry's rise:
   Fired), in every state, the first listed winning a cycle with both:
   one On entry for the rise of either (an armed entry left would fire
   at once in the other's handler), which then picks; each handler clears
   all three and re-arms. Idle's wait for c high is c's
   level held 3 cycles (seen after a rise of a or b in the same cycle:
   the ~on wins, as the old machine's) *)
let watcher () =
  let a = pin "a" and b = pin "b" and c = pin "c" and o = pin "o" in
  proc "watcher" [ (a, `In); (b, `In); (c, `In); (o, `Out) ] (fun () ->
      let log = chan ~to_host:true "log" in
      let ah = is_high a and bh = is_high b and ch = entry (Spin c) ~mode:(Held 2) (fun a _ _ _ -> a) in
      let ab = entry ~b:(Spin b) (Spin a) (fun a a' b b' -> (a && not a') || (b && not b')) in
      let arm = [ Abort (`Cond ah); Abort (`Cond bh); Abort (`Cond ab); On [ (Fired ab, "AB") ] ] in
      let entry n = Push (log, K n) in
      let seg l n = Put (o, Seg { level = l; len = K n }, None) in
      [ { tr_name = "watch";
          blocks =
            [ { name = "start"; body = [ Config (o, coder ~idle:Low (rate (K 1) (K 1))); after_reset ] @ arm };
              { name = "Idle"; body = [ Wait ([ (Level ch, None) ], Some (Within 3000, Some "Tmo")); entry 1; delay 20; Goto "Idle" ] };
              { name = "Tmo"; body = [ entry 15; Goto "Idle" ] };
              { name = "AB"; body = [ If (Ev (Fired ah), [ Goto "A" ], [ Goto "B" ]) ] };
              { name = "A"; body = arm @ [ entry 2; seg `High 51; seg `Low 0; delay 101; Goto "Idle" ] };
              { name = "B"; body = arm @ [ entry 3; Abort (`Port o); seg `Low 0; delay 30; Goto "Idle" ] } ] } ])

(* ---- Seg Follow (W5e 6, t_paths follow): once fi is low, fo follows
   it 300 cycles, is low 50, follows 200, then low (a 1-cycle following
   segment would hold fi's last level: Core_interp). Two entries: the
   wait's and the follow's (chip entry 3, null ones padding below) *)
let follower () =
  let fo = pin "fo" and fi = pin "fi" in
  proc "follower" [ (fo, `Out); (fi, `In) ] (fun () ->
      let c = is_high fi in
      let seg l n = Put (fo, Seg { level = l; len = K n }, None) in
      [ { tr_name = "follow";
          blocks = [ { name = "go"; body = [ Config (fo, coder ~idle:Low (rate (K 1) (K 1))); Wait ([ (Level (is_low fi), None) ], None); seg (`Follow c) 300; seg `Low 50; seg (`Follow c) 200; seg `Low 0; End None ] } ] } ])

(* ---- lanes [d1; d0], 2 bits a bit time: a port a lane (the core's
   lanes are 3 more pins: 4 bits a cell). d1's port clocks k (Clock_out,
   mode 0, 6 + 6); d0's runs at the same rate from the same exact start
   (At: the lanes in lockstep); the receiver's lanes each a port clocked
   by ki. d1 carries bits 7 5 3 1, d0 bits 6 4 2 0 (MSB first) *)
let odd v = List.fold_left (fun a k -> Op (Or, a, Op (Shl, Ext (v, (2 * k) + 1, 1), K k))) (K 0) [ 0; 1; 2; 3 ]
let even v = List.fold_left (fun a k -> Op (Or, a, Op (Shl, Ext (v, 2 * k, 1), K k))) (K 0) [ 0; 1; 2; 3 ]
(* r := the bits of hi and lo interleaved, a step a bit (2 temps an expression) *)
let weave r hi lo =
  Set (r, K 0) :: List.concat_map (fun k -> [ Set (r, Op (Or, R r, Op (Shl, Ext (hi, k, 1), K ((2 * k) + 1)))); Set (r, Op (Or, R r, Op (Shl, Ext (lo, k, 1), K (2 * k)))) ]) [ 0; 1; 2; 3 ]

let l_sender () =
  let k = pin "k" and d1 = pin "d1" and d0 = pin "d0" in
  proc "l_sender" [ (k, `Out); (d1, `Out); (d0, `Out) ] (fun () ->
      let b = param "b" 8 and x = var "x" 4 and y = var "y" 4 and t = var "t" 16 in
      [ { tr_name = "l_send";
          blocks =
            [ { name = "go";
                body =
                  [ Config (d1, coder ~idle:High ~msb:true (Clock_out { clock = k; a = K 6; b = K 6; cpol = false; cpha = false; od_clock = false; stretch = None }));
                    Config (d0, coder ~idle:High ~msb:true (rate (K 6) (K 6)));
                    (* hold 20, then both lanes from one exact start (At) *)
                    Set (x, odd (R b)); Set (y, even (R b)); Stamp t; Set (t, Op (Add, R t, K 41));
                    Put (d1, word ~drive:true ~read:true ~last:true (R x) (K 4), Some t);
                    Put (d0, tx_word ~last:true (R y) 4, Some t); Get (d1, x, 4); End None ] } ] } ])

let l_receiver () =
  let ki = pin "ki" and e1 = pin "e1" and e0 = pin "e0" in
  proc "l_receiver" [ (ki, `In); (e1, `In); (e0, `In) ] (fun () ->
      let r = var "r" 8 and x = var "x" 4 and y = var "y" 4 in
      let got = chan ~to_host:true "got" in
      let ck = coder ~msb:true (Clock_in { clock = ki; sample = Rise; hold = 0 }) in
      [ { tr_name = "l_receive";
          blocks =
            [ { name = "go";
                body =
                  [ Config (e1, ck); Config (e0, ck); Put (e1, rx_word ~last:true 4, None); Put (e0, rx_word ~last:true 4, None);
                    Get (e1, x, 4); Get (e0, y, 4) ] @ weave r (R x) (R y) @ [ Push (got, R r); End None ] } ] } ])

(* ---- t_lower.ml's until_odd (TV F): eth_rx's ~until stream on a
   Manchester line (20 cycles a bit), an odd byte count. The core form as
   eth10's receiver: a hunting first byte (the SFD's end, eth_rx), a
   repeating byte read behind it, ended by the carrier lost (no edge for
   2 bits, a held entry): a whole byte not taken yet, then the count.
   The old ~until stream's odd tail (fit.md until_odd: a packed pair's
   half lost) is the byte the End block takes. The old CRC (eok) was
   never given to the host: not here *)
let eth_reader () =
  let erd = pin "erd" in
  proc "eth_reader" [ (erd, `In) ] (fun () ->
      let elen = var "elen" 16 and v = var "v" 8 in
      let ebytes = chan ~to_host:true "ebytes" and elog = chan ~to_host:true ~depth:4 "elog" in
      let lost = entry (Spin erd) ~mode:(Held 39) (fun a a' _ _ -> a = a') in
      let line = coder ~resync:Both ~code:Linecoder.eth_rx (rate (K 5) (K 5)) in
      let byte = [ Push (ebytes, R v); Set (elen, Op (Add, R elen, K 1)) ] in
      [ { tr_name = "eth_like";
          blocks =
            [ { name = "Start"; body = [ Config (erd, line); Set (elen, K 0); Put (erd, rx_word 8, None); Put (erd, rx_word ~rep:true 8, None); Wait ([ (Result erd, None) ], None); Get (erd, v, 8) ] @ byte };
              { name = "Bytes"; body = [ Wait ([ (Result erd, None); (Level lost, Some "Fin") ], None); Get (erd, v, 8) ] @ byte @ [ Goto "Bytes" ] };
              { name = "Fin"; body = [ If (Ev (Result erd), Get (erd, v, 8) :: byte, []); Abort (`Port erd); Push (elog, R elen); End None ] } ] } ])

(* the registry's entries (registry.ml): old name, core version, min periods *)
let all =
  [ ("hunter", hunter, []); ("until_reader", until_reader, []); ("mon_sender", mon_sender, []); ("mon_into_sender", mon_into_sender, []);
    ("one_streamer", one_streamer, []); ("after_sender", after_sender, []); ("wait_afterer", wait_afterer, []);
    ("watcher", watcher, []); ("follower", follower, []); ("l_sender", l_sender, []); ("l_receiver", l_receiver, [ ("ki", 12) ]);
    ("spi_exchanger", spi_exchanger, []); ("oc_master", oc_master, []); ("eth_reader", eth_reader, []) ]
