(* dsl/fanout/ps2.ml (PS/2 keyboard, the device side) in the core. Host
   names: FIFOs keys (from the host), commands (to the host), pins clk
   data (open drain), transaction serve. Times in cycles at 60 MHz: CLK
   low 40 us (2400), high 2403 (the old board's: 40 us from reading
   high), DATA t_hold 20 us (1200) after our rise to the PC, 5 us (300)
   after our fall from it; idle 50 us before a frame, an inhibit is CLK
   low 60 us.

   F11 composition (docs/arch.md section 4), as i2c.ml: CLK is its own
   port, our clock its segments (low, released), queued one behind the
   other from one At-timed first fall, so every edge is exact; DATA is a
   Clock_in port clocked by CLK's net: to the PC sampled on the fall and
   changed t_hold after the rise, from the PC sampled on the rise (a
   Config switches them). The frame's start bit, before any rise of
   ours, is DATA low by At-timed segments (CLK is high, at rest), the
   word queued behind them; the ACK is DATA low by At-timed segments
   t_hold after the last fall, to t_hold after where the next fall would
   be. The PC's inhibit (CLK held low 60 us) is a held cond entry, its
   rise an ~on to [Inhibit]: both ports cut, CLK and DATA released, the
   byte (still pending) sent again once the bus is idle. *)
open Jscore
open Core
open Lib

let t_low = 2400 and t_high = 2403 and t_hold_tx = 1200 and t_hold_rx = 300
(* to the PC: the first fall [first_fall] after the bus is seen idle,
   the start bit t_setup (5 us) before it (the old board's first fall and
   its start bit there) *)
let first_fall = 1213 and t_setup = 300

let keyboard_device () =
  let clk = pin "clk" and data = pin "data" in
  proc "keyboard_device" [ (clk, `Od); (data, `Od) ] (fun () ->
      let keys = chan ~to_host:false "keys" and commands = chan ~to_host:true "commands" in
      let key = var "key" 8 and pending = var "pending" 1 and answer = var "answer" 8 and answering = var "answering" 1 in
      let out = var "out" 8 and last = var "last" 8 and cmd = var "cmd" 8 and parity_ok = var "parity_ok" 1 in
      let w = var "w" 9 and b = var "b" 1 and t = var "t" 16 and n = var "n" 4 and late = var "late" 1 in
      let request_to_send = levels2 clk data (fun c d -> c && not d) in
      let bus_idle = entry ~b:(Spin data) (Spin clk) ~mode:(Held 2999) (fun c _ d _ -> c && d) in
      let inhibited = entry (Spin clk) ~mode:(Held 3599) (fun c _ _ _ -> not c) in
      let data_high = is_high data and data_low = is_low data in
      let to_pc = coder ~od:true (Clock_in { clock = clk; sample = Fall; hold = t_hold_tx }) in
      let from_pc = coder ~od:true (Clock_in { clock = clk; sample = Rise; hold = t_hold_rx }) in
      let clk_c = coder ~od:true (rate (K t_low) (K t_high)) in
      let low len = Seg { level = `Low; len = K len } and rel len = Seg { level = `Released; len = K len } in
      let clock_cycle l = { name = l; body = [ Put (clk, low t_low, None); Put (clk, rel t_high, None); Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 0), [ Goto l ], []) ] } in
      let reply x = [ Set (answer, K x); Set (answering, K 1); Goto "Idle" ] in
      (* start 0 (the segments), 8 data LSB first, odd parity, stop 1 *)
      let frame = Op (Or, R out, Op (Or, Op (Shl, Op (Xor, Par (R out), K 1), K 8), K 0x200)) in
      [ { tr_name = "serve";
          blocks =
            [ { name = "init"; body = [ Config (data, to_pc); Config (clk, clk_c); Set (pending, K 0); Set (answering, K 0); Set (last, K 0) ] };
              { name = "Idle";
                body =
                  [ Abort (`Cond inhibited); On [ (Fired inhibited, "Inhibit") ];
                    If (Op (Or, R pending, R answering), [ Goto "To_send" ], []);
                    Wait ([ (Level request_to_send, Some "Request"); (Data keys, Some "Key") ], None) ] };
              { name = "Key"; body = [ Pop (keys, key); Set (pending, K 1) ] };
              (* CLK and DATA high 50 us before a byte; the PC's request first *)
              { name = "To_send"; body = [ Wait ([ (Level request_to_send, Some "Request"); (Level bus_idle, Some "Sending") ], None) ] };
              (* the start bit (DATA low to t_hold after the first rise),
                 the first fall t_setup after it *)
              { name = "Sending";
                body =
                  [ If (R answering, [ Set (out, R answer) ], [ Set (out, R key) ]);
                    Stamp t; Set (t, Op (Add, R t, K (first_fall - t_setup))); Put (data, low (t_setup + t_low + t_hold_tx + 3), Some t);
                    Set (t, Op (Add, R t, K t_setup)); Put (clk, low t_low, Some t); Put (clk, rel t_high, None);
                    Put (data, tx_word ~last:true frame 10, None); Set (n, K 9) ] };
              clock_cycle "Send_clk";
              (* the 11th fall: the byte is through *)
              { name = "Send_end";
                body = [ Put (clk, low t_low, None); Put (clk, rel 0, None); Config (data, to_pc) (* the stop bit out: DATA high (a low parity bit with CLK high would read as a request) *); If (R answering, [ Set (answering, K 0) ], [ Set (pending, K 0) ]); Set (last, R out); Goto "Idle" ] };
              (* the PC's request: 20 us, then 11 clocks; 8 data and
                 parity read, then the stop *)
              { name = "Request";
                body =
                  [ Stamp t; Config (data, from_pc); Set (t, Op (Add, R t, K t_hold_tx)); Put (clk, low t_low, Some t); Put (data, rx_word 9, None); Put (data, rx_word 1, None);
                    Put (clk, rel t_high, None); Set (n, K 8) ] };
              clock_cycle "Req_clk";
              (* the ACK's first segment queued behind the stop's read: it
                 starts at the change edge after it, t_hold after the 11th
                 fall *)
              { name = "Req_end";
                body =
                  [ Put (clk, low t_low, None); Get (data, w, 9); Put (clk, rel t_high, None); Put (data, low t_high, None); Put (clk, low t_low, None); Get (data, b, 1);
                    Set (cmd, Ext (R w, 0, 8)); Set (parity_ok, Par (R w)); Set (late, K 0);
                    If (R b, [ Goto "Ack" ], [ Abort (`Port data); Config (data, from_pc) ]) ] };
              (* DATA still low at the stop bit: clock on until it is released *)
              { name = "Late";
                body =
                  [ Put (data, rx_word 1, None); Put (data, low t_high, None); Put (clk, rel t_high, None); Put (clk, low t_low, None); Get (data, b, 1); Set (late, K 1);
                    If (Op (Eq, R b, K 0), [ Abort (`Port data); Config (data, from_pc); Goto "Late" ], []) ] };
              (* the ACK: DATA low from t_hold after the last fall to t_hold
                 after where the next would be; our clock rests *)
              { name = "Ack";
                body =
                  [ Put (clk, rel 0, None);
                    (* the ACK running (seen low): its second part and the
                       release queued behind it (a segment long enough to be
                       cut once seen) *)
                    Wait ([ (Level data_low, None) ], None); Put (data, low t_low, None); Put (data, rel 100, None);
                    (* the release seen (else, CLK high, it is a request); then
                       the port back to the PC's direction *)
                    Wait ([ (Level data_high, None) ], None); Abort (`Port data); Config (data, to_pc);
                    If (R late, reply 0xFE, []); If (Op (Eq, R parity_ok, K 0), reply 0xFE, []); Push (commands, R cmd);
                    If (Op (Eq, R cmd, K 0xFE), [ Set (answer, R last); Set (answering, K 1); Goto "Idle" ], []);
                    If (Op (Eq, R cmd, K 0xEE), reply 0xEE, []) ]
                  @ reply 0xFA };
              { name = "Inhibit"; body = [ Abort (`Port clk); Abort (`Port data); Put (clk, rel 0, None); Config (data, to_pc); Goto "Idle" ] } ] } ])
