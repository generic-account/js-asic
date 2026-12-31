(* Held-out set 1: PS/2 keyboard device and host (docs/studies/heldout-1-
   src/ps2kbd.ml; ps2kbd_core.ml: each on its own pins, tied) in the core.
   Host names: device FIFOs keys commands, pins kclk kdata, transaction
   keyboard; host FIFOs host_cmds scan_codes (10 bits), pins hclk hdata,
   transaction host. 30 us clock halves (1800 cycles).

   Device: the F11 composition of dsl/core/boards/ps2.ml (the fanout
   device), with this one's times and answers: CLK its own port of
   segments, DATA a Clock_in port on CLK's net (to the host changed 10 us
   after our rise, read at the fall; from the host read at the rise,
   changed 5 us after the fall); the start bit DATA low At t_setup before
   the first fall; the ACK DATA low for one clock; the host's inhibit
   (CLK low 50 us, a held entry) an On: both ports cut, the byte sent
   again. Answers FA, EE (echo), FE (a bad byte).
   Host: DATA Clock_in on the device's CLK: a byte read at the falls
   (start, data, parity, stop: one 11-bit word); a command: CLK low
   110 us, DATA low, CLK released, the byte changed after each fall and
   read by the device at the rise, the ACK read; no ACK within 15 ms (a
   deadline on the ACK's result) is Fail 1, a NACK Fail 0. (The chip's 8
   entries, 4 with a counter or a net, are the budget: two Clock_in nets
   and the device's two held entries.) *)
open Jscore
open Core
open Lib

let half = 1800 and t_hold_tx = 600 and t_hold_rx = 300 and t_setup = 300

let keyboard_device () =
  let clk = pin "kclk" and data = pin "kdata" in
  proc "keyboard_device" [ (clk, `Od); (data, `Od) ] (fun () ->
      let keys = chan ~to_host:false "keys" and commands = chan ~to_host:true "commands" in
      let out = var "out" 8 and pending = var "pending" 1 and cmd = var "cmd" 8 and w = var "w" 9 and b = var "b" 1 and t = var "t" 16 and n = var "n" 4 in
      let rts = levels2 clk data (fun c d -> c && not d) in
      let bus_idle = entry ~b:(Spin data) (Spin clk) ~mode:(Held 2999) (fun c _ d _ -> c && d) in
      let inhibited = entry (Spin clk) ~mode:(Held 2999) (fun c _ _ _ -> not c) in
      let to_host = coder ~od:true (Clock_in { clock = clk; sample = Fall; hold = t_hold_tx }) in
      let from_host = coder ~od:true (Clock_in { clock = clk; sample = Rise; hold = t_hold_rx }) in
      let clk_c = coder ~od:true (rate (K half) (K half)) in
      let low len = Seg { level = `Low; len = K len } and rel len = Seg { level = `Released; len = K len } in
      let clock_cycle l = { name = l; body = [ Put (clk, low half, None); Put (clk, rel half, None); Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 0), [ Goto l ], []) ] } in
      (* start 0 (the segments), 8 data LSB first, odd parity, stop 1 *)
      let frame = Op (Or, R out, Op (Or, Op (Shl, Op (Xor, Par (R out), K 1), K 8), K 0x200)) in
      [ { tr_name = "keyboard";
          blocks =
            [ { name = "init"; body = [ Config (data, to_host); Config (clk, clk_c); Set (pending, K 0) ] };
              { name = "Idle";
                body =
                  [ Abort (`Cond inhibited); On [ (Fired inhibited, "Inhibit") ];
                    If (R pending, [ Goto "To_send" ], []);
                    Wait ([ (Level rts, Some "Request"); (Data keys, Some "Key") ], None) ] };
              { name = "Key"; body = [ Pop (keys, out); Set (pending, K 1) ] };
              (* CLK and DATA high 50 us before a byte; the host's request first *)
              { name = "To_send"; body = [ Wait ([ (Level rts, Some "Request"); (Level bus_idle, Some "Sending") ], None) ] };
              { name = "Sending";
                body =
                  [ Stamp t; Set (t, Op (Add, R t, K 64)); Put (data, low (t_setup + half + t_hold_tx + 3), Some t);
                    Set (t, Op (Add, R t, K t_setup)); Put (clk, low half, Some t); Put (clk, rel half, None);
                    Put (data, tx_word ~last:true frame 10, None); Set (n, K 9) ] };
              clock_cycle "Send_clk";
              { name = "Send_end"; body = [ Put (clk, low half, None); Put (clk, rel 0, None); Config (data, to_host); Set (pending, K 0); Goto "Idle" ] };
              (* the host's request: 10 us, then our clock; 8 data, parity, stop read at the rises *)
              { name = "Request";
                body = [ Stamp t; Config (data, from_host); Set (t, Op (Add, R t, K 600)); Put (clk, low half, Some t); Put (data, rx_word 9, None); Put (data, rx_word 1, None); Put (clk, rel half, None); Set (n, K 8) ] };
              clock_cycle "Req_clk";
              (* the stop's read, then the ACK: DATA low from 5 us after the
                 11th fall for one clock *)
              { name = "Req_end";
                body =
                  [ Put (clk, low half, None); Get (data, w, 9); Put (clk, rel half, None); Put (data, low (half + 600), None); Put (clk, low half, None); Get (data, b, 1);
                    Put (clk, rel 0, None); Put (data, rel 0, None);
                    Set (cmd, Ext (R w, 0, 8));
                    delay (2 * half + 1200); Abort (`Port data); Config (data, to_host);
                    Push (commands, R cmd);
                    If (Op (And, Par (R w), R b), [ If (Op (Eq, R cmd, K 0xEE), [ Set (out, K 0xEE) ], [ Set (out, K 0xFA) ]) ], [ Set (out, K 0xFE) ]);
                    Set (pending, K 1); Goto "Idle" ] };
              { name = "Inhibit"; body = [ Abort (`Port clk); Abort (`Port data); Put (clk, rel 0, None); Config (data, to_host); Goto "Idle" ] } ] } ])

let ps2_host () =
  let clk = pin "hclk" and data = pin "hdata" in
  proc "ps2_host" [ (clk, `Od); (data, `Od) ] (fun () ->
      let cmds = chan ~to_host:false "host_cmds" and codes = chan ~to_host:true "scan_codes" in
      let c = var "hcmd" 8 and w = var "w" 11 and a = var "acked" 1 in
      let data_low = is_low data and fall = falls clk in
      let from_dev = coder ~od:true (Clock_in { clock = clk; sample = Fall; hold = 0 }) in
      let to_dev = coder ~od:true (Clock_in { clock = clk; sample = Rise; hold = t_hold_rx }) in
      let seg = Lib_od.seg_coder () in
      [ { tr_name = "host";
          blocks =
            [ { name = "init"; body = [ Config (clk, seg); Config (data, from_dev) ] };
              { name = "Listen"; body = [ Wait ([ (Level data_low, Some "Byte"); (Data cmds, Some "Command") ], None) ] };
              { name = "Byte";
                body =
                  [ Put (data, rx_word 11, None); Get (data, w, 11);
                    If (Ext (R w, 0, 1), [ Goto "Listen" ], []);
                    (* ok (odd parity), stop, the byte *)
                    Push (codes, Op (Or, Op (Shl, Op (Xor, Par (Ext (R w, 1, 9)), K 0), K 9), Op (Or, Op (Shl, Ext (R w, 10, 1), K 8), Ext (R w, 1, 8))));
                    Goto "Listen" ] };
              { name = "Command";
                body =
                  [ Pop (cmds, c); Config (data, to_dev);
                    (* request to send: CLK low 110 us, DATA low (the start bit),
                       5 us, CLK released; the byte, its odd parity and the stop
                       (released) from the device's first fall (a Clock_in word
                       put between edges shows its first bit at once), changed
                       5 us after each fall; then the ACK read *)
                    Put (clk, Seg { level = `Low; len = K 6600 }, None); Put (clk, Seg { level = `Low; len = K 300 }, None); delay 6600;
                    Put (data, Seg { level = `Low; len = K 0 }, None); Put (clk, Seg { level = `Released; len = K 0 }, None) ]
                  @ wait_edge fall
                  @ [ Put (data, tx_word (Op (Or, R c, Op (Or, Op (Shl, Op (Xor, Par (R c), K 1), K 8), K 0x200))) 10, None);
                    Put (data, rx_word ~last:true 1, None);
                    Wait ([ (Result data, None) ], within 900_000 "Timeout"); Get (data, a, 1);
                    If (R a, [ End (Some 0) ], []);
                    (* the port to the device's direction (a Clock_in port is busy
                       to its next change edge: aborted first), once the ACK is over *)
                    Abort (`Port data); Config (data, from_dev); delay 900;
                    (* the device's answer within 20 ms *)
                    Wait ([ (Level data_low, Some "Byte") ], within 1_200_000 "Listen") ] };
              { name = "Timeout"; body = [ Abort (`Port data); Abort (`Port clk); End (Some 1) ] } ] } ])

let all = [ ("keyboard_device", keyboard_device, []); ("ps2_host", ps2_host, []) ]
