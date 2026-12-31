(* Held-out set 1: Nintendo joybus, console and controller
   (docs/studies/heldout-1-src/joybus.ml, its notes; joybus_core.ml: each
   node its own pin, tied on the board) in the core. Host names: console
   params command (24 bits) command_bytes reply_bytes, FIFO reply, pin
   data, transaction poll; controller param gamecube, FIFO pad_state (64
   bits: 4 words, low first), pin pad, transaction controller.

   One open-drain port a node under the joybus code (Linecoder.joybus: a
   bit is 4 cells of 1 us, 0 = low 3 + high 1, 1 = low 1 + high 3), MSB
   first; read words start at a fall (start_on); the console's reply is
   also re-timed at every fall (resync: each bit starts with one), its
   command sent with no resync (a Config between, after a delay past the
   stop bit's constant cells; the controller has no resync at all). Two
   places where the RTL and Port_spec differ (heldout-5-src/set1.md): the
   re-timing of a node's own sent bits by the bus's falls, and when a
   word with constant cells after its last bit leaves the port idle (a
   Config or an At right after its result).
   Console: the command bytes and its stop bit (a 1; read too: its result
   is the cell's end), then the reply's bytes as read words two ahead (the
   first starts at the controller's first fall, one more dropped); no answer: the line high
   40 us (a held entry, an On) is Fail 0. The reply's stop bit (2 us low)
   is not read, as the old one.
   Controller: the command byte and the next bit queued behind it (the
   stop, or the GC poll's first argument bit; then 16 more), the answer
   3 us after the stop cell's end, its stop bit 2 us low (segments);
   an unknown command: wait for the line quiet 20 us. *)
open Jscore
open Core
open Lib

let code ?start_on ?resync () = coder ~od:true ~msb:true ~code:Linecoder.joybus ?start_on ?resync (rate (K 30) (K 30))

let console () =
  let data = pin "data" in
  proc "console" [ (data, `Od) ] (fun () ->
      let cmd = param "command" 16 and cmd1 = param (Host.name "command" 1) 8 and nc = param "command_bytes" 2 and nr = param "reply_bytes" 4 in
      let reply = chan ~to_host:true ~depth:8 "reply" in
      let x = var "x" 8 and n = var "n" 4 in
      let silent = stable_for (is_high data) 2400 in
      let rd () = Put (data, rx_word 8, None) in
      [ { tr_name = "poll";
          blocks =
            [ { name = "go";
                body =
                  [ If (Op (Or, Op (Eq, R nc, K 0), Op (Eq, R nr, K 0)), [ End (Some 1) ], []);
                    Config (data, code ());
                    Put (data, tx_word (Ext (R cmd1, 0, 8)) 8, None);
                    If (Op (Ltu, K 1, R nc), [ Put (data, tx_word (Ext (R cmd, 8, 8)) 8, None) ], []);
                    If (Op (Ltu, K 2, R nc), [ Put (data, tx_word (Ext (R cmd, 0, 8)) 8, None) ], []);
                    Put (data, Lib_clocked.xfer_word ~last:true (K 1) 1, None); Get (data, x, 1);
                    Abort (`Cond silent); On [ (Fired silent, "silent") ];
                    delay 150; Config (data, code ~start_on:Fall ~resync:Fall ()); Set (n, R nr); rd (); rd () ] };
              (* two read words ahead, back to back from the first fall; the
                 one past the last byte dropped *)
              { name = "byte"; body = [ Get (data, x, 8); Push (reply, R x); Set (n, Op (Sub, R n, K 1)); If (Op (Eq, R n, K 0), [ Abort (`Port data); On []; End None ], []); rd (); Goto "byte" ] };
              { name = "silent"; body = [ Abort (`Port data); End (Some 0) ] } ] } ])

let pad_device () =
  let pad = pin "pad" in
  proc "pad_device" [ (pad, `Od) ] (fun () ->
      let gc = param "gamecube" 1 and st = chan ~to_host:false "pad_state" in
      let s = Array.init 4 (fun i -> var (Printf.sprintf "s%d" i) 16) in
      let c = var "cmd" 8 and x = var "x" 16 and t = var "t" 16 in
      let quiet = stable_for (is_high pad) 1200 in
      let rd ?last n = Put (pad, rx_word ?last n, None) in
      (* the answer At 300 cycles after the stop bit's result (its data cell,
         a cell into the bit: 3 us after the cell's end), then our stop bit;
         the At once the stop's word is over (its constant cells: an At on
         a busy port is late on the RTL) *)
      let answer words =
        [ delay 160; Stamp t; Set (t, Op (Add, R t, K 140)) ]
        @ List.mapi (fun i (v, k) -> Put (pad, tx_word v k, if i = 0 then Some t else None)) words
        @ [ Put (pad, Seg { level = `Low; len = K 120 }, None); Put (pad, Seg { level = `Released; len = K 0 }, None); Goto "Command" ]
      in
      [ { tr_name = "controller";
          blocks =
            [ { name = "init"; body = [ Config (pad, code ~start_on:Fall ()) ] };
              { name = "Command";
                body =
                  [ If (Ev (Data st), List.map (fun r -> Pop (st, r)) (Array.to_list s), []);
                    rd 8; rd ~last:true 1; Get (pad, c, 8);
                    If (Op (Or, Op (Eq, R c, K 0x00), Op (Eq, R c, K 0xFF)), [ Goto "Info" ], []);
                    If (Op (And, Op (Eq, R c, K 0x01), Op (Xor, R gc, K 1)), [ Goto "Buttons" ], []);
                    If (Op (And, Op (Eq, R c, K 0x40), R gc), [ rd ~last:true 16; Get (pad, x, 1); Goto "Gc_poll" ], []);
                    Abort (`Port pad); Wait ([ (Level quiet, Some "Command") ], None) ] };
              { name = "Info"; body = Get (pad, x, 1) :: answer [ (Op (Add, Op (Shl, R gc, K 10), K 0x0500), 16); (K 0, 8) ] };
              { name = "Buttons"; body = Get (pad, x, 1) :: answer [ (R s.(3), 16); (R s.(2), 16) ] };
              { name = "Gc_poll"; body = Get (pad, x, 16) :: answer [ (R s.(3), 16); (R s.(2), 16); (R s.(1), 16); (R s.(0), 16) ] } ] } ])

let all = [ ("console", console, []); ("pad_device", pad_device, []) ]
