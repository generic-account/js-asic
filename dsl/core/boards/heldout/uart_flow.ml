(* Held-out set 3: a UART with RTS/CTS auto flow control (16550D / 16750)
   (docs/studies/heldout-3-src/uart_flow.ml, its spec notes) in the core.
   Host names: uart_tx FIFO tx_bytes, pins txd cts_n, transaction
   transmit; uart_rx FIFOs rx_bytes rx_errors, pins rxd rts_n,
   transaction receive_loop. 115200 8N1: 521 cycles a bit.

   Auto-CTS: each character read back (its stop bit's read), the rest of
   the stop bit waited out, then CTS low waited for and the next
   character put from idle (on the pad 3 cycles later: the bound is the
   synchroniser's 2 + 1 + the pin's 1).
   Auto-RTS: the core has no FIFO level event (only Room: one entry
   free), so RTS is deasserted when a push leaves the FIFO full; the
   characters still in flight are kept in a table (a character time of
   idle line ends that), then pushed (Push blocks while full) and RTS
   asserted again. *)
open Jscore
open Core
open Lib

let bit = try int_of_string (Sys.getenv "UART_FLOW_BIT") with Not_found -> 521
let ha = bit / 2 and hb = bit - (bit / 2)
let line ?start_on ?idle () = coder ?start_on ?idle (rate (K ha) (K hb))

let uart_tx () =
  let txd = pin "txd" and cts_n = pin "cts_n" in
  proc "uart_tx" [ (txd, `Out); (cts_n, `In) ] (fun () ->
      let tx_bytes = chan ~to_host:false "tx_bytes" in
      let tb = var "tb" 8 and w = var "w" 16 in
      let cts = is_low cts_n in
      let c, n = Lib_async.char_word (R tb) in
      [ { tr_name = "transmit";
          blocks =
            [ { name = "init"; body = [ Config (txd, line ~idle:High ()) ] };
              { name = "loop";
                body =
                  [ Pop (tx_bytes, tb); Wait ([ (Level cts, None) ], None); Put (txd, Lib_clocked.xfer_word ~last:true c n, None); Get (txd, w, n) ]
                  @ [ delay hb ]
                  @ [ Goto "loop" ] } ] } ])

let uart_rx () =
  let rxd = pin "rxd" and rts_n = pin "rts_n" in
  proc "uart_rx" [ (rxd, `In); (rts_n, `Out) ] (fun () ->
      let rx_bytes = chan ~to_host:true "rx_bytes" and rx_errors = chan ~to_host:true "rx_errors" in
      let w = var "w" 16 and cnt = var "cnt" 3 and i = var "i" 3 in
      let held = table "held" (Array.make 8 0) in
      let idle_char = Lib_misc.held_long (Spin rxd) (10 * bit) in
      let rts level = Put (rts_n, Seg { level; len = K 0 }, None) in
      let bad = Op (Eq, Lib_async.char_stop w, K 0) in
      [ { tr_name = "receive_loop";
          blocks =
            [ { name = "init"; body = [ Config (rts_n, Lib_clocked.seg_pin ~idle:Low ()); Config (rxd, line ~start_on:Fall ()); Put (rxd, rx_word ~rep:true 10, None) ] };
              { name = "Rx";
                body =
                  [ Get (rxd, w, 10); If (bad, [ Push (rx_errors, Lib_async.char_data w); Goto "Rx" ], []); Push (rx_bytes, Lib_async.char_data w);
                    If (Ev (Room rx_bytes), [ Goto "Rx" ], []); rts `High; Set (cnt, K 0) ] };
              (* throttled: the characters in flight, until a character time of idle *)
              { name = "T_rx"; body = [ Wait ([ (Result rxd, None); (Level idle_char, Some "T_done") ], None); Get (rxd, w, 10);
                    If (bad, [ Push (rx_errors, Lib_async.char_data w) ], [ Store (held, R cnt, Lib_async.char_data w); Set (cnt, Op (Add, R cnt, K 1)) ]); Goto "T_rx" ] };
              (* the line is idle (the partner stopped): the repeating read
                 is stopped while the thread blocks on the FIFO, and
                 started again with RTS. [i] counts down from cnt *)
              { name = "T_done"; body = [ Abort (`Port rxd); Set (i, R cnt) ] };
              { name = "T_push"; body = [ If (Op (Eq, R i, K 0), [ Wait ([ (Room rx_bytes, None) ], None); rts `Low; Put (rxd, rx_word ~rep:true 10, None); Goto "Rx" ], []); Push (rx_bytes, Idx (held, Op (Sub, R cnt, R i))); Set (i, Op (Sub, R i, K 1)); Goto "T_push" ] } ] } ])

let all = [ ("uart_tx", uart_tx, []); ("uart_rx", uart_rx, []) ]
