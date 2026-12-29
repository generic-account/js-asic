(* dsl/examples/spi.ml (SPI target, mode 0, register device) and
   verif/protocols/spi_ctrl.ml (SPI controller, one full-duplex byte) in
   core + library. *)
open Dslcore
open Core
open Lib

let proc = P_uart.proc

let target () =
  let sck = pin "sck" and mosi = pin "mosi" and cs_n = pin "cs_n" and miso = pin "miso" in
  proc "spi_target" [ (sck, `In, 15); (mosi, `In, 16); (cs_n, `In, 17); (miso, `Io, 0) ] (fun () ->
      let cmd = var "cmd" 8 and hi = var "hi" 3 and data = var "data" 8 in
      let read_data = chan ~to_host:false "read_data" and writes = chan ~to_host:true "writes" in
      let cs_rise = rises cs_n and cs_fall = falls cs_n in
      (* MOSI and MISO each a port clocked by SCK (full duplex: two queues) *)
      let clk = Clock_in { clock = sck; sample = Rise; hold = 0; min_period = 10 } in
      let rx = coder ~msb:true clk and tx = coder ~msb:true clk in
      let send_byte = [ Pop (read_data, data); Put (miso, tx_word ~last:true (R data) 8, None) ] in
      [ { tr_name = "serve";
          blocks =
            [ { name = "start"; body = [ Config (mosi, rx); Config (miso, tx) ] };
              (* the machine's ~on (is cs_n high), re-armed in its handler *)
              { name = "Command";
                body =
                  [ Abort (`Port miso); Abort (`Port mosi); Abort (`Cond cs_rise); On [ (Fired cs_rise, "Command") ] ]
                  @ wait_edge cs_fall
                  @ [ (* the command's first 3 bits decide read or write while
                         the other 5 arrive: the split is the program's, not
                         the compiler's *)
                      Put (mosi, rx_word 3, None);
                      Put (mosi, rx_word 5, None);
                      Get (mosi, hi, 3);
                      Put (mosi, rx_word ~rep:true 8, None);
                      If (bit (R hi) 2, send_byte @ [ Abort (`Port mosi); Goto "Read" ], []);
                      Get (mosi, cmd, 5);
                      Set (cmd, Op (Or, Op (Shl, R hi, K 5), R cmd)) ] };
              { name = "Write"; body = [ Get (mosi, data, 8); Push (writes, Op (Or, Op (Shl, R cmd, K 8), R data)); Goto "Write" ] };
              { name = "Read"; body = send_byte @ [ Goto "Read" ] } ] } ])

(* mode 0, SCK = 60 MHz / 20: our clock out of the MOSI port, MISO read through a net *)
let controller () =
  let sck = pin "sck" and mosi = pin "mosi" and miso = pin "miso" and cs_n = pin "cs_n" in
  proc "spi_controller" [ (sck, `Out, 8); (mosi, `Out, 9); (miso, `In, 15); (cs_n, `Out, 10) ] (fun () ->
      let out_byte = var "out_byte" 8 and in_byte = var "in_byte" 8 in
      let tx_data = chan ~to_host:false "tx_data" and rx_data = chan ~to_host:true "rx_data" in
      let spi = coder ~idle:Low ~msb:true ~read_from:miso (Clock_out { clock = sck; a = 10; b = 10; cpol = false; cpha = false; od_clock = false; pause = None }) in
      [ { tr_name = "exchange";
          blocks =
            [ { name = "go";
                body =
                  [ Config (mosi, spi);
                    Pop (tx_data, out_byte);
                    Put (cs_n, Seg { level = Low; len = K 0 }, None);
                    (* a TX word with readback: one item sends and reads *)
                    Put (mosi, Word { v = R out_byte; n = K 8; drive = true; read = true; check = `No; rep = false; last = true }, None);
                    Get (mosi, in_byte, 8);
                    Put (cs_n, Seg { level = High; len = K 0 }, None);
                    Push (rx_data, R in_byte) ] } ] } ])
