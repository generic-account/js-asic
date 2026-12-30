(* dsl/examples/spi.ml (SPI target, mode 0, register device) in the core.
   Host names: FIFOs read_data / writes, pins sck mosi cs_n miso,
   transaction serve. *)
open Jscore
open Core
open Lib

let target () =
  let sck = pin "sck" and mosi = pin "mosi" and cs_n = pin "cs_n" and miso = pin "miso" in
  proc "spi_target" [ (sck, `In); (mosi, `In); (cs_n, `In); (miso, `Io) ] (fun () ->
      let cmd = var "cmd" 8 and hi = var "hi" 3 and data = var "data" 8 in
      let read_data = chan ~to_host:false "read_data" and writes = chan ~to_host:true "writes" in
      let cs_rise = rises cs_n and cs_fall = falls cs_n in
      (* MOSI and MISO each a port clocked by SCK (full duplex: two queues) *)
      let clk = Clock_in { clock = sck; sample = Rise; hold = 0 } in
      let rx = coder ~msb:true clk and tx = coder ~msb:true clk in
      (* stream: the next byte, or 0 when the host has none (the old stream's underrun) *)
      let send_byte = [ If (Ev (Data read_data), [ Pop (read_data, data) ], [ Set (data, K 0) ]); Put (miso, tx_word ~last:true (R data) 8, None) ] in
      [ { tr_name = "serve";
          blocks =
            [ { name = "start"; body = [ Config (mosi, rx); Config (miso, tx) ] };
              (* the machine's ~on (is cs_n high), re-armed in its handler *)
              { name = "Command";
                body =
                  [ Abort (`Port miso); Abort (`Port mosi); Abort (`Cond cs_rise); On [ (Fired cs_rise, "Command") ] ]
                  @ wait_edge cs_fall
                  @ [ (* the command's first 3 bits decide read or write while the
                         other 5 arrive; MISO keeps the command's grid, so a read
                         byte queues behind it *)
                      Put (mosi, rx_word 3, None);
                      Put (miso, skip_word ~last:true 8, None);
                      Put (mosi, rx_word ~rep:true 5, None) (* repeats until the next word is queued (no underrun) *);
                      Get (mosi, hi, 3);
                      If (bit (R hi) 2, send_byte @ [ Abort (`Port mosi); Goto "Read" ], []);
                      (* a write: the data bytes queue behind the command's rest *)
                      Put (mosi, rx_word ~rep:true 8, None);
                      Get (mosi, cmd, 5);
                      Set (cmd, Op (Or, Op (Shl, R hi, K 5), R cmd)) ] };
              { name = "Write"; body = [ Get (mosi, data, 8); Push (writes, Op (Or, Op (Shl, R cmd, K 8), R data)); Goto "Write" ] };
              { name = "Read"; body = send_byte @ [ Goto "Read" ] } ] } ])

(* the tests' SPI controller (dsl/interp/test/protos.ml): mode 0, MSB
   first, SCK 12 cycles; three bytes out on MOSI while three come in on
   MISO (the MOSI port reads MISO: read_from), CS driven low around them.
   SPI allows any pause of SCK: stretch None. *)
let controller () =
  let sck = pin "sck" and mosi = pin "mosi" and miso = pin "miso" and cs_n = pin "cs_n" in
  proc "spi_controller" [ (sck, `Out); (mosi, `Out); (miso, `In); (cs_n, `Io) ] (fun () ->
      let b0 = param "b0" 8 and b1 = param "b1" 8 and b2 = param "b2" 8 in
      let r0 = result "r0" 8 and r1 = result "r1" 8 and r2 = result "r2" 8 in
      let spi = Lib_clocked.line ~rx:miso ~stretch:None ~sample:Rise ~t_low:(K 6) ~t_high:(K 6) sck in
      [ { tr_name = "transfer";
          blocks =
            [ { name = "init";
                body =
                  [ Config (mosi, spi); Config (cs_n, Lib_clocked.seg_pin ()); Lib_clocked.set_level cs_n `Low; delay 10;
                    Put (mosi, Lib_clocked.xfer_word (R b0) 8, None); Put (mosi, Lib_clocked.xfer_word (R b1) 8, None); Get (mosi, r0, 8);
                    Put (mosi, Lib_clocked.xfer_word ~last:true (R b2) 8, None); Get (mosi, r1, 8); Get (mosi, r2, 8);
                    (* the last read is at the last bit's rise: its high phase (6), then the hold *)
                    delay (6 + 10); Lib_clocked.set_level cs_n `High; delay 10; Lib_clocked.set_level cs_n `Released ] } ] } ])

(* the fuzz bench's controller (t_fuzz.ml Ctl20): mode 0, SCK 20 cycles,
   three bytes out *)
let ctl20 () =
  let sck = pin "sck" and mosi = pin "mosi" and cs_n = pin "cs_n" in
  proc "ctl20" [ (sck, `Out); (mosi, `Out); (cs_n, `Io) ] (fun () ->
      let b0 = param "b0" 8 and b1 = param "b1" 8 and b2 = param "b2" 8 in
      let w = var "w" 8 in
      let spi = Lib_clocked.line ~stretch:None ~sample:Rise ~t_low:(K 10) ~t_high:(K 10) sck in
      [ { tr_name = "transfer";
          blocks =
            [ { name = "init";
                body =
                  [ Config (mosi, spi); Config (cs_n, Lib_clocked.seg_pin ()); delay 200; Lib_clocked.set_level cs_n `Low; delay 20 ]
                  @ send ~msb:true mosi [ F (b0, 8); F (b1, 8) ]
                  (* the last byte reads its own pin back: its Get is the last rise *)
                  @ [ Put (mosi, Lib_clocked.xfer_word ~last:true (R b2) 8, None); Get (mosi, w, 8); delay (10 + 20); Lib_clocked.set_level cs_n `High; delay 20; Lib_clocked.set_level cs_n `Released ] } ] } ])
