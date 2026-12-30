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
              (* a write's bytes: no ~on here. The last byte's result may
                 still be in the port when CS rises (its Get takes it up to
                 the image's take lag later, Window.take), and the On would
                 cut it off: the wait takes a result before CS's rise *)
              { name = "Write";
                body = [ On []; Wait ([ (Result mosi, None); (Fired cs_rise, Some "Command") ], None); Get (mosi, data, 8); Push (writes, Op (Or, Op (Shl, R cmd, K 8), R data)); Goto "Write" ] };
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

(* ---- SPI mode 1 (dsl/interp/test/t_paths.ml): CPOL 0, CPHA 1 ---- *)

(* the target: MISO changes at SCK's rise (Clock_in, sampled on the fall),
   MSB first; the byte is read back so the thread knows its last fall,
   where it lets MISO go (STOP: the port's idle level, high), as the old
   line's release at the next timed step *)
let mode1_target () =
  let sck = pin "sck" and cs_n = pin "cs_n" and miso = pin "miso" in
  proc "mode1_target" [ (sck, `In); (cs_n, `In); (miso, `Out) ] (fun () ->
      let tb = param "tb" 8 and w = var "w" 8 in
      let tlog = chan ~to_host:true "tlog" in
      let cs_fall = falls cs_n and cs_rise = rises cs_n in
      let m1 = coder ~idle:High ~msb:true (Clock_in { clock = sck; sample = Fall; hold = 0 }) in
      let reply ~on =
        [ Put (miso, Lib_clocked.xfer_word ~last:true (R tb) 8, None); Get (miso, w, 8) ]
        (* reply_on: the step after the word is not cut by CS's rise. The
           thread knows the last fall only by the Get, which may take up to
           the image's take lag after it (Window.take): a cut there would
           depend on the take, not the pins (CORE_TAKE=late lost the 2).
           The transaction ends after it, which a rise in it would do too.
           MISO's release first: its edge as soon after the word as in reply *)
        @ [ Abort (`Port miso) ]
        @ (if on then [ On [] ] else [])
        @ [ Push (tlog, K 1); delay 5; Push (tlog, K 2) ]
      in
      [ { tr_name = "reply"; blocks = [ { name = "r"; body = [ Config (miso, m1) ] @ wait_edge cs_fall @ reply ~on:false } ] };
        (* the machine's ~on (cs_n rises: back to Sel), armed before the
           wait for CS's fall (CS cannot rise before it falls), so the word
           follows the fall as closely as in reply *)
        { tr_name = "reply_on";
          blocks = [ { name = "o"; body = [ Config (miso, m1) ] }; { name = "Sel"; body = [ Abort (`Port miso); Abort (`Cond cs_rise); On [ (Fired cs_rise, "Sel") ] ] @ wait_edge cs_fall @ reply ~on:true } ] } ])

(* its controller: SCK rests low, rises at each bit's start, MISO read on
   the fall. MISO is a ui pin (no clock out there): SCK's own port is the
   data port, its clock on its own pin, reading MISO (read_from) *)
let mode1_controller () =
  let c_sck = pin "c_sck" and c_cs = pin "c_cs" and c_miso = pin "c_miso" in
  proc "mode1_controller" [ (c_sck, `Out); (c_cs, `Io); (c_miso, `In) ] (fun () ->
      let cr = result "cr" 8 in
      let m1c = Lib_clocked.line ~idle:false ~rx:c_miso ~stretch:None ~sample:Fall ~t_low:(K 6) ~t_high:(K 6) c_sck in
      [ { tr_name = "xfer";
          blocks =
            [ { name = "x";
                body =
                  [ Config (c_sck, m1c); Config (c_cs, Lib_clocked.seg_pin ()); Lib_clocked.set_level c_cs `Low; delay 10; Put (c_sck, rx_word ~last:true 8, None); Get (c_sck, cr, 8);
                    (* the last read is at the last fall: its low phase, then the hold *)
                    delay (6 + 10); Lib_clocked.set_level c_cs `High; delay 10; Lib_clocked.set_level c_cs `Released ] } ] } ])

(* ---- a receive on our clock that waits for a request (t_lower.ml
   self_arm_co): the clock runs only with a word queued ---- *)
let clocked_reader () =
  let sck = pin "sck" and miso = pin "miso" in
  proc "clocked_reader" [ (sck, `Out); (miso, `In) ] (fun () ->
      let cmd = var "cmd" 8 and byte = var "byte" 8 in
      let requests = chan ~depth:4 ~to_host:false "requests" and got = chan ~to_host:true "got" in
      (* miso (uio) is the data port: it clocks sck, its RX words released *)
      let ctl = Lib_clocked.line ~data_idle:Released ~stretch:None ~sample:Rise ~t_low:(K 20) ~t_high:(K 20) sck in
      [ { tr_name = "reader";
          blocks =
            [ { name = "Start"; body = [ Config (miso, ctl); delay 10 ] };
              { name = "Read"; body = [ Pop (requests, cmd); Put (miso, rx_word ~last:true 8, None); Get (miso, byte, 8); Push (got, R byte); Goto "Read" ] } ] } ])

(* ---- a hold after a send on our clock (t_fuzz.ml clocked_holder): the
   frame read back for its end (the release: its last high phase after
   the last rise), the hold from there ---- *)
let clocked_holder () =
  let o = pin "o" and k = pin "k" in
  proc "clocked_holder" [ (o, `Out); (k, `Out) ] (fun () ->
      let r8 = var "r8" 8 and w = var "w" 8 in
      let c20 = Lib_clocked.line ~msb:false ~stretch:None ~sample:Rise ~t_low:(K 10) ~t_high:(K 10) k in
      let frame = [ Put (o, Lib_clocked.xfer_word ~last:true (R r8) 8, None); Get (o, w, 8) ] in
      (* the release is 10 after the last read; the next word from idle is on the pad 3 after its Put *)
      [ { tr_name = "clocked_hold"; blocks = [ { name = "h"; body = [ Config (o, c20) ] @ frame @ [ delay (10 + 154 - 3) ] @ frame } ] } ])

(* ---- a target's receive loop, back-to-back bytes (t_lower.ml
   target_reader, flag_self_arm): one repeating read word ---- *)
let target_reader () =
  let tsck = pin "tsck" and tmosi = pin "tmosi" in
  proc "target_reader" [ (tsck, `In); (tmosi, `In) ] (fun () ->
      let byte = var "byte" 8 in
      let got = chan ~to_host:true "got" in
      let tl = coder ~msb:true (Clock_in { clock = tsck; sample = Rise; hold = 0 }) in
      [ { tr_name = "target";
          blocks =
            [ { name = "Start"; body = [ Config (tmosi, tl); delay 10; Put (tmosi, rx_word ~rep:true 8, None) ] };
              { name = "Read"; body = [ Get (tmosi, byte, 8); Push (got, R byte); Goto "Read" ] } ] } ])
