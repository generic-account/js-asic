(* dsl/fanout/qspi.ml (Quad-SPI NOR flash reader: Fast Read Quad Output
   6Bh, 1-1-4, SPI mode 0; Read Status Register-1 05h until WIP is 0) in
   the core. JEDEC JESD216 (1-1-4 Fast Read), times a W25Q128JV's (9.6).
   Host names: params dummy address length max_polls, var status, FIFO
   data, pins sck cs_n io0..io3, transactions fast_read_quad / wait_ready;
   fail codes Bad_length 0, Busy_timeout 1.

   One port clocks SCK: io0's (tport lead port, uio 0), as an SPI line
   (tx on io0, reads io1: read_from) for the instruction, address, dummy
   clocks and status bytes, then as a lanes line (io1..io3 its lanes: a
   cell is IO3..IO0, the byte's high nibble first) for the data. SCK may
   pause any time (SPI: the flash is static between clocks; W25Q128JV
   9.6 gives fC, tCLH / tCLL minima only): stretch None. *)
open Jscore
open Core
open Lib

let t_half = 4 (* SCK 7.5 MHz *)
let t_slch = 1 and t_chsh = 1 and t_shsl = 3 (* 5 ns, 5 ns, 50 ns *)
(* SCK's pause between bytes (from a byte's last read): the old board's
   (its op time; both references keep the same clock) *)
let byte_gap = 7 and poll_gap = 9
let bad_length = 0 and busy_timeout = 1

let flash_reader () =
  let sck = pin "sck" and cs_n = pin "cs_n" in
  let io0 = pin "io0" and io1 = pin "io1" and io2 = pin "io2" and io3 = pin "io3" in
  proc "flash_reader" [ (sck, `Out); (cs_n, `Io); (io0, `Io); (io1, `Io); (io2, `Io); (io3, `Io) ] (fun () ->
      let dummy = param "dummy" 8 and length = param "length" 16 and max_polls = param "max_polls" 16 in
      let address = param "address" 16 and address_hi = param "address#1" 8 in
      let data = chan ~depth:64 ~to_host:true "data" in
      let left = var "left" 16 and status = var "status" 8 and polls = var "polls" 16 and b = var "b" 8 in
      let clock = Lib_clocked.clock_out ~stretch:None ~sample:Rise ~t_low:(K t_half) ~t_high:(K t_half) sck in
      let spi = Lib.coder ~idle:Released ~msb:true ~read_from:io1 clock in
      let quad = { (Lib.coder ~idle:Released ~msb:true clock) with lanes = [ io1; io2; io3 ] } in
      let seg = Lib_clocked.seg_pin () in
      let lv = Lib_clocked.set_level in
      let configs = [ Config (io0, spi); Config (cs_n, seg); Config (io2, seg); Config (io3, seg) ] in
      let select = [ lv cs_n `Low; delay t_slch ] in
      (* the last rise to CS# high, then CS# high between commands; then it
         rests released (pulled up), io0 too *)
      let deselect = [ delay (t_half + t_chsh + 2); lv cs_n `High; delay t_shsl; lv cs_n `Released; delay 3 ] in
      [ { tr_name = "fast_read_quad";
          blocks =
            [ { name = "q:start";
                body =
                  configs
                  @ [ If (Op (Eq, R length, K 0), [ delay 2 (* the old board's test time: both references end together *); End (Some bad_length) ], []) ]
                  (* the dummy clocks one word (Word n is 1..16): fail Bad_length
                     outside (W5e: the registry's [assume] goes once cc reads this) *)
                  @ require dummy ~lo:1 ~hi:16 bad_length
                  @ [ Set (left, R length); delay 4;
                      (* IO2, IO3 are WP#, HOLD# until the data phase: high *)
                      lv io2 `High; lv io3 `High ]
                  @ select
                  @ [ Put (io0, tx_word (Op (Or, K 0x6B00, R address_hi)) 16, None); Put (io0, tx_word (R address) 16, None);
                      (* the dummy clocks: io0 released (the flash drives
                         io0..io3 from the fall after the last one) *)
                      Put (io0, Word { v = K 0; n = R dummy; drive = false; read = false; check = `No; rep = false; last = false; raw = false }, None);
                      lv io2 `Released; lv io3 `Released;
                      (* the data: the lanes line (Config waits for the dummy clocks' end) *)
                      Config (io0, quad) ] };
              (* SCK pauses between bytes while the host has no room *)
              { name = "q:Bytes";
                body =
                  [ Wait ([ (Room data, None) ], None); Put (io0, rx_word 8, None); Get (io0, b, 8); Push (data, R b); Set (left, Op (Sub, R left, K 1));
                    If (Op (Ne, R left, K 0), [ delay byte_gap; Goto "q:Bytes" ], []) ]
                  @ deselect @ [ End None ] } ] };
        (* the status register repeats while CS# stays low: one 05h, then
           byte after byte *)
        { tr_name = "wait_ready";
          blocks =
            [ { name = "w:start"; body = configs @ [ Set (polls, R max_polls) ] @ select @ [ Put (io0, tx_word (K 0x05) 8, None) ] };
              { name = "w:Poll";
                body =
                  [ Put (io0, rx_word 8, None); Get (io0, status, 8);
                    If (Op (Eq, bit (R status) 0, K 0), [ Goto "w:Ready" ], []);
                    If (Op (Ltu, R polls, K 2), deselect @ [ End (Some busy_timeout) ], []);
                    Set (polls, Op (Sub, R polls, K 1)); delay poll_gap; Goto "w:Poll" ] };
              { name = "w:Ready"; body = deselect @ [ End None ] } ] } ])
