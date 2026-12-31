(* Held-out set 3: the TM1637 LED driver, the MCU side
   (docs/studies/heldout-3-src/tm1637.ml, its spec notes) in the core.
   Host names: params brightness display_on n_digits, FIFO digits,
   result keys, pins clk dio (both open drain), transactions show
   read_keys.

   CLK a port of segments (open drain: low, released), 120 cycles a phase
   (250 kHz), queued back to back from an exact first fall; DIO clocked
   by CLK's net (Clock_in, read at the rise, changed 18 cycles (300 ns)
   after the fall: the TM1637's hold), LSB first, its first bit put At
   the first fall + 18. A transfer is 9 clocks (a byte and the ACK bit,
   read released); CLK rests released (high) between transfers, DIO
   unchanged (the chip's ACK low until the next fall: the ACK's read
   word ends there, at the fall + hold, and the next byte or the stop's
   low queues behind it). Start: DIO low
   with CLK high; stop: a fall, DIO low, CLK released, DIO released. *)
open Jscore
open Core
open Lib

let phase = 120
let hold = 18
(* (each transfer starts with a phase of CLK high, from the last rise's read) *)
(* the first fall's lead from its stamp: the AT window at the most slots *)
let lead = 40

let tm1637_mcu () =
  let clk = pin "clk" and dio = pin "dio" in
  proc "tm1637_mcu" [ (clk, `Od); (dio, `Od) ] (fun () ->
      let brightness = param "brightness" 3 and display_on = param "display_on" 1 and n_digits = param "n_digits" 3 in
      let digits = chan ~to_host:false "digits" and keys = result "keys" 8 in
      let n = var "n" 3 and k = var "k" 4 and t = var "t" 16 and t2 = var "t2" 16 and a = var "a" 1 and d = var "d" 8 in
      let data = Lib_od.od_coder (Clock_in { clock = clk; sample = Rise; hold }) in
      let seg level len = Put (clk, Seg { level; len = K len }, None) in
      let rd ?(last = false) n = rx_word ~last n in
      (* 9 clocks from an exact first fall, the data items (at most 2) from
         that fall + hold; the ACK (the 9th bit) into [a] *)
      (* [queued]: DIO's last item is the ACK's read word, which ends at the
         next fall + hold (Clock_in): the item queued behind it starts
         there; after a start (a segment) the item is At that point *)
      let xfer ?(queued = false) ~pre first second =
        ( [ delay phase; Stamp t; Set (t, Op (Add, R t, K lead)); Put (clk, Seg { level = `Low; len = K phase }, Some t); Set (t2, Op (Add, R t, K hold)); Put (dio, first, if queued then None else Some t2) ]
          @ (match second with Some s -> [ Put (dio, s, None) ] | None -> [])
          @ [ seg `Released phase; Set (k, K 7) ],
          [ { name = pre ^ "_clk"; body = [ seg `Low phase; seg `Released phase; Set (k, Op (Sub, R k, K 1)); If (Op (Ne, R k, K 0), [ Goto (pre ^ "_clk") ], []) ] };
            { name = pre ^ "_last"; body = [ seg `Low phase; seg `Released 0 ] } ] )
      in
      let start = [ Put (dio, Seg { level = `Low; len = K 0 }, None) ] in
      let stop =
        [ delay phase; Stamp t; Set (t, Op (Add, R t, K lead)); Put (clk, Seg { level = `Low; len = K phase }, Some t); Put (dio, Seg { level = `Low; len = K ((2 * phase) - hold) }, None);
          seg `Released 0; Put (dio, Seg { level = `Released; len = K 0 }, None); delay ((3 * phase) + lead) ]
      in
      (* a byte and its ACK; a NACK: stop, Fail 0 *)
      let byte_ack ?queued ~pre v ~next =
        let s, bl = xfer ?queued ~pre (tx_word v 8) (Some (rd ~last:true 1)) in
        ({ name = pre; body = s } :: bl) @ [ { name = pre ^ "_ack"; body = [ Get (dio, a, 1); If (R a, stop @ [ End (Some 0) ], []); Goto next ] } ]
      in
      let init = [ Config (clk, Lib_od.seg_coder ()); Config (dio, data) ] in
      [ { tr_name = "show";
          blocks =
            [ { name = "init"; body = init @ [ Set (n, R n_digits) ] @ start } ]
            @ byte_ack ~pre:"cmd" (K 0x40) ~next:"cmd_p"
            @ [ { name = "cmd_p"; body = stop @ start } ]
            @ byte_ack ~pre:"addr" (K 0xC0) ~next:"addr_n"
            @ [ { name = "addr_n"; body = [ If (Op (Eq, R n, K 0), [ Goto "ctl_s" ], []) ] }; { name = "digit_pop"; body = [ Pop (digits, d) ] } ]
            @ byte_ack ~queued:true ~pre:"digit" (R d) ~next:"digit_n"
            @ [ { name = "digit_n"; body = [ Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 0), [ Goto "digit_pop" ], []) ] }; { name = "ctl_s"; body = stop @ start } ]
            @ byte_ack ~pre:"ctl" (Op (Or, K 0x80, Op (Or, Op (Shl, R display_on, K 3), R brightness))) ~next:"fin"
            @ [ { name = "fin"; body = stop } ] };
        (* [42], ACK, the key byte (the chip drives it on CLK's falls), the
           chip's 9th bit *)
        { tr_name = "read_keys";
          blocks =
            ({ name = "rinit"; body = init @ start } :: byte_ack ~pre:"key_cmd" (K 0x42) ~next:"key_rd")
            @ (let s, bl = xfer ~queued:true ~pre:"key_rd" (rd 8) (Some (rd ~last:true 1)) in
               ({ name = "key_rd"; body = s } :: bl) @ [ { name = "key_fin"; body = [ Get (dio, keys, 8); Get (dio, a, 1) ] @ stop } ]) } ])

let all = [ ("tm1637_mcu", tm1637_mcu, []) ]
