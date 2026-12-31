(* Held-out set 2: cJTAG (IEEE 1149.7) DTS, OScan1 (docs/studies/
   heldout-2-src/cjtag.ml, its spec notes) in the core. Host names as the
   old process cjtag_dts: params half_period length escape_edges tms_bits
   tms_count oac, FIFOs tdi_bytes / tdo_bytes, pins tckc tmsc,
   transactions escape_seq select std_walk oscan_reset scan_ir scan_dr
   (fail Bad_length 0).

   TMSC is a port on our clock (Clock_out: TCKC its clock pin, TMSC
   changing at TCKC's fall, read at the rise, half_period each phase,
   TCKC resting low). An OScan1 packet is a 2-bit driven word (nTDI, TMS)
   and a 1-bit read word (the pin released: the target's TDO); the next
   packet starts after the read word's end (TCKC rests low between
   packets: the target lets TDO go at that fall, before we drive again;
   1149.7 sets no rate). An escape is TMSC toggled by segments while the
   same port rests its clock high (a Config with TCKC idle high: the
   Config's change of the clock's rest is the escape's rise and fall). *)
open Jscore
open Core
open Lib

let word ?(drive = true) ?(read = false) ?(last = false) v n = Word { v; n; drive; read; check = `No; rep = false; last; raw = false; alt = false }

let cjtag_dts () =
  let tckc = pin "tckc" and tmsc = pin "tmsc" in
  proc "cjtag_dts" [ (tckc, `Out); (tmsc, `Io) ] (fun () ->
      let half_period = param "half_period" 8 and length = param "length" 16 and escape_edges = param "escape_edges" 4 in
      let tms_bits = param "tms_bits" 16 and tms_count = param "tms_count" 5 and oac = param "oac" 12 in
      let tdi_bytes = chan ~to_host:false ~depth:64 "tdi_bytes" and tdo_bytes = chan ~to_host:true ~depth:64 "tdo_bytes" in
      let left = var "left" 16 and out_byte = var "out_byte" 8 and in_byte = var "in_byte" 8 and nb = var "nb" 4 and edges = var "edges" 4 and tdo = var "tdo" 1 and t = var "t" 16 and w = var "w" 16 in
      let line idle = Lib_clocked.line ~idle ~data_idle:Released ~msb:false ~stretch:None ~sample:Rise ~t_low:(R half_period) ~t_high:(R half_period) tckc in
      let setup = require ~lo:3 ~hi:2000 half_period 0 @ [ Config (tmsc, line false) ] in
      (* the end of the word read last: its high phase (Lib_clocked.wait_change) *)
      let ended = Lib_clocked.wait_change ~t ~b:(R half_period) in
      (* one OScan1 packet: nTDI, TMS driven, TDO read *)
      let packet ~ntdi ~tms = [ Put (tmsc, word (Op (Or, ntdi, Op (Shl, tms, K 1))) (K 2), None); Put (tmsc, word ~drive:false ~read:true ~last:true (K 0) (K 1), None); Get (tmsc, tdo, 1) ] @ ended in
      let walk n v = List.concat (List.init n (fun i -> packet ~ntdi:(K 1) ~tms:(K ((v lsr i) land 1)))) in
      let wait_half = [ Stamp t; Set (t, Op (Add, R t, Op (Add, R half_period, K 16))); Wait ([], Some (At_t t, None)) ] in
      let lvl l = Put (tmsc, Seg { level = l; len = K 0 }, None) in
      (* TMSC high (TCKC low), then TCKC high (the Config), each pass two TMSC edges, TCKC low *)
      let escape n = [ Set (edges, n); lvl `High ] @ wait_half @ [ Config (tmsc, line true) ] @ wait_half @ [ Goto "Toggle" ] in
      let escape_blocks next =
        [ { name = "Toggle"; body = [ lvl `Low ] @ wait_half @ [ lvl `High ] @ wait_half @ [ Set (edges, Op (Sub, R edges, K 2)); If (Op (Ltu, K 1, R edges), [ Goto "Toggle" ], []) ] };
          { name = "Esc_end"; body = [ Config (tmsc, line false) ] @ wait_half @ [ Goto next ] } ]
      in
      (* the scan: length bits LSB first, TMS 1 on the last; bytes from / to the host *)
      let shift_blocks next =
        [ { name = "Shift"; body = [ Set (left, R length); Set (nb, K 0) ] };
          { name = "S_bit";
            body =
              [ If (Op (Eq, R nb, K 0), [ Pop (tdi_bytes, out_byte); Set (in_byte, K 0) ], []) ]
              @ packet ~ntdi:(Op (Xor, Ext (R out_byte, 0, 1), K 1)) ~tms:(Op (Eq, R left, K 1))
              @ [ Set (in_byte, Op (Or, Op (Shl, R tdo, K 7), Op (Shr, R in_byte, K 1))); Set (out_byte, Op (Shr, R out_byte, K 1)); Set (nb, Op (Add, R nb, K 1));
                  Set (left, Op (Sub, R left, K 1));
                  If (Op (Eq, R nb, K 8), [ Push (tdo_bytes, R in_byte); Set (nb, K 0) ], []);
                  If (Op (Ne, R left, K 0), [ Goto "S_bit" ], []);
                  If (Op (Ne, R nb, K 0), [ Push (tdo_bytes, Op (Shr, R in_byte, Op (Sub, K 8, R nb))) ], []); Goto next ] } ]
      in
      let done_ = { name = "Done"; body = [ End None ] } in
      [ { tr_name = "escape_seq"; blocks = [ { name = "go"; body = setup @ escape (R escape_edges) } ] @ escape_blocks "Done" @ [ done_ ] };
        { tr_name = "select";
          blocks =
            [ { name = "go"; body = setup @ escape (K 6) } ] @ escape_blocks "Oac"
            @ [ { name = "Oac"; body = [ Put (tmsc, word ~read:true ~last:true (R oac) (K 12), None); Get (tmsc, w, 12) ] @ ended @ [ End None ] } ] };
        (* standard packets: TMS only, one bit a TCKC *)
        { tr_name = "std_walk";
          blocks =
            [ { name = "go";
                body = setup @ [ If (Op (Eq, R tms_count, K 0), [ End (Some 0) ], []); Put (tmsc, word ~read:true ~last:true (R tms_bits) (R tms_count), None); Get (tmsc, w, 16) ] @ ended @ [ End None ] } ] };
        { tr_name = "oscan_reset"; blocks = [ { name = "go"; body = setup @ walk 6 0b011111 @ [ End None ] } ] };
        { tr_name = "scan_ir";
          blocks = [ { name = "go"; body = setup @ [ If (Op (Ltu, R length, K 2), [ End (Some 0) ], []) ] @ walk 4 0b0011 } ] @ shift_blocks "Back" @ [ { name = "Back"; body = walk 2 0b01 @ [ End None ] } ] };
        { tr_name = "scan_dr";
          blocks = [ { name = "go"; body = setup @ [ If (Op (Eq, R length, K 0), [ End (Some 0) ], []) ] @ walk 3 0b001 } ] @ shift_blocks "Back" @ [ { name = "Back"; body = walk 2 0b01 @ [ End None ] } ] } ])

let all = [ ("cjtag_dts", cjtag_dts, []) ]
