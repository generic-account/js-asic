(* Held-out set 1: Quad SPI NOR flash, Fast Read Quad I/O DTR (EDh,
   1-4D-4D, mode 0; docs/studies/heldout-1-src/qspi_dtr.ml, its spec
   notes; qspi_dtr_core.ml: one process, FIFO data) in the core. Host
   names: params address (24 bits) mode dummy length, FIFO data, pins sck
   cs_n io0..io3, transaction fast_read_quad_dtr; fail Bad_length 0
   (also dummy outside 3..200).

   DTR as ports in lockstep on one cell (6 cycles: a half clock, 8.3 MHz SCK): SCK a
   plain NRZ line whose words are its levels (low, high, ...: an edge a
   cell), IO0..IO3 each one too for the command, address and mode (a bit a
   cell: the command's bits two cells each, IO2 / IO3 high: WP#, HOLD#;
   the address and mode a nibble an edge), started 2 cycles before SCK
   (the setup); then IO0 becomes the lanes line (IO3..IO0 a cell, the
   lead port's: uio 0, lanes uio 1..3) for the data, read a nibble an
   edge 4 cycles into the cell (2 after SCK's edge) (the flash changes its outputs after each
   edge: the nibble an edge launched is read at the next one), At the
   cell after the dummy clocks, SCK's items then the reads' cells. A
   lanes TX word has no ISA form (Core_lower: OUT puts the register's low
   bits, the lanes send the top nibbles), hence the four 1-bit lines for
   the address (their words gathered from the address bits first). No
   both-edges timing is needed: a cell per half clock is the core's NRZ
   (the old GAP, G-DDR, is the old DSL's). *)
open Jscore
open Core
open Lib

let bad_length = 0

(* a cell (half an SCK clock) in cycles, and its read point *)
let cell_len = 8 and read_at = 4

(* e times the constant k, as shifts and adds *)
let times e k = List.fold_left (fun acc j -> if (k lsr j) land 1 = 1 then (let x = if j = 0 then e else Op (Shl, e, K j) in match acc with None -> Some x | Some a -> Some (Op (Add, a, x))) else acc) None (List.init 12 Fun.id) |> Option.get

let dtr_controller () =
  let sck = pin "sck" and cs_n = pin "cs_n" in
  let io0 = pin "io0" and io1 = pin "io1" and io2 = pin "io2" and io3 = pin "io3" in
  let ios = [ io0; io1; io2; io3 ] in
  proc "dtr_controller" [ (sck, `Out); (cs_n, `Io); (io0, `Io); (io1, `Io); (io2, `Io); (io3, `Io) ] (fun () ->
      let address = param "address" 16 and address_hi = param (Host.name "address" 1) 8 in
      let mode = param "mode" 8 and dummy = param "dummy" 8 and length = param "length" 16 in
      let data = chan ~depth:64 ~to_host:true "data" in
      let left = var "left" 16 and j = var "j" 4 and t = var "t" 16 and t2 = var "t2" 16 and b = var "b" 16 in
      let hi = var "hi" 16 and lo = var "lo" 16 and rem = var "rem" 9 and dt = var "dt" 11 in
      let g = List.init 4 (fun k -> var (Printf.sprintf "g%d" k) 12) in
      let cell = rate (K read_at) (K (cell_len - read_at)) in
      let bitline = coder ~idle:Released ~msb:true cell in
      let quad = { bitline with lanes = [ io1; io2; io3 ] } in
      let clk = coder ~idle:Low ~msb:true cell in
      let word ?(last = false) ~drive ~read v n = Word { v; n; drive; read; check = `No; rep = false; last; raw = false; alt = false } in
      let sck_word ?last n =
        let v = match n with K c -> K (0xAAAA lsr (16 - c)) | n -> Op (Shr, K 0xAAAA, Op (Sub, K 16, n)) in
        Put (sck, word ?last ~drive:true ~read:false v n, None)
      in
      (* the global cells: 3 before the first clock (no edge), the command
         16 (cells 3..18), the first address nibble once more (setup), the
         8 address + mode nibbles (20..27), the dummy clocks' 2 a clock,
         then the data's 2 a byte from cell 28 + 2 dummy, and a last low
         cell. SCK is high on the even cells from 4. *)
      (* each IO's cells 0..15: io0 the command's bits (0 0 0, b7 b7 ... b1),
         io1 low, io2 / io3 high; cells 16..27: b1 b0 b0 on io0, then the
         address bit of its lane in nibble 0, 0..7 *)
      let first = [ 0x1F9E; 0; 0xFFFF; 0xFFFF ] and c3 = [ 0b011; 0; 0b111; 0b111 ] in
      let rd ?last ?at cells = Put (io0, word ?last ~drive:false ~read:true (K 0) (K (4 * cells)), at) in
      (* the next read word ([left] bytes to go) and SCK's cells for it
         (the last: and the low cell after the last fall) *)
      let next_io ?at () = [ If (Op (Ltu, K 2, R left), [ rd ?at 4 ], [ If (Op (Eq, R left, K 2), [ rd ?at ~last:true 4 ], [ rd ?at ~last:true 2 ]) ]) ] in
      let next =
        [ If (Op (Ltu, K 2, R left), [ rd 4; sck_word (K 4) ],
            [ If (Op (Eq, R left, K 2), [ rd ~last:true 4; sck_word (K 4); sck_word ~last:true (K 1) ], [ rd ~last:true 2; sck_word (K 2); sck_word ~last:true (K 1) ]) ]) ]
      in
      let next_sck = [ If (Op (Ltu, K 2, R left), [ sck_word (K 4) ], [ If (Op (Eq, R left, K 2), [ sck_word (K 4); sck_word ~last:true (K 1) ], [ sck_word (K 2); sck_word ~last:true (K 1) ]) ]) ] in
      [ { tr_name = "fast_read_quad_dtr";
          blocks =
            [ { name = "go";
                body =
                  (Config (sck, clk) :: Config (cs_n, Lib_clocked.seg_pin ()) :: List.map (fun p -> Config (p, bitline)) ios)
                  @ [ (* no data, or fewer than 3 dummy clocks (IO0's turn to the lanes
                     line takes them: SFDP's 7 for EDh at this speed) or more
                     than 200 (the first read's At within 4098 cycles) *)
                    If (Op (Or, Op (Or, Op (Eq, R length, K 0), Op (Ltu, R dummy, K 3)), Op (Ltu, K 200, R dummy)), [ End (Some bad_length) ], []);
                      Set (hi, Op (Or, Op (Shl, R address_hi, K 8), Ext (R address, 8, 8))); Set (lo, Op (Or, Op (Shl, Ext (R address, 0, 8), K 8), R mode)); Set (j, K 8) ]
                  @ List.map (fun r -> Set (r, K 0)) g
                  (* CS# low, then the gather: the first clock 512 cycles on *)
                  @ [ Lib_clocked.set_level cs_n `Low; Stamp t ] };
              (* each lane's 8 address + mode bits, nibble 0 first *)
              { name = "Gather";
                body =
                  List.mapi (fun k r -> Set (r, Op (Or, Op (Shl, R r, K 1), Ext (R hi, 12 + k, 1)))) g
                  @ [ Set (hi, Op (Or, Op (Shl, R hi, K 4), Ext (R lo, 12, 4))); Set (lo, Op (Shl, R lo, K 4)); Set (j, Op (Sub, R j, K 1)); If (Op (Ne, R j, K 0), [ Goto "Gather" ], []) ]
                  @ List.map2 (fun r c -> Set (r, Op (Or, Op (Or, K (c lsl 9), Op (Shl, Ext (R r, 7, 1), K 8)), R r))) g c3
                  @ [ Set (t, Op (Add, R t, K 512)); Set (t2, Op (Add, R t, K 2)) ]
                  @ List.map2 (fun p v -> Put (p, word ~drive:true ~read:false (K v) (K 16), Some t)) ios first
                  @ [ Put (sck, word ~drive:true ~read:false (K 0x0AAA) (K 16), Some t2) ]
                  @ List.map2 (fun p r -> Put (p, word ~last:true ~drive:true ~read:false (R r) (K 12), None)) ios g
                  @ [ sck_word (K 16); Set (rem, Op (Sub, Op (Shl, R dummy, K 1), K 4));
                      (* SCK's next (queued as IO0 turns) *)
                      If (Op (Ltu, K 16, R rem), [ sck_word (K 16); Set (rem, Op (Sub, R rem, K 16)) ], [ sck_word (R rem); Set (rem, K 0) ]) ]
                  (* the turn: IO1..IO3 released, IO0 the lanes line, its
                     first read At the data's first cell (28 + 2 dummy cells
                     from t) *)
                  @ List.map (fun p -> Put (p, Seg { level = `Released; len = K 0 }, None)) [ io1; io2; io3 ]
                  @ [ Config (io0, quad); Set (left, R length);
                      Set (dt, Op (Sub, R dummy, K 3)); Set (dt, times (R dt) (2 * cell_len)); Set (t, Op (Add, R t, K ((28 + 6) * cell_len))); Set (t, Op (Add, R t, R dt)) ]
                  @ next_io ~at:t () };
              (* SCK to the data's first cell, then the first read's *)
              { name = "Clocks"; body = [ If (Op (Ltu, K 16, R rem), [ sck_word (K 16); Set (rem, Op (Sub, R rem, K 16)); Goto "Clocks" ], []); If (Op (Ne, R rem, K 0), [ sck_word (R rem) ], []) ] @ next_sck };
              (* the data, a byte two cells: a read word put ahead of the Get *)
              { name = "Data";
                body =
                  [ If (Op (Ltu, K 1, R left),
                      [ Set (left, Op (Sub, R left, K 2)); If (Op (Ne, R left, K 0), next, []); Get (io0, b, 16); Push (data, Ext (R b, 8, 8)); Push (data, Ext (R b, 0, 8)) ],
                      [ Set (left, K 0); Get (io0, b, 8); Push (data, Ext (R b, 0, 8)) ]);
                    If (Op (Ne, R left, K 0), [ Goto "Data" ], []);
                    (* the last fall to CS# high (t_chsh), then t_shsl *)
                    delay 3; Lib_clocked.set_level cs_n `High; delay 4; Lib_clocked.set_level cs_n `Released; End None ] } ] } ])

let all = [ ("dtr_controller", dtr_controller, []) ]
