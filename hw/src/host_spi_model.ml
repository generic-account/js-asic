(* Host wire image, one bool per rising edge. Read payload starts at bit 32. *)
let bits bytes =
  List.concat_map
    (fun byte ->
      if byte < 0 || byte > 255 then invalid_arg "SPI byte";
      List.init 8 (fun n -> byte land (128 lsr n) <> 0))
    bytes
;;

let header fixed command addr =
  if addr < 0 || addr > 65535 then invalid_arg "SPI address";
  [ command lor (if fixed then 64 else 0); addr lsr 8; addr land 255 ]
;;

let write ?(fixed = false) addr bytes = bits (header fixed 0 addr @ bytes)
let read ?(fixed = false) addr n =
  if n < 0 then invalid_arg "SPI length";
  bits (header fixed 128 addr @ [ 0 ] @ List.init n (fun _ -> 0))
;;

(* The host's extra sclk-low clocks after each byte: a 1P package's
   (hw/pkg/pkg.ml) data SRAM serves the host only in cycles no thread
   uses (bchip.ml, "1P"); Bhost.host_gap is this: 8, data1p's proven
   read bound less 2 (data1p.ml [read_bound]; 16 before Bhost 10) *)
let host_gap = match Chip_pkg.Pkg.current.data_sram with Chip_pkg.Pkg.One_port -> Data1p.read_bound - 2 | Two_port -> 0

(* The waveform of a frame, one (cs, sclk, mosi, sample) per clock (the
   one definition; hw/test/test_barrel.ml and e2e/rtl.ml drive it): cs
   low 2, then per bit mosi with sclk low 2, sclk high 2 (miso sampled in
   its first), [host_gap] clocks with sclk low after each byte but the
   last, then sclk low 2, cs high 3. Mode 0, 2 clocks per half bit. *)
let wave bits =
  let a = ref [] in
  let add n st = for _ = 1 to n do a := st :: !a done in
  add 2 (true, false, false, false);
  List.iteri
    (fun k b ->
      if k > 0 && k mod 8 = 0 then add host_gap (true, false, false, false);
      add 2 (true, false, b, false);
      add 1 (true, true, b, true);
      add 1 (true, true, b, false))
    bits;
  add 2 (true, false, false, false);
  add 3 (false, false, false, false);
  Array.of_list (List.rev !a)
;;
