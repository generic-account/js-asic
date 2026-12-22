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
