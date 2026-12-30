(* Area study 2 (docs/studies/area-2.md): throwaway RTL variants for
   measurement only. Each is a token in the environment variable AREA2
   (comma separated, e.g. AREA2=rf6,crc4); with AREA2 unset (every
   default build, test and proof) nothing changes. Not for the chip. *)
let toks = match Sys.getenv_opt "AREA2" with None | Some "" -> [] | Some s -> String.split_on_char ',' s
let on n = List.mem n toks

(* a token with a value: "name=v" *)
let int n ~default =
  List.fold_left
    (fun acc t -> match String.split_on_char '=' t with [ k; v ] when k = n -> int_of_string v | _ -> acc)
    default toks

(* a token with a list: "name=a+b+c" *)
let list n =
  List.concat_map
    (fun t -> match String.split_on_char '=' t with [ k; v ] when k = n -> String.split_on_char '+' v | _ -> [])
    toks
