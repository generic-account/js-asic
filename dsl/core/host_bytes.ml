(* The host driver's byte packing (docs/arch.md section 7 c): channels
   carry 16-bit words, so a host sends bytes packed, the one definition
   both sides use (the thread's side: Lib.unpack_bytes):
   a frame of n bytes (n < 2^16) is the word n, then ceil (n / 2) words,
   each two bytes, the first in the low half; an odd last byte's word has
   a high half of 0. *)

let pack (bytes : int list) =
  let n = List.length bytes in
  if n >= 0x10000 then invalid_arg "Host_bytes.pack: 2^16 bytes or more";
  let rec go = function
    | a :: b :: rest -> ((a land 0xFF) lor ((b land 0xFF) lsl 8)) :: go rest
    | [ a ] -> [ a land 0xFF ]
    | [] -> []
  in
  n :: go bytes

(* the bytes of the frames in [words] (each its count first), and the
   words left (a frame not complete yet) *)
let unpack (words : int list) =
  let rec frames acc = function
    | [] -> (List.rev acc, [])
    | n :: rest as all ->
        let k = (n + 1) / 2 in
        if List.length rest < k then (List.rev acc, all)
        else
          let ws = List.filteri (fun i _ -> i < k) rest and rest = List.filteri (fun i _ -> i >= k) rest in
          let bs = List.concat_map (fun w -> [ w land 0xFF; (w lsr 8) land 0xFF ]) ws in
          frames (List.rev_append (List.filteri (fun i _ -> i < n) bs) acc) rest
  in
  frames [] words
