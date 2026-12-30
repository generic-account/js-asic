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

(* ---- the host driver of a frame FIFO pair (the benches' interface) ----
   An old process's byte FIFO and its frame-length FIFO (bytes pushed
   one a call, then the frame's length: dsl/examples/eth10.ml) are, in
   the core, the same two channels carrying [pack]'s words: the count on
   the length channel, then the bytes two a word on the bytes channel.
   The driver holds the bytes until the length comes, so the thread
   learns a frame's length before its bytes (a ring shorter than the
   frame cannot deadlock); the host then pushes the words as there is
   room (Core_interp's bench: [Dual]; the RTL's host: e2e/rtl.ml). *)
type pair = { bytes : string; length : string }

type driver = { pair : pair; held : int Queue.t (* bytes before their length *); mutable want : int option; words : int Queue.t (* back: a frame's words *) }

let driver pair = { pair; held = Queue.create (); want = None; words = Queue.create () }

(* an old push [name] [v]: the core pushes it makes, (channel, word) in
   order (none while the frame's bytes come) *)
let push d name v =
  if name = d.pair.bytes then (Queue.add (v land 0xFF) d.held; [])
  else if name = d.pair.length then
    let bs = List.init (min v (Queue.length d.held)) (fun _ -> Queue.take d.held) in
    match pack bs with n :: ws -> (d.pair.length, n) :: List.map (fun w -> (d.pair.bytes, w)) ws | [] -> []
  else [ (name, v) ]

(* back (the old reference beside a core image): a core push [name] [w]
   as the old pushes it stands for, once its frame is complete (the
   bytes, then the length) *)
let back d name w =
  if name = d.pair.length then d.want <- Some w
  else if name = d.pair.bytes then Queue.add w d.words;
  match d.want with
  | Some n when Queue.length d.words >= (n + 1) / 2 ->
      let ws = List.init ((n + 1) / 2) (fun _ -> Queue.take d.words) in
      d.want <- None;
      let bs, _ = unpack (n :: ws) in
      List.map (fun b -> (d.pair.bytes, b)) bs @ [ (d.pair.length, n) ]
  | _ -> if name = d.pair.length || name = d.pair.bytes then [] else [ (name, w) ]
