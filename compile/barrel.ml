(* An image member's compiled code (the core compiler's:
   compile/core/core_barrel.ml), as the image builder (barrel_image.ml)
   takes it: the lowered code (Barrel_lower.result), its ISA A words and
   the slots its schedule check gives. *)
module B = Js_asic.Bisa
module L = Barrel_lower

type inst = {
  board : string;
  name : string;
  process : string;
  lowered : L.result option;
  error : string option;
  a_words : int;
  slots_a : int option;
  alone_a : int option; (* what an image runs it with when slots_a is None *)
  roundtrip : string list; (* words that do not decode to themselves *)
  unchecked : string option; (* slots_a None, the image runs it at alone_a anyway, its schedule check failed at every count: why (corec, the image's gaps, e2e's note; its certificate says slots none) *)
}

(* words that do not decode to themselves (or do not encode) *)
let roundtrip_a (ops : B.op array) =
  Array.to_list ops
  |> List.filter_map (fun o ->
         match B.encode_a o with
         | exception Invalid_argument m -> Some (B.show o ^ ": " ^ m)
         | w -> if B.encode_a (B.decode_a w) <> w then Some (B.show o) else None)

(* instances that share code: the same process, op for op, with no host
   channels, condition entries or soft flags (their numbers are in the
   code), the same tables *)
let code_key (i : inst) =
  match i.lowered with
  | Some r when r.L.layout.chans = [] && r.layout.conds = [] && r.layout.flags = 0 -> Some (i.process, (Barrel_code.layout_a r.code).a_ops, r.layout.tables)
  | _ -> None
