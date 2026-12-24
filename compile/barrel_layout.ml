(* What the image builder (barrel_image.ml) needs from one instance's
   lowering besides its code: Barrel_lower.result.layout, filled in at the
   end of Barrel_lower.lower. *)

type home = Reg of int | Page of int

type t = {
  homes : ((int * int) * home) list; (* (IR reg id, 16-bit word k) -> where it lives *)
  chans : int list; (* the code's channel index i -> the IR chan_id *)
  ports : (int list * int list * int option) list; (* the code's port k -> (tx pins, rx pins, clock pin), IR pin indexes *)
  tables : (int * int list) list; (* LDX tables: offset from [table_base], the words *)
}

(* LDX table words: [table_base + off] (Barrel_lower.mux) *)
let table_base = 0x200

let empty = { homes = []; chans = []; ports = []; tables = [] }
