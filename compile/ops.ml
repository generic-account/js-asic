(* What a RUN / IMM body reads and writes, and renaming its registers and
   flags (the expression lowering builds on virtual ones). *)
module I = Js_asic.Isa

(* Virtual registers and flags: indices from [virt] up. *)
let virt = 1000
let is_virt_reg = function I.R i -> i >= virt | _ -> false

(* Registers read, registers written, flags read, flags written. A window
   read (FSH, FSHP) reads A and A+1. *)
type eff = { r : I.reg list; w : I.reg list; fr : int list; fw : int list }

let next_reg = function I.R i -> [ I.R (i + 1) ] | _ -> []
let cond_flags (c : I.cond) = match c.src with I.Flag f -> [ f ] | _ -> []
let src_flags = function I.Flag f -> [ f ] | _ -> []
let loc_r = function I.Reg r -> ([ r ], []) | I.Flg f -> ([], [ f ])

let effects (b : I.body) =
  let e ?(r = []) ?(w = []) ?(fr = []) ?(fw = []) () = { r; w; fr; fw } in
  match b with
  | I.Run { c; op; _ } -> (
      let cf = cond_flags c in
      match op with
      | I.Nop -> e ~fr:cf ()
      | I.Add { d; a; b; _ } | I.Logic { d; a; b; _ } -> e ~r:[ a; b ] ~w:[ d ] ~fr:cf ()
      | I.Cmp { f; a; b; _ } -> e ~r:[ a; b ] ~fw:(Option.to_list f) ~fr:cf ()
      | I.Fsh { d; a; _ } -> e ~r:(a :: next_reg a) ~w:[ d ] ~fr:cf ()
      | I.Fshp { d; a; b; one; left; hi; _ } ->
          (* the bits D takes: a right shift's high word only from A+1, a
             left shift's low word only from A *)
          let win = if one then [ a ] else if hi && not left then next_reg a else if left && not hi then [ a ] else a :: next_reg a in
          e ~r:(b :: win) ~w:[ d ] ~fr:cf ()
      | I.Mux { d; a; b; pr; _ } -> e ~r:[ a; b ] ~w:[ d ] ~fr:(if pr = None then cf else []) ()
      | I.Bset { d; a; c = v; _ } -> e ~r:[ a ] ~w:[ d ] ~fr:(cf @ cond_flags v) ()
      | I.Btst { f; a; _ } -> e ~r:[ a ] ~fw:[ f ] ~fr:cf ()
      | I.Sel { d; a; b; _ } -> e ~r:[ a; b ] ~w:[ d ] ~fr:cf ()
      | I.Fop { f; x; y; _ } -> e ~fw:[ f ] ~fr:(cf @ src_flags x @ src_flags y) ()
      | I.Pop { d; _ } ->
          let w, fw = loc_r d in
          e ~w ~fw ~fr:cf ()
      | I.Push { a; _ } ->
          let r, fr = loc_r a in
          e ~r ~fr:(cf @ fr) ()
      | I.Drv _ -> e ~fr:cf ())
  | I.Imm { op; _ } -> (
      match op with
      | I.Iadd { d; a; _ } | I.Ilogic { d; a; _ } | I.Isel { d; a; _ } -> e ~r:[ a ] ~w:[ d ] ()
      | I.Icmp { f; a; _ } -> e ~r:[ a ] ~fw:(Option.to_list f) ()
      | I.Imux { d; a; sel; _ } -> e ~r:[ a ] ~w:[ d ] ~fr:(match sel with I.By c -> cond_flags c | I.Pr_ge _ -> []) ()
      | I.Ipush _ -> e ())
  | _ -> e ()

(* Rename registers ([fr]) and flags ([ff]) in a body. [fa]: A of a window
   op (FSH, FSHP), which may name the word before a value. *)
let map_body ?fa (fr : I.reg -> I.reg) (ff : int -> int) (b : I.body) =
  let fa = Option.value fa ~default:fr in
  let fc (c : I.cond) = match c.src with I.Flag f -> { c with src = I.Flag (ff f) } | _ -> c in
  let fs = function I.Flag f -> I.Flag (ff f) | s -> s in
  let fl = function I.Reg r -> I.Reg (fr r) | I.Flg f -> I.Flg (ff f) in
  match b with
  | I.Run ({ c; op; _ } as r) ->
      let op =
        match op with
        | I.Nop | I.Drv _ -> op
        | I.Add x -> I.Add { x with d = fr x.d; a = fr x.a; b = fr x.b }
        | I.Logic x -> I.Logic { x with d = fr x.d; a = fr x.a; b = fr x.b }
        | I.Cmp x -> I.Cmp { x with f = Option.map ff x.f; a = fr x.a; b = fr x.b }
        | I.Fsh x -> I.Fsh { x with d = fr x.d; a = fa x.a }
        | I.Fshp x -> I.Fshp { x with d = fr x.d; a = fa x.a; b = fr x.b }
        | I.Mux x -> I.Mux { x with d = fr x.d; a = fr x.a; b = fr x.b }
        | I.Bset x -> I.Bset { x with d = fr x.d; a = fr x.a; c = fc x.c }
        | I.Btst x -> I.Btst { x with f = ff x.f; a = fr x.a }
        | I.Sel x -> I.Sel { x with d = fr x.d; a = fr x.a; b = fr x.b }
        | I.Fop x -> I.Fop { x with f = ff x.f; x = fs x.x; y = fs x.y }
        | I.Pop x -> I.Pop { x with d = fl x.d }
        | I.Push x -> I.Push { x with a = fl x.a }
      in
      I.Run { r with c = fc c; op }
  | I.Imm ({ op; _ } as r) ->
      let op =
        match op with
        | I.Iadd x -> I.Iadd { x with d = fr x.d; a = fr x.a }
        | I.Ilogic x -> I.Ilogic { x with d = fr x.d; a = fr x.a }
        | I.Icmp x -> I.Icmp { x with f = Option.map ff x.f; a = fr x.a }
        | I.Imux x -> I.Imux { x with d = fr x.d; a = fr x.a; sel = (match x.sel with I.By c -> I.By (fc c) | s -> s) }
        | I.Isel x -> I.Isel { x with d = fr x.d; a = fr x.a }
        | I.Ipush _ -> op
      in
      I.Imm { r with op }
  | b -> b

(* The flag a body writes as its result, if it is a flag op that BR can
   fold into (CMP, BTST: C is free there; FOP and MUX take C as input). *)
let br_foldable (b : I.body) =
  match b with
  | I.Run { op = I.Cmp { f = Some f; _ }; _ } | I.Run { op = I.Btst { f; _ }; _ } -> Some f
  | _ -> None
