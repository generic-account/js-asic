(* The protocol library over the core (core.ml): the idioms the boards
   need (dsl/core/boards), as plain OCaml functions that return core
   statements. Nothing here has semantics of its own: what a function
   means is the statements it returns. From the study's prototype
   (docs/studies/dsl-core-src/lib.ml), adapted to core.ml. *)
open Core

(* ---- declarations ---- *)

let ids = ref 0
let fresh () = incr ids; !ids
let regs : reg list ref = ref []
let chans : chan list ref = ref []
let conds : cond list ref = ref []
let tables : table list ref = ref []

let reset () = ids := 0; regs := []; chans := []; conds := []; tables := []

let mk kind name w = if w < 1 || w > 16 then invalid_arg ("Lib: reg " ^ name ^ " width"); let r = { r_name = name; r_id = fresh (); r_width = w; r_kind = kind } in regs := r :: !regs; r
let var name w = mk `Var name w
let param name w = mk `Param name w
let result name w = mk `Result name w
let pin name = { p_name = name; p_id = fresh () }
let chan ?(depth = 16) ~to_host name = let c = { c_name = name; c_id = List.length !chans; to_host; depth } in chans := c :: !chans; c

let table name init = let t = { t_name = name; t_id = List.length !tables; t_len = Array.length init; t_init = Some init } in tables := t :: !tables; t

(* ---- expressions ---- *)

let ( +: ) a b = Op (Add, a, b)
let ( -: ) a b = Op (Sub, a, b)
let ( &: ) a b = Op (And, a, b)
let ( |: ) a b = Op (Or, a, b)
let ( ^: ) a b = Op (Xor, a, b)
let ( <<: ) a n = Op (Shl, a, K n)
let ( >>: ) a n = Op (Shr, a, K n)
let ( ==: ) a b = Op (Eq, a, b)
let ( <>: ) a b = Op (Ne, a, b)
let ( <: ) a b = Op (Ltu, a, b)
let bit x i = Ext (x, i, 1)
let r x = R x

(* ---- a param's range, checked at run time ----
   [require r ~lo ~hi e]: the transaction ends with fail code [e] unless
   lo <= r <= hi. The schedule check (core_time) learns r's bounds from
   these two branches (CMP / BLTUI on the param's word) where a run-time
   phase (a Rate's, a Clock_out's) or a deadline at a stamp plus r needs
   one: the owner's decision A (W5d), in place of a trusted registry hint.
   Put it first in each transaction that relies on it (a path's bounds
   start empty at each entry and each ON handler). *)
let require ?(lo = 0) ?(hi = 0xFFFF) r e =
  (if lo > 0 then [ If (Op (Ltu, R r, K lo), [ End (Some e) ], []) ] else [])
  @ if hi < 0xFFFF then [ If (Op (Geu, R r, K (hi + 1)), [ End (Some e) ], []) ] else []

(* ---- conditions: condition-unit entries (cond.ml) ---- *)

(* the LUT of f over (a, a', b, b'): bit {b' b a' a} *)
let lut f =
  let v = ref 0 in
  for i = 0 to 15 do
    if f (i land 1 = 1) (i land 2 = 2) (i land 4 = 4) (i land 8 = 8) then v := !v lor (1 lsl i)
  done;
  !v

let flag name = mk `Flag name 1

let entry ?b ?(mode = Plain) a f =
  let k = List.length !conds in
  let c = { k; a; b; lut = lut f; mode } in
  conds := c :: !conds;
  c

let rises p = entry (Spin p) (fun a a' _ _ -> a && not a')
let falls p = entry (Spin p) (fun a a' _ _ -> (not a) && a')
let is_high p = entry (Spin p) (fun a _ _ _ -> a)
let is_low p = entry (Spin p) (fun a _ _ _ -> not a)
(* both low, both high, ... : a function of two pins' levels *)
let levels2 p q f = entry ~b:(Spin q) (Spin p) (fun a _ b _ -> f a b)
(* an edge of p while q has a level (I2C START / STOP) *)
let edge_while p ~rising q ~level = entry ~b:(Spin q) (Spin p) (fun a a' b _ -> (if rising then a && not a' else (not a) && a') && b = level)
(* [stable_for c n]: entry c high for n cycles (now included: held n - 1) *)
let stable_for c n = entry (Sentry c.k) ~mode:(Held (n - 1)) (fun a _ _ _ -> a)

(* ---- waits ---- *)

(* wait for an edge from now on (edges are not remembered): clear, then wait *)
let wait_edge ?timeout c = [ Abort (`Cond c); Wait ([ (Fired c, None) ], timeout) ]
let wait_level ?timeout c = [ Wait ([ (Level c, None) ], timeout) ]
let within d l = Some (Within d, Some l)
(* a level for len cycles: segments of at most 4095 (a port times a
   Seg's length exactly to 4095), the last at least half the others *)
let hold_for pn ~level len =
  let k = (len + 4094) / 4095 in
  List.init k (fun i -> Put (pn, Seg { level; len = K ((len / k) + if i < len mod k then 1 else 0) }, None))
(* time passing with no pin change: a deadline-only wait (window: at least d) *)
let delay d = Wait ([], Some (Within d, None))

(* ---- line coders ---- *)

let coder ?(od = false) ?(idle = Released) ?(msb = false) ?start_on ?resync ?(hunt = false) ?read_from ?until ?follow ?(code = Linecoder.nrz) timing =
  { timing; code; od; idle; msb; start_on; resync; hunt; read_from; until; lanes = []; follow }

let rate a b = Rate { a; b; alt = None }
(* two pairs: a Word with [alt] runs at (a2, b2) (core.ml: the switch at
   the item before's last read; [on_one]: only after a 1 read there) *)
let rate2 ?(on_one = false) a b a2 b2 = Rate { a; b; alt = Some { a2; b2; on_one } }

(* ---- frames: the one grammar for both directions ---- *)

type fi =
  | F of reg * int (* a field: the low n bits of a reg *)
  | C of int * int (* a constant: sent; read and ignored *)
  | X of int * int * stmt list (* expect: a constant; read and compared, the steps on a difference *)

let width = function F (_, n) | C (_, n) | X (_, n, _) -> n

(* consecutive items in words of at most 16 bits, never splitting an item *)
let rec words acc cur n = function
  | [] -> List.rev (if cur = [] then acc else List.rev cur :: acc)
  | i :: rest ->
      let w = width i in
      if w > 16 then invalid_arg "Lib.words: an item over 16 bits (split it)";
      if n + w > 16 then words (List.rev cur :: acc) [ i ] w rest else words acc (i :: cur) (n + w) rest

(* a word's value: the first item first on the wire (LSB first: low bits; MSB first: high bits) *)
let word_value ~msb items =
  let total = List.fold_left (fun s i -> s + width i) 0 items in
  let _, parts =
    List.fold_left
      (fun (off, acc) i ->
        let w = width i in
        let sh = if msb then total - off - w else off in
        let v = match i with F (x, n) -> if n = x.r_width then R x else Ext (R x, 0, n) | C (c, _) | X (c, _, _) -> K c in
        let v = match v with K c -> K (c lsl sh) | v -> if sh = 0 then v else Op (Shl, v, K sh) in
        (off + w, v :: acc))
      (0, []) items
  in
  let consts, exprs = List.partition (function K _ -> true | _ -> false) parts in
  let k = List.fold_left (fun a -> function K c -> a lor c | _ -> a) 0 consts in
  match (List.rev exprs, k) with
  | [], k -> K k
  | e :: es, 0 -> List.fold_left (fun a b -> Op (Or, a, b)) e es
  | e :: es, k -> Op (Or, List.fold_left (fun a b -> Op (Or, a, b)) e es, K k)

let tx_word ?(check = `No) ?(last = false) ?(alt = false) v n = Word { v; n = K n; drive = true; read = false; check; rep = false; last; raw = false; alt }
let rx_word ?(rep = false) ?(last = false) ?(alt = false) n = Word { v = K 0; n = K n; drive = false; read = true; check = `No; rep; last; raw = false; alt }
(* a shadow word (core.ml): the expected [v] runs as a sent word's cells,
   undriven; each read that differs sets mis; with [read] the reads are a result *)
let shadow_word ?(read = false) ?(last = false) ?(alt = false) v n = Word { v; n = K n; drive = false; read; check = `Mon; rep = false; last; raw = false; alt }
(* a word that neither drives nor reads: it keeps the grid (a later item queues behind it) *)
let skip_word ?(last = false) n = Word { v = K 0; n = K n; drive = false; read = false; check = `No; rep = false; last; raw = false; alt = false }

(* ---- tport 7: two rate pairs and shadow words (general; CAN FD's BRS
   and TDC use them) ---- *)

(* a rate-switching frame: an item at the coder's second pair (Rate's
   alt); [switch_from k] puts the items from the k-th on there. The switch
   is at the last read of the item before (core.ml) *)
let at_alt it = match it with Word w -> Word { w with alt = true } | Seg _ -> it
let switch_from k items = List.mapi (fun i it -> if i >= k then at_alt it else it) items

(* an echo compare: the word another pin sends, expected on this port (a
   shadow word: run as sent, undriven, each read compared: mis on a
   difference; with [read] its reads are a result) *)
let echo ?(read = false) it =
  match it with Word w -> Word { w with drive = false; read; check = `Mon; rep = false } | Seg _ -> invalid_arg "Lib.echo: a segment"

(* a process from its declarations (the refs above) and transactions *)
let proc name pins f =
  reset ();
  let trs = f () in
  { pr_name = name; regs = List.rev !regs; chans = List.rev !chans; pins; conds = List.rev !conds; tables = List.rev !tables; transactions = trs }

(* send: one Put a word *)
let send ?(check = `No) ?(last = false) ~msb pn items =
  let ws = words [] [] 0 items in
  List.mapi (fun i w -> Put (pn, tx_word ~check ~last:(last && i = List.length ws - 1) (word_value ~msb w) (List.fold_left (fun s i -> s + width i) 0 w), None)) ws

(* receive into [tmp]: the read words queued one ahead of their Get; each
   word's items stored (a lone full-width field straight into its reg)
   and compared *)
let receive ~msb ~tmp pn items =
  let ws = Array.of_list (words [] [] 0 items) in
  let n = Array.length ws in
  let bits w = List.fold_left (fun s i -> s + width i) 0 w in
  let take w =
    let total = bits w in
    match w with
    | [ F (x, k) ] when k = total -> [ Get (pn, x, total) ]
    | _ ->
        let _, st =
          List.fold_left
            (fun (off, acc) i ->
              let k = width i in
              let lsb = if msb then total - off - k else off in
              let s = match i with F (x, _) -> [ Set (x, Ext (R tmp, lsb, k)) ] | C _ -> [] | X (c, _, els) -> [ If (Op (Ne, Ext (R tmp, lsb, k), K c), els, []) ] in
              (off + k, acc @ s))
            (0, []) w
        in
        Get (pn, tmp, total) :: st
  in
  let put i = Put (pn, rx_word (bits ws.(i)), None) in
  if n = 0 then []
  else
    (put 0 :: (if n > 1 then [ put 1 ] else []))
    @ List.concat (List.init n (fun i -> take ws.(i) @ if i + 2 < n then [ put (i + 2) ] else []))

(* a CRC over fields (<= 8 bits a step); hi: a wide CRC's high half *)
let crc_over ?hi st spec items =
  let crc x n = Crc (st, hi, spec, x, n) in
  List.concat_map
    (function
      | F (x, n) -> if n <= 8 then [ crc (R x) n ] else [ crc (R x) 8; crc (Ext (R x, 8, n - 8)) (n - 8) ]
      | C (c, n) | X (c, n, _) -> if n <= 8 then [ crc (K c) n ] else [ crc (K (c land 0xFF)) 8; crc (K (c lsr 8)) (n - 8) ])
    items

(* ---- UART characters (chars ~parity:`Even ~stop:1, 8 data bits) ---- *)

(* start 0, data LSB first, even parity, stop 1: an 11-bit word *)
let char_word byte = Op (Or, Op (Shl, R byte, K 1), Op (Or, Op (Shl, Par (R byte), K 9), K 0x400))

(* ---- the host's byte packing, the thread's side (Host_bytes) ---- *)

(* blocks [name ^ "_frame"], [name ^ "_lo"], [name ^ "_hi"]: pop a frame
   of Host_bytes.pack's form from [ch] and run [body] with each byte in
   [byte] (8 bits) in order, then the next frame; [count], [word]: 16-bit
   vars *)
let unpack_bytes ~name ch ~count ~word ~byte body =
  let next l = [ Set (count, Op (Sub, R count, K 1)); If (Op (Eq, R count, K 0), [ Goto (name ^ "_frame") ], [ Goto l ]) ] in
  [ { name = name ^ "_frame"; body = [ Pop (ch, count); If (Op (Eq, R count, K 0), [ Goto (name ^ "_frame") ], []) ] };
    { name = name ^ "_lo"; body = (Pop (ch, word) :: Set (byte, Ext (R word, 0, 8)) :: body) @ next (name ^ "_hi") };
    { name = name ^ "_hi"; body = (Set (byte, Ext (R word, 8, 8)) :: body) @ next (name ^ "_lo") } ]
