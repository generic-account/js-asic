(* The line coder (docs/studies/linecode.md section 1, linecode-2.md
   design S): the one executable definition of the coder step, the codes
   as values, the compiler's checks and the bank packing.

   - [Step (C)]: the step (cstep) of one cell, over any Hardcaml.Comb.S.
     tport.ml uses it over Signal; [tx_cell] / [rx_cell] below are the
     same functor over Bits (the reference the interpreter, the tests and
     the ghost use). There is no other copy of the step.
   - The row format (the bank's word): entry e = {y 0, z 1, t 2, n 3..},
     sb = the state bits (3 at R = 8), ew = sb + 3; row = {end 2ew, e1
     2ew-1:ew, e0 ew-1:0}: 13 bits at R = 8.
   - The port's coder config (tport x15, [port_word]): 0 on, 1 din, 2
     dout, 3 inv, 10:8 base (bits 7:4 free: tport 5 retired the carrier
     and the violation end; the core has neither).

   The step, per cell, with row = bank[s] (kr = y0 == y1, kt = kr & z0 ==
   z1):
   - TX: x = kt ? y0 : d ^ (din & pl) (d the word's head bit);
   - RX: c' = c ^ inv ^ (dout & pl), x = kr ? c' : (y1 == c');
   - level = e_x.y ^ (dout & pl) ^ inv, aux = e_x.z ^ (dout & pl) ^ inv;
   - take (TX consume, RX emit) = e_x.t, bit = x ^ (din & pl);
   - mis = RX & kr & (c' != y0); next s = e_x.n; pl' = TX ? level ^ inv :
     c ^ inv;
   - need = ~kt (the cell needs a data bit), stop = need | end; a row's
     [flags] {need 1, end 0}: the chip computes them once for the bank
     (tport's bank_f), Port_spec from the row.
   - raw (bypass): the cell is the data bit (din, dout, inv apply), aux
     its complement, take = 1, next s = base, need = 1. *)

(* ---- the step: one definition, over any Comb ---- *)

let sb_of_rows r = if r > 8 then 4 else if r > 4 then 3 else 2
let entry_w ~sb = sb + 3
let row_w ~sb = (2 * entry_w ~sb) + 1

module Step (C : Hardcaml.Comb.S) = struct
  open C

  type out =
    { lvl : C.t (* the pin's level (after inv) *)
    ; aux : C.t (* the aux pin's level (after inv) *)
    ; take : C.t (* TX: the head bit is consumed; RX: a bit is emitted *)
    ; bit : C.t (* RX: the bit emitted *)
    ; mis : C.t (* RX: a violation (a constant row read at the other level) *)
    ; nxt : C.t (* the next state (sb bits) *)
    ; need : C.t (* this cell needs a data bit (a data row, or raw) *)
    ; stop : C.t (* a frame with no bits left ends before this cell *)
    ; pl_n : C.t (* the next pl: this cell's level before inv *)
    ; cr : C.t (* RX: the cell c' (after inv and dout), what a hunt compares *)
    }

  let e0 ~sb row = select row (entry_w ~sb - 1) 0
  let e1 ~sb row = select row ((2 * entry_w ~sb) - 1) (entry_w ~sb)
  let row_end ~sb row = bit row (2 * entry_w ~sb)

  (* a row is constant for the reader (kr) and for the sender (kt: z too) *)
  let rconst ~sb row = bit (e0 ~sb row) 0 ==: bit (e1 ~sb row) 0
  let tconst ~sb row = rconst ~sb row &: (bit (e0 ~sb row) 1 ==: bit (e1 ~sb row) 1)

  (* a row's {need 1, end 0}: a TX cell of this row needs a data bit; the
     row ends a frame *)
  let flags ~sb row = ~:(tconst ~sb row) @: row_end ~sb row

  let step ~sb ~row ~tx ~bypass ~d ~c ~pl ~din ~dout ~inv ~base =
    let ew = entry_w ~sb in
    let e0 = e0 ~sb row
    and e1 = e1 ~sb row in
    let y0 = bit e0 0
    and y1 = bit e1 0 in
    let kr = rconst ~sb row in
    let kt = tconst ~sb row in
    let dp = d ^: (din &: pl)
    and op = dout &: pl in
    let cr = c ^: inv ^: op in
    let xrx = cr ^: (~:kr &: ~:y1) in
    let xtx = mux2 kt y0 dp in
    let x = mux2 tx xtx xrx in
    let e = mux2 x e1 e0 in
    let lv = mux2 bypass dp (bit e 0) ^: op in
    let lvl = lv ^: inv in
    { lvl
    ; aux = mux2 bypass ~:lvl (bit e 1 ^: op ^: inv)
    ; take = bypass |: bit e 2
    ; bit = mux2 bypass cr xrx ^: (din &: pl)
    ; mis = ~:bypass &: ~:tx &: kr &: (y0 ^: cr)
    ; nxt = mux2 bypass base (select e (ew - 1) 3)
    ; need = bypass |: ~:kt
    ; stop = bypass |: ~:kt |: row_end ~sb row
    ; pl_n = mux2 tx lv (c ^: inv)
    ; cr
    }
  ;;
end

(* ---- codes as values ---- *)

type entry = { y : bool; z : bool; t : bool; n : int }
type aux = Off | Comp | Zout (* aux pin: none, ~pin (a differential pair), the entry's z *)

type t = {
  name : string;
  din : bool; (* TX: x = d ^ the previous cell's level; RX: bit = x ^ it (CAN: the table sees changes) *)
  dout : bool; (* TX: level = y ^ previous level; RX: c' = c ^ previous cell *)
  aux : aux;
  inv : bool; (* the wire is the complement of everything the port drives and reads (segments and idle too) *)
  m : int; (* the state at a hunt's match *)
  ends : int; (* a frame's cells after its last bit run until a data cell or this state (-1: none) *)
  tab : entry array array; (* tab.(s).(x), s < states *)
  base : int; (* the state a fresh start takes (the port's base: its code's first row in the bank) *)
  rx_only : bool; (* a receive table (a hunt before the code): no TX checks; never sent *)
}

let states c = Array.length c.tab
let konst r = r.(0).y = r.(1).y

(* the port's coder state: s and the previous cell's level (din, dout), before inv *)
type st = { s : int; pl : bool }

(* fresh (from idle, after a segment or a raw word): the base state, the line's level (before inv) as the previous cell *)
let fresh c ~level = { s = c.base; pl = level }
let ( ^^ ) a b = a <> b

(* the hardware's view of a code: aux is always z ^ (dout & pl) ^ inv, so a
   code without a pin pair gets z = ~y (then the sender's constant rows are
   the reader's, and a Comp aux is the pin's complement) *)
let to_hw c = match c.aux with
  | Zout -> c
  | Off | Comp -> { c with aux = Zout; tab = Array.map (Array.map (fun e -> { e with z = not e.y })) c.tab }

(* the bank and port words (sb state bits): entry {n, t, z, y}, row {end, e1, e0} *)
let entry_word (x : entry) = Bool.to_int x.y lor (Bool.to_int x.z lsl 1) lor (Bool.to_int x.t lsl 2) lor (x.n lsl 3)
let row_word ~sb (r : entry array) endf = entry_word r.(0) lor (entry_word r.(1) lsl entry_w ~sb) lor (Bool.to_int endf lsl (2 * entry_w ~sb))

(* tport x15 *)
let xc_on = 0
let xc_din = 1
let xc_dout = 2
let xc_inv = 3
let xc_base = 8 (* sb bits *)

let port_word c =
  1 lor (Bool.to_int c.din lsl xc_din) lor (Bool.to_int c.dout lsl xc_dout) lor (Bool.to_int c.inv lsl xc_inv) lor (c.base lsl xc_base)

(* the step over Bits, on a code alone or packed (its tab the whole bank) *)
module B = Step (Hardcaml.Bits)

let sb_of c = sb_of_rows (states c)

let row_bits c s =
  let sb = sb_of c in
  let c = to_hw c in
  Hardcaml.Bits.of_int ~width:(row_w ~sb) (row_word ~sb c.tab.(s) (s = c.ends))

let cell ~tx ~raw c st ~d ~cell =
  let module Bt = Hardcaml.Bits in
  let sb = sb_of c in
  let b = Bt.of_bool in
  B.step ~sb ~row:(row_bits c st.s) ~tx:(b tx) ~bypass:(b raw) ~d:(b d) ~c:(b cell) ~pl:(b st.pl) ~din:(b c.din) ~dout:(b c.dout)
    ~inv:(b c.inv) ~base:(Bt.of_int ~width:sb c.base)

let st_of (o : B.out) = { s = Hardcaml.Bits.to_int o.nxt; pl = Hardcaml.Bits.to_bool o.pl_n }

(* TX, one cell: (level, aux, take, next state); the level and aux at E_change, take and state at E_read *)
let tx_cell ?(raw = false) c st ~d =
  let o = cell ~tx:true ~raw c st ~d ~cell:false in
  let tb = Hardcaml.Bits.to_bool in
  (tb o.lvl, tb o.aux, tb o.take, st_of o)

(* RX, one cell read: (the bit emitted, if any; a violation; next state) *)
let rx_cell ?(raw = false) c st ~cell:cl =
  let o = cell ~tx:false ~raw c st ~d:false ~cell:cl in
  let tb = Hardcaml.Bits.to_bool in
  ((if tb o.take then Some (tb o.bit) else None), tb o.mis, st_of o)

(* a data cell needs a bit; a constant cell belongs to the word before,
   unless the frame ends there (its last bit sent, an end row) *)
let needs c st = Hardcaml.Bits.to_bool (cell ~tx:true ~raw:false c st ~d:false ~cell:false).need
let frame_end c st = Hardcaml.Bits.to_bool (cell ~tx:true ~raw:false c st ~d:false ~cell:false).stop

(* a frame from fresh: its cells (level, aux); constant cells after the last bit included *)
let encode ?(level = false) ?(st0 = None) c bits =
  let rec go st bits acc =
    if bits = [] && (frame_end c st && acc <> [] || needs c st) then (List.rev acc, st)
    else if List.length acc > 100_000 then failwith (c.name ^ ": no end")
    else
      let d = match bits with b :: _ -> b | [] -> false in
      let lvl, aux, take, st' = tx_cell c st ~d in
      go st' (if take then List.tl bits else bits) ((lvl, aux) :: acc)
  in
  go (match st0 with Some s -> s | None -> fresh c ~level) bits []

let decode ?(level = false) ?(st0 = None) c cells =
  let st, bits, viol =
    List.fold_left
      (fun (st, bits, v) cell ->
        let b, vi, st' = rx_cell c st ~cell in
        (st', (match b with Some b -> b :: bits | None -> bits), if vi then v + 1 else v))
      ((match st0 with Some s -> s | None -> fresh c ~level), [], 0)
      cells
  in
  (List.rev bits, viol, st)

let levels cells = List.map fst cells

(* a hunt (tport hs with the coder) compares the cells c' (after inv and
   dout), not the bits. For a code of one cell a bit (its base row a data
   row whose entries both take and go back to the base; no din) the cell
   of bit d is d xor [hunt_flip]: a pattern of bits is its pattern of
   cells xor that (in every position). None: no such code (the hunt's
   pattern is not a bit pattern; use [hunt] rows instead). *)
let hunt_flip c =
  let h = to_hw c in
  let r = h.tab.(h.base) in
  if c.din || Array.exists (fun e -> (not e.t) || e.n <> h.base) r then None
  else Some ((not (r.(0).y = r.(1).y)) && not r.(1).y)

(* ---- the compiler's checks ---- *)

(* TX's constant row (the step's kt, on the hardware view) *)
let tkonst c r = konst r && (c.aux <> Zout || r.(0).z = r.(1).z)

(* W1 states <= max; W2 a constant cell takes only a bit it shows (one a
   data cell before it peeked); W3 every cycle of TX's graph takes (no
   endless constant / peeking cells). W2 is what makes the reader the
   encoder's inverse. *)
let check ?(max_states = 8) c =
  let ns = states c in
  let errs = ref [] in
  let err fmt = Printf.ksprintf (fun s -> errs := s :: !errs) fmt in
  if ns > max_states then err "%d states > %d" ns max_states;
  Array.iteri (fun s r -> Array.iter (fun e -> if e.n < 0 || e.n >= ns then err "state %d: next %d" s e.n) r) c.tab;
  let seen = Hashtbl.create 16 in
  let rec walk (s, kb) =
    if not (Hashtbl.mem seen (s, kb)) then begin
      Hashtbl.add seen (s, kb) ();
      let r = c.tab.(s) in
      if tkonst c r then begin
        let ey = r.(Bool.to_int r.(0).y) in
        if ey.t && kb <> Some r.(0).y then err "state %d: a constant cell takes a bit it does not show" s;
        walk (ey.n, if ey.t then None else kb)
      end
      else
        List.iter
          (fun x -> if kb = None || kb = Some x then let e = r.(Bool.to_int x) in walk (e.n, if e.t then None else Some x))
          [ false; true ]
    end
  in
  if not c.rx_only then begin
    walk (c.base, None);
    if c.m >= 0 && c.m < ns then walk (c.m, None)
  end;
  let succ s =
    let r = c.tab.(s) in
    let es = if tkonst c r then [ r.(Bool.to_int r.(0).y) ] else [ r.(0); r.(1) ] in
    List.filter_map (fun e -> if e.t then None else Some e.n) es
  in
  let color = Array.make ns 0 in
  let rec dfs s =
    if color.(s) = 1 then err "a cycle without a take through state %d" s
    else if color.(s) = 0 then (
      color.(s) <- 1;
      List.iter dfs (succ s);
      color.(s) <- 2)
  in
  let reach = Array.make ns false in
  let rec mark s = if not reach.(s) then (reach.(s) <- true; Array.iter (fun e -> mark e.n) c.tab.(s)) in
  if not c.rx_only then (mark c.base; if c.m >= 0 && c.m < ns then mark c.m);
  for s = 0 to ns - 1 do if reach.(s) && s >= 0 then dfs s done;
  if c.m < 0 || c.m >= ns then err "match state %d" c.m;
  if c.ends >= ns then err "end state %d" c.ends;
  List.rev !errs

(* cells a data bit takes, min and max over TX's paths from a take to the
   next (the checker's due / deposit bounds) *)
let cells_per_bit c =
  let memo = Hashtbl.create 16 in
  let rec dist ?(depth = 0) s =
    if depth > 64 then failwith (c.name ^ ": a cycle without a take") else
    match Hashtbl.find_opt memo s with
    | Some v -> v
    | None ->
      let r = c.tab.(s) in
      let es = if tkonst c r then [ r.(Bool.to_int r.(0).y) ] else [ r.(0); r.(1) ] in
      let ds = List.map (fun e -> if e.t then (1, 1) else let a, b = dist ~depth:(depth + 1) e.n in (a + 1, b + 1)) es in
      let v = (List.fold_left (fun a (x, _) -> min a x) max_int ds, List.fold_left (fun a (_, y) -> max a y) 0 ds) in
      Hashtbl.add memo s v;
      v
  in
  let starts = List.concat_map (fun r -> List.filter_map (fun e -> if e.t then Some e.n else None) (Array.to_list r)) (Array.to_list c.tab) in
  let lo = ref max_int and hi = ref 0 in
  List.iter (fun s -> let a, b = dist s in lo := min !lo a; hi := max !hi b) (List.sort_uniq compare starts);
  (!lo, !hi)

(* ---- the library ---- *)

let e ?(z = false) y t n = { y; z; t; n }
let mk ?(din = false) ?(dout = false) ?(aux = Off) ?(m = 0) ?(ends = -1) name tab = { name; din; dout; aux; inv = false; m; ends; tab; base = 0; rx_only = false }
let of_fun ?din ?dout ?aux ?m ?ends name ~states f = mk ?din ?dout ?aux ?m ?ends name (Array.init states (fun s -> [| f s false; f s true |]))
let const ?z y n = [| e ?z y false n; e ?z y false n |]

let nrz = mk "nrz" [| [| e false true 0; e true true 0 |] |]

(* every level the other one on the wire (the port's inv bit) *)
let inverted c = { c with name = c.name ^ " inverted"; inv = not c.inv }

(* NRZI: a 0 changes the level (USB, HDLC); NRZ-M: a 1 does *)
let flip_y c = { c with tab = Array.map (fun r -> let f = Array.map (fun en -> { en with y = not en.y }) r in if konst r then [| f.(1); f.(0) |] else f) c.tab }
let nrzi_of c = if c.dout then invalid_arg "nrzi_of: twice" else { (flip_y c) with name = "nrzi " ^ c.name; dout = true }
let nrzm_of c = if c.dout then invalid_arg "nrzm_of: twice" else { c with name = "nrzm " ^ c.name; dout = true }
let nrzi = nrzi_of nrz
let nrzm = nrzm_of nrz

(* IEEE 802.3: 1 = low then high; re-aligns on a violation *)
let manchester =
  mk "manchester"
    [| [| e true false 1; e false false 2 |]
     ; [| e false true 0; e false false 1 |]
     ; [| e true false 2; e true true 0 |] |]

let manchester_ii = { (inverted manchester) with name = "manchester II" }
let biphase_mark = mk ~dout:true ~ends:0 "biphase mark" [| const true 1; [| e false true 0; e true true 0 |] |]
let biphase_space = mk ~dout:true ~ends:0 "biphase space" [| const true 1; [| e true true 0; e false true 0 |] |]
let diff_manchester = mk ~dout:true "diff manchester" [| [| e true true 1; e false true 1 |]; const true 0 |]

let miller =
  mk ~dout:true ~ends:3 "miller"
    [| [| e true true 1; e false true 2 |]; const false 0; const true 3; const false 4; [| e false true 0; e true true 3 |] |]

(* bit stuffing: after k ones a 0 (USB k = 6, HDLC k = 5); [flag]: HDLC's *)
let stuff_ones ?(flag = false) ~k ~m name ~zero ~one =
  let ns = k + 1 + if flag then 1 else 0 in
  let tab =
    Array.init ns (fun r ->
        if r < k then [| e zero true 0; e one true (r + 1) |]
        else if r = k then
          let viol = if flag then k + 1 else 0 in
          if zero then [| e zero false viol; e zero false 0 |] else [| e zero false 0; e zero false viol |]
        else if zero then [| e zero false r; e zero false 0 |] else [| e zero false 0; e zero false r |])
  in
  (name, tab, m)

let usb = let n, t, m = stuff_ones ~k:6 ~m:1 "usb" ~zero:true ~one:false in mk ~dout:true ~aux:Comp ~m n t
let hdlc_nrz = let n, t, m = stuff_ones ~flag:true ~k:5 ~m:0 "hdlc" ~zero:false ~one:true in mk ~m n t
let hdlc_nrzi = let n, t, m = stuff_ones ~flag:true ~k:5 ~m:0 "hdlc nrzi" ~zero:true ~one:false in mk ~dout:true ~m n t

(* CAN: din (x = a change), dout (y = a change): after 5 equal bits a change *)
let can =
  mk ~din:true ~dout:true "can"
    (Array.init 6 (fun r ->
         if r = 0 then [| e false true 1; e true true 1 |]
         else if r < 5 then [| e false true (r + 1); e true true 1 |]
         else [| e true false 1; e true false 1 |]))

let ws2812 = mk ~ends:0 "ws2812" [| const true 1; [| e false true 2; e true true 2 |]; const false 0 |]

let dshot =
  mk ~ends:0 "dshot"
    [| const true 1; const true 2; const true 3; [| e false false 4; e true false 4 |]; [| e false false 5; e true false 5 |]
     ; [| e false true 6; e true true 6 |]; const false 7; const false 0 |]

let nec = mk ~ends:1 "nec" [| const true 1; const false 2; [| e true true 1; e false true 3 |]; const false 0 |]
let sirc = mk ~ends:0 "sirc" [| const true 1; [| e false true 0; e true true 2 |]; const false 0 |]
let dcc = mk ~ends:0 "dcc" [| const true 1; [| e true true 2; e false true 0 |]; const false 3; const false 0 |]
let joybus = mk ~ends:0 "joybus" [| const false 1; [| e false true 3; e true true 2 |]; const true 4; const false 4; const true 0 |]
let peci = mk ~ends:0 "peci" [| const true 1; [| e false true 3; e true true 2 |]; const true 4; const false 4; const false 0 |]
let knx = mk "knx" [| [| e false true 1; e true true 1 |]; const true 2; const true 0 |]

(* pin pairs (aux = the entry's z) *)
let arinc = mk ~aux:Zout "arinc 429" [| [| e ~z:true false true 1; e ~z:false true true 1 |]; const ~z:false false 0 |]

let spacewire =
  of_fun ~aux:Zout "spacewire" ~states:4 (fun s x ->
      let dp = s land 1 = 1 and sp = s land 2 = 2 in
      let sn = sp ^^ (x = dp) in
      e ~z:sn x true ((Bool.to_int x) lor (Bool.to_int sn lsl 1)))

let ami =
  of_fun ~aux:Zout "ami" ~states:4 (fun s x ->
      let p = s land 1 = 1 and second = s land 2 = 2 in
      if second then e false false (Bool.to_int p)
      else if x then e ~z:p (not p) true (2 lor Bool.to_int (not p))
      else e false true (2 lor Bool.to_int p))

(* AS-i APM on a pin pair: the Manchester wave's rises pulse +, falls pulse - *)
let apm =
  mk ~aux:Zout "as-i apm"
    [| [| e ~z:false true false 3; e ~z:false false false 2 |]
     ; [| e ~z:false false false 3; e ~z:true false false 2 |]
     ; [| e ~z:false true true 1; e ~z:false true true 1 |]
     ; [| e ~z:true false true 0; e ~z:true false true 0 |] |]

(* a hunt before a code (receive only): the KMP automaton of a cell
   pattern (in the reader's c' domain) as data rows that take nothing,
   after the code's rows; the match goes to the code's start *)
let hunt ~pattern c =
  let p = Array.of_list pattern and k = List.length pattern in
  let n0 = states c in
  let next j v =
    let w = Array.append (Array.sub p 0 j) [| v |] in
    let lw = Array.length w in
    let rec try_len l = if l = 0 then 0 else if Array.sub w (lw - l) l = Array.sub p 0 l then l else try_len (l - 1) in
    try_len (min lw k)
  in
  let row j =
    Array.init 2 (fun xi ->
        let v = xi = 1 in
        let j' = next j v in
        { y = v; z = not v; t = false; n = (if j' = k then c.base else n0 + j') })
  in
  { c with name = c.name ^ " (hunt)"; tab = Array.append c.tab (Array.init k row); base = n0; rx_only = true }

(* 10BASE-T: Manchester sent; received after a hunt for the SFD's end *)
let eth_tx = { manchester with name = "10base-t tx" }
let eth_rx = hunt ~pattern:[ false; true; false; true ] { manchester with name = "10base-t rx" }

(* the image's codes in one bank of [rows]: each code's rows at an offset
   (a code whose rows begin another's shares them); each code comes back
   over the whole bank, its base, ends and m moved; the per-row end flags *)
let pack ~rows cs =
  let bank = ref [||] in
  let place c =
    let c = to_hw c in
    let n = states c in
    let shift off e = { e with n = e.n + off } in
    let fits off = off + n <= Array.length !bank && Array.for_all (fun x -> x) (Array.init n (fun i -> !bank.(off + i) = Array.map (shift off) c.tab.(i))) in
    let rec find off = if off + n > Array.length !bank then None else if fits off then Some off else find (off + 1) in
    let off = match find 0 with
      | Some o -> o
      | None ->
        let o = Array.length !bank in
        bank := Array.append !bank (Array.map (Array.map (shift o)) c.tab); o in
    (c, off)
  in
  let order = List.stable_sort (fun (_, a) (_, b) -> compare (states b) (states a)) (List.mapi (fun i c -> (i, c)) cs) in
  let placed = List.map (fun (i, c) -> (i, place c)) order |> List.sort compare |> List.map snd in
  let tab = !bank in
  if Array.length tab > rows then failwith (Printf.sprintf "pack: the codes need %d rows, the bank has %d" (Array.length tab) rows);
  let endf = Array.make (Array.length tab) false in
  let cs' = List.map (fun (c, off) ->
      if c.ends >= 0 then endf.(c.ends + off) <- true;
      { c with tab; base = c.base + off; ends = (if c.ends >= 0 then c.ends + off else -1); m = c.m + off }) placed in
  (* the bank's end flags are per row: a code must not reach another's end row *)
  List.iter (fun c ->
      let seen = Array.make (Array.length tab) false in
      let rec mark s = if not seen.(s) then (seen.(s) <- true; Array.iter (fun e -> mark e.n) tab.(s)) in
      mark c.base;
      if c.m >= 0 then mark c.m;
      Array.iteri (fun r f -> if f && seen.(r) && r <> c.ends then
        failwith (Printf.sprintf "pack: %s reaches row %d, another code's end" c.name r)) endf) cs';
  (tab, endf, cs')

(* the bank's words (row r = [row_word]), R of them (unused rows 0) *)
let bank_words ~rows (tab, endf) =
  let sb = sb_of_rows rows in
  List.init rows (fun r -> if r < Array.length tab then row_word ~sb tab.(r) endf.(r) else 0)
