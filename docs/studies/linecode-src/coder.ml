(* The line coder (docs/studies/linecode.md): the executable reference of
   the port's coder (the semantics coder.v implements), the library that
   builds coders, the compiler's checks (well-formed, states, cells a bit),
   and tests: decode (encode bits) = bits on random frames for every code,
   the cells against independent reference encoders (USB, HDLC, CAN, IEEE
   802.3 Manchester, S/PDIF BMC, WS2812, NEC, DCC, ARINC 429, SpaceWire),
   stuff errors and flags found, and the vectors for coder.v's testbench.
   Prototype; nothing in the build uses it. Run: ocaml coder.ml [vecdir]. *)

(* ---- the coder: din -> table -> dout -> pin (and aux) ---- *)

type entry = { y : bool; z : bool; t : bool; n : int }
type aux = Off | Comp | Zout (* aux pin: none, ~pin (a differential pair), the entry's z *)

type t = {
  name : string;
  din : bool; (* TX: x = d ^ the previous cell's level; RX: bit = x ^ it (CAN: the table sees changes) *)
  dout : bool; (* TX: level = y ^ previous level; RX: c' = c ^ previous cell *)
  aux : aux;
  inv : bool; (* the wire is the complement of everything the port drives and reads (segments and idle too) *)
  m : int; (* the state at a hunt's match *)
  ends : int; (* a frame's cells after its last bit run until a data cell or this state *)
  tab : entry array array; (* tab.(s).(x), s < states *)
  base : int; (* the state a fresh start takes (shared.v: the port's base, its code's first row in the bank) *)
  rx_only : bool; (* a receive table (a hunt before the code): no TX checks; never sent *)
}

let states c = Array.length c.tab
let konst r = r.(0).y = r.(1).y

(* the port's coder state: s and the previous cell's level (din, dout), before inv *)
type st = { s : int; pl : bool }

(* fresh (from idle, after a segment or a raw word): the base state, the line's level as the previous cell *)
let fresh c ~level = { s = c.base; pl = level }
let ( ^^ ) a b = a <> b

(* TX, one cell: the level (at E_change), and at E_read the take and the state *)
(* TX's constant row: the same cell (pin, and aux z) for both bits *)
let tkonst c r = konst r && (c.aux <> Zout || r.(0).z = r.(1).z)

let tx_cell c st ~d =
  let r = c.tab.(st.s) in
  let x = if tkonst c r then r.(0).y else d ^^ (c.din && st.pl) in
  let e = r.(Bool.to_int x) in
  let lvl = e.y ^^ (c.dout && st.pl) in
  let aux = match c.aux with Off -> false | Comp -> not lvl | Zout -> e.z ^^ (c.dout && st.pl) in
  (lvl ^^ c.inv, aux ^^ c.inv, e.t, { s = e.n; pl = lvl })

(* RX, one cell read: the bit emitted (if any), a violation, the state *)
let rx_cell c st ~cell =
  let cell = cell ^^ c.inv in
  let r = c.tab.(st.s) in
  let c' = cell ^^ (c.dout && st.pl) in
  let k = konst r in
  let x = if k then c' else r.(1).y = c' in
  let e = r.(Bool.to_int x) in
  let bit = x ^^ (c.din && st.pl) in
  ((if e.t then Some bit else None), k && c' <> r.(0).y, { s = e.n; pl = cell })

(* a data cell needs a bit; a constant cell belongs to the word before,
   unless the frame ends there (its last bit sent, state [ends]) *)
let needs c st = not (tkonst c c.tab.(st.s))
let frame_end c st = needs c st || st.s = c.ends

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

(* ---- the compiler's checks ---- *)

(* W1 states <= 8; W2 a constant cell takes only a bit it shows (one a
   data cell before it peeked); W3 every cycle of TX's graph takes (no
   endless constant / peeking cells). W2 is what makes the reader the
   encoder's inverse: in a data cell the two levels differ, so the cell
   names the bit; in a constant cell the reader takes the entry TX took
   (the level matches) or the recovery entry (a violation). *)
let check ?(max_states = 8) c =
  let ns = states c in
  let errs = ref [] in
  let err fmt = Printf.ksprintf (fun s -> errs := s :: !errs) fmt in
  if ns > max_states then err "%d states > %d" ns max_states;
  Array.iteri
    (fun s r ->
      Array.iter (fun e -> if e.n < 0 || e.n >= ns then err "state %d: next %d" s e.n) r;
      ())
    c.tab;
  (* W2: TX's states with what it knows of the bit at the head (peeked by
     a data cell that did not take it); a constant cell that takes must
     know it, equal to its level (the reader emits the level it reads) *)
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
  (* W3: TX's edges without a take (in a constant row only e_y) *)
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
  (* the states TX reaches from its start (a packed bank holds other codes' rows) *)
  let reach = Array.make ns false in
  let rec mark s = if not reach.(s) then (reach.(s) <- true; Array.iter (fun e -> mark e.n) c.tab.(s)) in
  if not c.rx_only then (mark c.base; if c.m >= 0 && c.m < ns then mark c.m);
  for s = 0 to ns - 1 do if reach.(s) then dfs s done;
  if c.m < 0 || c.m >= ns then err "match state %d" c.m;
  if c.ends >= ns then err "end state %d" c.ends;
  List.rev !errs

(* cells a data bit takes, min and max over TX's paths from a take to the
   next (the checker's due / deposit bounds): longest and shortest paths in
   the take-free DAG (W3) *)
let cells_per_bit c =
  let memo = Hashtbl.create 16 in
  (* from state s with a bit to send: cells until it is taken *)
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
  (* from every state a take leads to: the cells between two bits *)
  let starts = List.concat_map (fun r -> List.filter_map (fun e -> if e.t then Some e.n else None) (Array.to_list r)) (Array.to_list c.tab) in
  let lo = ref max_int and hi = ref 0 in
  List.iter (fun s -> let a, b = dist s in lo := min !lo a; hi := max !hi b) (List.sort_uniq compare starts);
  (!lo, !hi)

(* ---- the library: coders as values ---- *)

let e ?(z = false) y t n = { y; z; t; n }
let mk ?(din = false) ?(dout = false) ?(aux = Off) ?(m = 0) ?(ends = -1) name tab = { name; din; dout; aux; inv = false; m; ends; tab; base = 0; rx_only = false }

(* the cells: a function of (state, bit) *)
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

(* IEEE 802.3: 1 = low then high. The first half peeks the bit, the second
   takes it (its level is the bit); a second half at the wrong level is
   the first half of the next bit: the reader slips a cell (re-aligns) *)
let manchester =
  mk "manchester"
    [| [| e true false 1; e false false 2 |] (* first half: ~bit *)
     ; [| e false true 0; e false false 1 |] (* a 0's second half: low; high: a 0's first half *)
     ; [| e true false 2; e true true 0 |] (* a 1's: high; low: a 1's first half *) |]

(* G.E. Thomas / 1553-style: 1 = high then low *)
let manchester_ii = { (inverted manchester) with name = "manchester II" }

(* biphase mark (S/PDIF, AES3, USB PD BMC, LTC): a change at every bit's
   start, another in the middle of a 1; space (FM0): in the middle of a 0 *)
let biphase_mark = mk ~dout:true ~ends:0 "biphase mark" [| const true 1; [| e false true 0; e true true 0 |] |]
let biphase_space = mk ~dout:true ~ends:0 "biphase space" [| const true 1; [| e true true 0; e false true 0 |] |]

(* differential Manchester: a change in every middle, one at the start of a 0 *)
let diff_manchester = mk ~dout:true "diff manchester" [| [| e true true 1; e false true 1 |]; const true 0 |]

(* Miller (delay modulation): a 1 changes in its middle; a 0 changes at
   its start if it follows a 0 (dout: y = a change) *)
let miller =
  mk ~dout:true ~ends:3 "miller"
    [| [| e true true 1; e false true 2 |] (* start cell after a 0: a 0 changes, a 1 not *)
     ; const false 0 (* the middle of that 0: no change *)
     ; const true 3 (* the middle of that 1: a change *)
     ; const false 4 (* the start cell after a 1: no change *)
     ; [| e false true 0; e true true 3 |] (* its middle: the bit *) |]

(* bit stuffing over the bits before a base: after k ones a 0 (USB k = 6,
   HDLC k = 5), or after k equal bits a complement (CAN k = 5: din + dout,
   the run over changes). The stuff state's violation (k + 1 in a row) is a
   stuff error; [flag]: HDLC's, a 0 expected after it *)
let stuff_ones ?(flag = false) ~k ~m name ~zero ~one =
  (* zero / one: the y of a 0 / 1 bit in the base (nrz: false / true; nrzi:
     true / false with dout) *)
  let ns = k + 1 + if flag then 1 else 0 in
  let tab =
    Array.init ns (fun r ->
        if r < k then [| e zero true 0; e one true (r + 1) |]
        else if r = k then
          (* the stuff 0; the other entry: k + 1 ones *)
          let viol = if flag then k + 1 else 0 in
          if zero then [| e zero false viol; e zero false 0 |] else [| e zero false 0; e zero false viol |]
        else (* the flag's last bit: a 0 *)
          if zero then [| e zero false r; e zero false 0 |] else [| e zero false 0; e zero false r |])
  in
  (name, tab, m)

let usb = let n, t, m = stuff_ones ~k:6 ~m:1 "usb" ~zero:true ~one:false in mk ~dout:true ~aux:Comp ~m n t
let hdlc_nrz = let n, t, m = stuff_ones ~flag:true ~k:5 ~m:0 "hdlc" ~zero:false ~one:true in mk ~m n t
let hdlc_nrzi = let n, t, m = stuff_ones ~flag:true ~k:5 ~m:0 "hdlc nrzi" ~zero:true ~one:false in mk ~dout:true ~m n t

(* CAN: din (x = a change), dout (y = a change): after 5 equal bits a change *)
let can =
  mk ~din:true ~dout:true "can"
    (Array.init 6 (fun r ->
         if r = 0 then [| e false true 1; e true true 1 |] (* the first bit *)
         else if r < 5 then [| e false true (r + 1); e true true 1 |]
         else [| e true false 1 (* a 6th equal: stuff error *); e true false 1 |]))

(* pulse codes: cells of a fixed time *)
(* WS2812 (cells of 1/3 bit, 0.417 us at 800 kHz): 0 = 100, 1 = 110 *)
let ws2812 = mk ~ends:0 "ws2812" [| const true 1; [| e false true 2; e true true 2 |]; const false 0 |]

(* DShot (cells of 1/8 bit): 0 = 37.5 % high, 1 = 75 %: 111 bbb 00, the
   bit seen 3 times, taken at its last *)
let dshot =
  mk ~ends:0 "dshot"
    [| const true 1; const true 2; const true 3; [| e false false 4; e true false 4 |]; [| e false false 5; e true false 5 |]
     ; [| e false true 6; e true true 6 |]; const false 7; const false 0 |]

(* NEC (cells of 562.5 us): 0 = 10, 1 = 1000; the bit is decided by its
   third cell, which for a 0 is the next bit's burst (the last 0's: the stop
   burst); a 1 ends with its fourth *)
let nec = mk ~ends:1 "nec" [| const true 1; const false 2; [| e true true 1; e false true 3 |]; const false 0 |]

(* Sony SIRC (cells of 600 us): 0 = 10, 1 = 110 (with a carrier on the 1s) *)
let sirc = mk ~ends:0 "sirc" [| const true 1; [| e false true 0; e true true 2 |]; const false 0 |]

(* DCC (cells of 58 us): 1 = 10, 0 = 1100 *)
let dcc = mk ~ends:0 "dcc" [| const true 1; [| e true true 2; e false true 0 |]; const false 3; const false 0 |]

(* N64 / GameCube joybus (cells of 1 us): 0 = LLLH, 1 = LHHH *)
let joybus = mk ~ends:0 "joybus" [| const false 1; [| e false true 3; e true true 2 |]; const true 4; const false 4; const true 0 |]

(* PECI (cells of tBIT / 4): 0 = HLLL, 1 = HHHL *)
let peci = mk ~ends:0 "peci" [| const true 1; [| e false true 3; e true true 2 |]; const true 4; const false 4; const false 0 |]

(* KNX TP1 (cells of 1/3 bit, with ~inverted: logical 0 = a low pulse): 0 = 011, 1 = 111 *)
let knx = mk "knx" [| [| e false true 1; e true true 1 |]; const true 2; const true 0 |]

(* pin pairs (aux = the entry's z) *)
(* ARINC 429 (pin = A, aux = B, cells of half a bit): 1 = A high, 0 = B high, then null *)
let arinc = mk ~aux:Zout "arinc 429" [| [| e ~z:true false true 1; e ~z:false true true 1 |]; const ~z:false false 0 |]

(* SpaceWire data-strobe (pin = D, aux = S): S changes when D does not *)
let spacewire =
  of_fun ~aux:Zout "spacewire" ~states:4 (fun s x ->
      let dp = s land 1 = 1 and sp = s land 2 = 2 in
      let sn = sp ^^ (x = dp) in
      e ~z:sn x true ((Bool.to_int x) lor (Bool.to_int sn lsl 1)))

(* AMI on a pin pair (pin = +, aux = -), half-bit return to zero: a 1 is a pulse, + and - alternating *)
let ami =
  of_fun ~aux:Zout "ami" ~states:4 (fun s x ->
      let p = s land 1 = 1 and second = s land 2 = 2 in
      if second then e false false (Bool.to_int p)
      else if x then e ~z:p (not p) true (2 lor Bool.to_int (not p))
      else e false true (2 lor Bool.to_int p))


(* ---- the shared bank (linecode-2.md): the image's codes in one table ---- *)

(* a hunt before a code (receive only): the KMP automaton of a cell
   pattern (in the reader's c' domain) as data rows that take nothing; the
   match goes to the code's start. The rows follow the code's, and the
   hunt's first row is the start: the same rows serve the code's sender
   (base 0) and this receiver (base = the hunt's) *)
let hunt ~pattern c =
  let p = Array.of_list pattern and k = List.length pattern in
  let n0 = states c in
  (* the longest suffix of (the first j cells, then v) that is a prefix of p *)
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

(* the hardware's view of a code: aux is always z ^ (dout & pl) ^ inv, so a
   code without a pin pair gets z = ~y (then the sender's constant rows are
   the reader's, and a Comp aux is the pin's complement) *)
let to_hw c = match c.aux with
  | Zout -> c
  | Off | Comp -> { c with aux = Zout; tab = Array.map (Array.map (fun e -> { e with z = not e.y })) c.tab }

(* the compiler's packing: the image's codes in one bank, each code's rows
   at an offset (a code whose rows begin another's, as a hunt's do, shares
   them); each code comes back over the whole bank, its base, ends and m
   moved. The bank's per-row end flags are the codes' ends. *)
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
        (* a prefix of this code may already be placed (the code a hunt is before) *)
        let o = Array.length !bank in
        bank := Array.append !bank (Array.map (Array.map (shift o)) c.tab); o in
    (c, off)
  in
  (* the biggest first, so a code that begins another (a hunt's) shares its rows *)
  let order = List.stable_sort (fun (_, a) (_, b) -> compare (states b) (states a)) (List.mapi (fun i c -> (i, c)) cs) in
  let placed = List.map (fun (i, c) -> (i, place c)) order |> List.sort compare |> List.map snd in
  let tab = !bank in
  if Array.length tab > rows then failwith (Printf.sprintf "pack: the codes need %d rows, the bank has %d" (Array.length tab) rows);
  let endf = Array.make (Array.length tab) false in
  let cs' = List.map (fun (c, off) ->
      if c.ends >= 0 then endf.(c.ends + off) <- true;
      { c with tab; base = c.base + off; ends = (if c.ends >= 0 then c.ends + off else -1); m = c.m + off }) placed in
  (tab, endf, cs')

(* the bank and port words of shared.v (R rows: SB state bits): entry {n, t, z, y}, row {end, e1, e0};
   port config x15: 0 on, 1 din, 2 dout, 3 inv, 4 car, 6:5 its net, 8+ base *)
let sb_of_rows r = if r > 8 then 4 else if r > 4 then 3 else 2
let row_word ~sb (r : entry array) endf =
  let en (x : entry) = Bool.to_int x.y lor (Bool.to_int x.z lsl 1) lor (Bool.to_int x.t lsl 2) lor (x.n lsl 3) in
  en r.(0) lor (en r.(1) lsl (sb + 3)) lor (Bool.to_int endf lsl (2 * (sb + 3)))
let port_word c = 1 lor (Bool.to_int c.din lsl 1) lor (Bool.to_int c.dout lsl 2) lor (Bool.to_int c.inv lsl 3) lor (c.base lsl 8)

(* 10BASE-T: Manchester (802.3) sent; received after a hunt for the SFD's
   end: the preamble's cells are (0110)*, and the first 0101 is the SFD's
   last two bits (11), in any phase (4 hunt rows after Manchester's 3; one
   bank copy serves both: the sender's base 0, the receiver's 3) *)
let eth_tx = { manchester with name = "10base-t tx" }
let eth_rx = hunt ~pattern:[ false; true; false; true ] { manchester with name = "10base-t rx" }
(* AS-i APM on a pin pair (pin = the + pulse, aux = the - pulse; cells of
   half a bit): the Manchester (802.3) wave's transitions become pulses, a
   rise on +, a fall on -, so their signs alternate. State: the level
   before the bit (0, 1: the first half peeks the bit), then the middle's
   rise (2) or fall (3), which takes it *)
let apm =
  mk ~aux:Zout "as-i apm"
    [| [| e ~z:false true false 3; e ~z:false false false 2 |] (* level 0: a 0's first half (1) rises; a 1's (0) does not *)
     ; [| e ~z:false false false 3; e ~z:true false false 2 |] (* level 1: a 0's first half (1) holds; a 1's (0) falls *)
     ; [| e ~z:false true true 1; e ~z:false true true 1 |] (* the middle of a 1 rises: + *)
     ; [| e ~z:true false true 0; e ~z:true false true 0 |] (* the middle of a 0 falls: - *) |]


(* ---- independent reference encoders (from the specs, not the tables) ---- *)

let ref_nrzi ~level bits =
  (* a 0 changes *)
  let l = ref level in
  List.map (fun b -> if not b then l := not !l; !l) bits

let ref_stuff_ones ~k bits =
  let run = ref 0 in
  List.concat_map
    (fun b ->
      if b then incr run else run := 0;
      if !run = k then (run := 0; [ b; false ]) else [ b ])
    bits

let ref_can bits =
  (* after 5 equal bits a complement, which starts the next run *)
  let last = ref None and run = ref 0 in
  List.concat_map
    (fun b ->
      (if Some b = !last then incr run else (last := Some b; run := 1));
      if !run = 5 then (last := Some (not b); run := 1; [ b; not b ]) else [ b ])
    bits

let ref_manchester bits = List.concat_map (fun b -> [ not b; b ]) bits

let ref_bmc ~level bits =
  let l = ref level in
  List.concat_map
    (fun b ->
      l := not !l;
      let c1 = !l in
      if b then l := not !l;
      [ c1; !l ])
    bits

let ref_ws2812 bits = List.concat_map (fun b -> [ true; b; false ]) bits
let ref_nec bits = List.concat_map (fun b -> if b then [ true; false; false; false ] else [ true; false ]) bits @ [ true ]
let ref_dcc bits = List.concat_map (fun b -> if b then [ true; false ] else [ true; true; false; false ]) bits
let ref_arinc bits = List.concat_map (fun b -> [ (b, not b); (false, false) ]) bits

let ref_ami bits =
  let p = ref false in
  List.concat_map (fun b -> if b then (let c = if !p then (false, true) else (true, false) in p := not !p; [ c; (false, false) ]) else [ (false, false); (false, false) ]) bits

let ref_spacewire bits =
  let d = ref false and s = ref false in
  List.map (fun b -> (if b = !d then s := not !s); d := b; (b, !s)) bits

(* APM from the Manchester wave (from a low line): a pulse at each transition, + on a rise, - on a fall *)
let ref_apm bits =
  let w = ref_manchester bits in
  let prev = ref false in
  List.map (fun l -> let c = (l && not !prev, (not l) && !prev) in prev := l; c) w

(* ---- tests ---- *)

let rnd n = List.init n (fun _ -> Random.bool ())
let fails = ref 0
let ok name cond = if not cond then (incr fails; Printf.printf "FAIL %s\n" name)
let levels cells = List.map fst cells

let roundtrip ?(level = false) c n =
  for _ = 1 to 200 do
    let bits = rnd n in
    let cells, _ = encode ~level c bits in
    let got, viol, _ = decode ~level c (levels cells) in
    ok (Printf.sprintf "%s roundtrip" c.name) (got = bits && viol = 0)
  done

let codes =
  [ nrz; inverted nrz; nrzi; nrzm; manchester; manchester_ii; biphase_mark; biphase_space; diff_manchester; miller; usb
  ; hdlc_nrz; hdlc_nrzi; can; ws2812; dshot; nec; sirc; dcc; joybus; peci; knx; arinc; spacewire; ami; apm ]

(* ---- the shared bank's tests and shared.v's vectors (linecode-2.md) ---- *)

let bytes_lsb l = List.concat_map (fun v -> List.init 8 (fun k -> (v lsr k) land 1 = 1)) l
let eth_frame payload = bytes_lsb ([ 0x55; 0x55; 0x55; 0x55; 0x55; 0x55; 0x55; 0xD5 ] @ payload)
let take_n n l = List.filteri (fun i _ -> i < n) l

(* scenarios: a bank of R rows and up to 6 ports, each a code and a
   direction, all at once (the events of every port interleaved, any gap) *)
let scenarios =
  [ ("eth", 8, [ (eth_tx, `Tx); (eth_rx, `Rx); (manchester, `Rx); (nrz, `Tx); ({ manchester_ii with name = "manchester II" }, `Tx); (inverted nrz, `Rx) ])
  ; ("usb", 8, [ (usb, `Tx); ({ usb with base = 1 }, `Rx); (nrz, `Tx); (usb, `Rx); (nrz, `Rx); ({ usb with base = 1 }, `Tx) ])
  ; ("can", 8, [ (can, `Tx); (can, `Rx); (biphase_mark, `Tx); (biphase_mark, `Rx); (can, `Rx); (biphase_mark, `Tx) ])
  ; ("pulses", 8, [ (ws2812, `Tx); (ws2812, `Rx); (nec, `Tx); (nec, `Rx); (ws2812, `Tx); (nec, `Rx) ])
  ; ("pairs", 8, [ (arinc, `Tx); (spacewire, `Tx); (arinc, `Tx); (nrzi, `Rx); (nrzi, `Tx); (spacewire, `Tx) ])
  ; ("ami", 8, [ (ami, `Tx); (arinc, `Tx); (nrzi, `Rx); (ami, `Tx); (nrzi, `Tx); (arinc, `Tx) ])
  ; ("asi", 8, [ (apm, `Tx); (manchester, `Rx); (nrz, `Tx); (apm, `Tx); (manchester, `Tx); (nrz, `Rx) ])
  ; ("mix16", 16, [ (usb, `Tx); (can, `Rx); (eth_tx, `Tx); ({ usb with base = 1 }, `Rx); (can, `Tx); (manchester, `Rx) ]) ]

let shared_tests ?dir () =
  (* 10BASE-T: the receiver hunts the SFD from any cell of the preamble on (the first k cells lost), then reads the payload *)
  for _ = 1 to 200 do
    let payload = List.init 16 (fun _ -> Random.int 256) in
    let cells = levels (fst (encode eth_tx (eth_frame payload))) in
    let k = Random.int 40 in
    let rx = List.init (Random.int 6) (fun _ -> false) @ List.filteri (fun i _ -> i >= k) cells in
    let got, _, _ = decode eth_rx rx in
    ok "eth: the hunt finds the SFD, the payload follows" (take_n 128 got = bytes_lsb payload)
  done;
  List.iter (fun (c : t) -> match check c with [] -> () | es -> List.iter (fun s -> ok (c.name ^ ": " ^ s) false) es) [ eth_tx; eth_rx ];
  (* packing: each code over the whole bank behaves as alone *)
  List.iter
    (fun (name, rows, ports) ->
      let tab, _, cs = pack ~rows (List.map fst ports) in
      List.iter2
        (fun (c0, dir) c ->
          ok (Printf.sprintf "%s: %s packed, checks" name c.name) (check ~max_states:rows c = []);
          if dir = `Tx && c0.aux <> Zout then
            for _ = 1 to 50 do
              let bits = rnd 30 in
              ok (Printf.sprintf "%s: %s packed = alone" name c.name)
                (levels (fst (encode c bits)) = levels (fst (encode c0 bits)))
            done)
        ports cs;
      Printf.printf "bank %-7s %2d of %2d rows: %s\n" name (Array.length tab) rows (String.concat ", " (List.map (fun (c : t) -> Printf.sprintf "%s @%d" c.name c.base) cs)))
    scenarios;
  match dir with
  | None -> ()
  | Some dir ->
    List.iter
      (fun (name, rows, ports) ->
        let sb = sb_of_rows rows in
        let tab, endf, cs = pack ~rows (List.map fst ports) in
        let f = open_out (Printf.sprintf "%s/shared_%s.svec" dir name) in
        Printf.fprintf f "S %d\n" rows;
        Array.iteri (fun r row -> Printf.fprintf f "B %d %x\n" r (row_word ~sb row endf.(r))) tab;
        List.iteri (fun p c -> Printf.fprintf f "P %d %x\n" p (port_word c)) cs;
        (* each port's events at its own random gaps (0: the next cycle); merged by cycle *)
        let evs = ref [] in
        List.iteri
          (fun p ((_, dir), c) ->
            let t = ref (5 + Random.int 4) in
            let add l = evs := (!t, p, l) :: !evs; t := !t + 1 + (if Random.bool () then 0 else Random.int 4) in
            for _ = 1 to 6 do
              add (Printf.sprintf "F %d" 0);
              let st = ref (fresh c ~level:false) in
              match dir with
              | `Tx ->
                let q = ref (rnd 24) and first = ref true in
                while not (!q = [] && (needs c !st || (frame_end c !st && not !first))) do
                  first := false;
                  let d = match !q with b :: _ -> b | [] -> false in
                  let nd = needs c !st and sp = frame_end c !st in
                  let l, a, tk, st' = tx_cell c !st ~d in
                  add (Printf.sprintf "T %d %d %d %d %d %d" (Bool.to_int d) (Bool.to_int l) (Bool.to_int a) (Bool.to_int tk) (Bool.to_int nd) (Bool.to_int sp));
                  st := st';
                  if tk then q := List.tl !q
                done
              | `Rx ->
                (* cells this code's sender sends (a 10BASE-T frame for the hunt), one in ~20 flipped *)
                let sender = if c.rx_only then eth_tx else c in
                let bits = if c.rx_only then eth_frame (List.init 3 (fun _ -> Random.int 256)) else rnd 24 in
                let cells = levels (fst (encode sender bits)) in
                List.iter
                  (fun l ->
                    let cell = if Random.int 20 = 0 then not l else l in
                    let b, v, st' = rx_cell c !st ~cell in
                    add (Printf.sprintf "R %d %d %d %d" (Bool.to_int cell) (Bool.to_int (b <> None)) (match b with Some true -> 1 | _ -> 0) (Bool.to_int v));
                    st := st')
                  cells
            done)
          (List.combine ports cs);
        List.iter (fun (t, p, l) -> Printf.fprintf f "E %d %d %s\n" t p l) (List.sort compare !evs);
        close_out f)
      scenarios

let main () =
  Random.init 7;
  Printf.printf "%-22s %6s %s %s %s  %s\n" "coder" "states" "din" "dout" "aux" "cells a bit (min..max)";
  List.iter
    (fun c ->
      (match check c with [] -> () | es -> List.iter (fun s -> ok (c.name ^ ": " ^ s) false) es);
      let lo, hi = cells_per_bit c in
      Printf.printf "%-22s %6d %3s %4s %3s  %d..%d\n" c.name (states c) (if c.din then "x" else "") (if c.dout then "x" else "")
        (match c.aux with Off -> "" | Comp -> "~" | Zout -> "z") lo hi;
      if c.aux <> Zout then (roundtrip c 40; roundtrip ~level:true c 40))
    codes;
  (* against the references *)
  for _ = 1 to 300 do
    let bits = rnd 48 in
    let lv c = levels (fst (encode c bits)) in
    ok "usb = nrzi (stuff 6)" (lv usb = ref_nrzi ~level:false (ref_stuff_ones ~k:6 bits));
    ok "hdlc = stuff 5" (lv hdlc_nrz = ref_stuff_ones ~k:5 bits);
    ok "hdlc nrzi" (lv hdlc_nrzi = ref_nrzi ~level:false (ref_stuff_ones ~k:5 bits));
    ok "nrzi" (lv nrzi = ref_nrzi ~level:false bits);
    (* CAN from recessive idle (1) *)
    ok "can" (levels (fst (encode ~level:true can bits)) = ref_can bits);
    ok "manchester" (lv manchester = ref_manchester bits);
    ok "bmc" (lv biphase_mark = ref_bmc ~level:false bits);
    ok "ws2812" (lv ws2812 = ref_ws2812 bits);
    (* NEC: the stop burst comes with the last bit (a 0's deciding cell, or a 1's end up to state ends) *)
    ok "nec" (lv nec = ref_nec bits);
    ok "ami" (fst (encode ami bits) = ref_ami bits);
    ok "dcc" (lv dcc = ref_dcc bits);
    ok "arinc" (fst (encode arinc bits) = ref_arinc bits);
    ok "spacewire" (fst (encode spacewire bits) = ref_spacewire bits);
    ok "as-i apm" (fst (encode apm bits) = ref_apm bits);
    ok "usb aux" (List.for_all (fun (l, a) -> a = not l) (fst (encode usb bits)))
  done;
  (* USB: seven 1s (no change for 7 cells) is a stuff error *)
  let bad = ref_nrzi ~level:false [ false; true; true; true; true; true; true; true ] in
  let _, viol, _ = decode usb bad in
  ok "usb stuff error" (viol > 0);
  (* USB SYNC hunted, then the decoder in m = run 1: a packet's first 6 ones after SYNC's 1 are stuffed after 5 *)
  let sync = [ false; false; false; false; false; false; false; true ] in
  let pkt = rnd 40 in
  let cells, _ = encode usb (sync @ pkt) in
  let after = List.filteri (fun i _ -> i >= 8) (levels cells) in
  let st0 = Some { s = usb.m; pl = List.nth (levels cells) 7 } in
  let got, viol, _ = decode ~st0 usb after in
  ok "usb after the sync hunt" (got = pkt && viol = 0);
  (* HDLC: a flag after data is a violation (the receive ends there) *)
  let data = rnd 32 in
  let flag = [ false; true; true; true; true; true; true; false ] in
  let cells, st = encode hdlc_nrz data in
  let all = levels cells @ flag in
  let got, viol, _ = decode hdlc_nrz all in
  ok "hdlc closing flag" (viol = 1 && List.filteri (fun i _ -> i < 32) got = data);
  ignore st;
  (* CAN: 6 equal bits is a stuff error *)
  let _, viol, _ = decode ~level:true can [ false; false; false; false; false; false ] in
  ok "can stuff error" (viol = 1);
  (* Manchester: a decoder one cell off finds a violation, re-aligns and reads on *)
  let bits = [ true; true; false; true; false; false; true; true ] @ rnd 24 in
  let cells = levels (fst (encode manchester bits)) in
  let got, viol, _ = decode manchester (List.tl cells) in
  let tail = List.filteri (fun i _ -> i >= List.length got - 16) got in
  let want = List.filteri (fun i _ -> i >= List.length bits - 16) bits in
  ok (Printf.sprintf "manchester re-aligns (violations %d)" viol) (viol >= 1 && tail = want);
  shared_tests ?dir:(if Array.length Sys.argv > 1 then Some Sys.argv.(1) else None) ();
  Printf.printf "%s (%d failures)\n" (if !fails = 0 then "all PASS" else "FAILED") !fails;
  (* vectors for coder.v's testbench: per code the config words, then TX and RX vectors *)
  if Array.length Sys.argv > 1 then begin
    let dir = Sys.argv.(1) in
    let row_word r =
      (* entry {n, t, z, y} at EW = 6 bits: y 0, z 1, t 2, n 5:3; x = 1 at bits 11:6 *)
      let en (x : entry) = Bool.to_int x.y lor (Bool.to_int x.z lsl 1) lor (Bool.to_int x.t lsl 2) lor (x.n lsl 3) in
      en r.(0) lor (en r.(1) lsl 6)
    in
    List.iter
      (fun c ->
        let f = open_out (Printf.sprintf "%s/%s.vec" dir (String.map (fun ch -> if ch = ' ' then '_' else ch) c.name)) in
        let cfg = 1 lor (Bool.to_int c.din lsl 1) lor (Bool.to_int c.dout lsl 2) lor ((match c.aux with Off -> 0 | Comp -> 1 | Zout -> 2) lsl 3) lor (c.m lsl 8) lor ((if c.ends < 0 then 0 else 8 lor c.ends) lsl 11) lor (Bool.to_int c.inv lsl 15) in
        Printf.fprintf f "C 15 %x\n" cfg;
        Array.iteri (fun s r -> Printf.fprintf f "C %d %x\n" (16 + s) (row_word r)) c.tab;
        for s = Array.length c.tab to 7 do Printf.fprintf f "C %d 0\n" (16 + s) done;
        (* TX: per cell the head bit (d), then the level, aux, take expected *)
        let bits = rnd 64 in
        let st = ref (fresh c ~level:false) and q = ref bits in
        Printf.fprintf f "F\n";
        let first = ref true in
        while not (!q = [] && (needs c !st || (frame_end c !st && not !first))) do
          first := false;
          let d = match !q with b :: _ -> b | [] -> false in
          let l, a, tk, st' = tx_cell c !st ~d in
          Printf.fprintf f "T %d %d %d %d\n" (Bool.to_int d) (Bool.to_int l) (Bool.to_int a) (Bool.to_int tk);
          st := st';
          if tk then q := List.tl !q
        done;
        (* RX: the cells sent, one flipped at random every ~20: emit, bit, violation expected *)
        Printf.fprintf f "F\n";
        let cells, _ = encode c (rnd 64) in
        let st = ref (fresh c ~level:false) in
        List.iter
          (fun (l, _) ->
            let cell = if Random.int 20 = 0 then not l else l in
            let b, v, st' = rx_cell c !st ~cell in
            Printf.fprintf f "R %d %d %d %d\n" (Bool.to_int cell) (Bool.to_int (b <> None)) (match b with Some true -> 1 | _ -> 0) (Bool.to_int v);
            st := st')
          cells;
        close_out f)
      codes
  end;
  exit (if !fails = 0 then 0 else 1)

(* run as a script (ocaml coder.ml [vecdir]); a program that links it as a module calls what it needs *)
let () = if Filename.check_suffix Sys.argv.(0) "coder.ml" then main ()
