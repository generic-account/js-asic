(* The image builder: a board's (or combo's) compiled barrel instances
   (barrel.ml) into the chip's program image (hw/src/bhost.ml, version 3),
   with the check that it fits.

   One thread per instance, in the board's order. Code: one copy per
   instance, laid out back to back from word 0 (ISA A, Bisa.encode_a), its
   branch targets relocated; instances whose code is the same op for op,
   with no host channels, condition entries or soft flags, share one
   (Barrel.code_key: channel, entry and flag numbers are in the code). Per copy
   the code's channel indexes become chip channels (PUSH, POP, CHK and the
   channel event sources), its CRC table indexes the chip's (equal (width,
   poly) entries merged), its LDX table offsets the copy's own tables, and
   its condition entries (pseudo-ports 24-31, the level / fired sources,
   SFLG and CLR masks) and soft flags the image's, and its nets (PCFGI
   mode csel, extended rnet: net k = cond entry k < 4) with them.
   Condition entries: chip-wide (8, Cond_net), each thread's in its
   order; one that no thread owns (clears its fired bit or counter,
   writes its thr) is shared by threads with the same configuration;
   those with a counter or a net take 0-3. Their configuration is host
   writes in the image (Bhost: cond records), loaded before the threads
   start: no setup code. Soft flags: chip-wide, each thread's own. Port numbers are chip ports already
   (one port per pin, Bisa.port_of_pin). Clock-out: each data port that
   drives a clock pin gets a clock net, and the clock pin's driver takes
   it; a clock pin two or more data ports clock in turn (jtag: tap, scan;
   qspi: spi tx, spi rx, quad) takes a pair of clock nets or all four,
   merged (a shared clock, bchip's pin driver 1 + j or 3). Boot: a program after the threads' code that sets every port's
   idle level (and clock-out's clock idle) before cycle 0. First start
   (Bhost "first"): per entry PC a pre-run (its line setup, run before go)
   and a ready copy after the code and the boot, and per thread entry its
   ready cycle (section below). Data SRAM: the pages from word 0 (16-word pages, each thread
   ceil(page/16) of them, zeroed), then the LDX tables, then the channel
   rings (a FIFO of w <= 8 bits whose code moves pairs is packed: two
   values a ring word; otherwise one value per 16 bits of w). Slot table:
   each thread its slot count (the compiler's, ISA A), spread over the 8
   entries.

   [problems]: what makes the image unloadable (program or data SRAM
   overflow, threads, slot entries, channels, CRC entries, a pin on the
   host SPI, a word that does not encode). [gaps] (in the image): what the
   chip v1 cannot take yet (Bhost section 3). *)
open Protodsl
module B = Js_asic.Bisa
module H = Js_asic.Bhost
module L = Barrel_lower
module Lay = Barrel_layout
module R = Protodsl.Barrel_model

(* [asks]: with target capabilities the chip lacks turned on
   (Barrel_caps, JS_BARREL_CAPS; none by default), the hardware each one
   this image uses needs; empty for the chip as built *)
type built = { image : H.image; problems : string list; words : int; data_words : int; slots_used : int; asks : string list }

let prog_words = 1 lsl Js_asic.Barrel.prog_abits
let data_words = Js_asic.Bchip.data_words
let pkg = Chip_pkg.Pkg.current
let max_threads = Js_asic.Barrel.threads
(* 1P packages: one slot entry stays empty, the host's data SRAM cycle (Bhost section 2) *)
let max_slots = Chip_pkg.Pkg.slot_entries pkg
let max_chans = Js_asic.Bchan.channels
let max_polys = 4

(* every reg the process names: (kind, name, id, width) *)
let regs_of (p : Ir.process) =
  let tbl = Hashtbl.create 16 in
  Target.process_nodes p (fun n ->
      List.iter
        (Target.iter_expr (fun (x : Ir.expr) ->
             match x.e with Reg (k, name, id) -> if not (Hashtbl.mem tbl id) then Hashtbl.replace tbl id (k, name, x.width) | _ -> ()))
        (Target.node_exprs n));
  Hashtbl.fold (fun id (k, n, w) acc -> (k, n, id, w) :: acc) tbl [] |> List.sort compare

let chans_of (p : Ir.process) =
  let tbl = Hashtbl.create 8 in
  Target.process_nodes p (fun n ->
      match n with
      | Pop (c, _) | Push (c, _) | Stream { ch = c; _ } -> Hashtbl.replace tbl c.chan_id c
      | _ -> ());
  Target.process_nodes p (fun n -> List.iter (Target.iter_expr (fun (x : Ir.expr) -> match x.e with Has_data (c, _) | Has_room (c, _) -> Hashtbl.replace tbl c.chan_id c | _ -> ())) (Target.node_exprs n));
  tbl

(* the chip slot table: thread t gets [k] entries. The timing models
   (Barrel_model.slot_gap) count a thread at its evenly spaced part, m =
   Barrel_model.even_slots k entries 8 / m apart (H6: {0, 1} is a gap of 8
   after an op of separation 3, not 4); so each thread first gets m entries exactly
   8 / m apart (largest m first: a buddy placement, which always fits when
   the counts add up to 8 or less), then its other k - m entries anywhere
   free, each as far as it can be from the thread's others. *)
let slot_table (want : (int * int) list) =
  let tbl = Array.make 8 (-1) in
  let want = List.map (fun (t, k) -> (t, max 1 (min 8 k))) want in
  let free i = tbl.(i) < 0 in
  List.iter
    (fun (t, k) ->
      let m = Protodsl.Barrel_model.even_slots k in
      let step = 8 / m in
      match List.find_opt (fun o -> List.for_all (fun j -> free (o + (j * step))) (List.init m Fun.id)) (List.init step Fun.id) with
      | Some o -> List.iter (fun j -> tbl.(o + (j * step)) <- t) (List.init m Fun.id)
      | None -> ())
    (List.stable_sort (fun (_, a) (_, b) -> compare (Protodsl.Barrel_model.even_slots b) (Protodsl.Barrel_model.even_slots a)) want);
  List.iter
    (fun (t, k) ->
      for _ = 1 to k - Protodsl.Barrel_model.even_slots k do
        let mine = List.filter (fun i -> tbl.(i) = t) (List.init 8 Fun.id) in
        let d i = List.fold_left (fun m j -> min m (min (abs (i - j)) (8 - abs (i - j)))) 8 mine in
        match List.filter free (List.init 8 Fun.id) with
        | [] -> ()
        | f :: l -> tbl.(List.fold_left (fun b i -> if d i > d b then i else b) f l) <- t
      done)
    want;
  tbl

(* H6, the check of the table loaded: thread t's worst issue gap after an
   op of separation s (1..4), from each of its slots to its first slot at
   least s later, is at most the model's (s rounded up to its slot gap g):
   the bound Barrel_model's issue rule assumes *)
let slot_gaps_ok tbl (t, k) =
  let mine = List.filter (fun i -> tbl.(i) = t) (List.init 8 Fun.id) in
  let g = 8 / Protodsl.Barrel_model.even_slots (max 1 (min 8 k)) in
  (* the first cycle at or after x that is one of t's slots *)
  let next x = List.fold_left (fun b i -> min b (x + ((((i - x) mod 8) + 8) mod 8))) max_int mine in
  mine <> []
  && List.for_all (fun s -> List.for_all (fun i -> next (i + s) - i <= (s + g - 1) / g * g) mine) [ 1; 2; 3; 4 ]

(* the channel event sources (Bisa.src_chan): has data 24..31, has room 56..63 *)
let chan_src s = if s >= 24 && s < 32 then Some (s - 24, 24) else if s >= 56 && s < 64 then Some (s - 56, 56) else None
let pm_ck = Barrel_lower.Pm.ck
let x_rnet = Barrel_lower.Pm.x_rnet

(* ---------------- The pin mux (pin mux packages) ---------------- *)

(* The code names pins (Bisa's chip port numbers, one per pin); with the
   mux the image gives each pin the code uses as a port a port of the
   package (Chip_pkg), whose class has the features the pin's
   configuration uses, and renumbers the code. *)

(* the pins an op uses as ports: its port field (not a cond pseudo-port),
   its port and pin event sources (Bisa section 1) *)
let src_pin s = if s < 20 then Some s else if s >= 32 && s < 52 then Some (s - 32) else if s >= 64 && s < 84 then Some (s - 64) else if s >= 96 && s < 116 then Some (s - 96) else None
let map_src f s = if s < 20 then f s else if s >= 32 && s < 52 then 32 + f (s - 32) else if s >= 64 && s < 84 then 64 + f (s - 64) else if s >= 96 && s < 116 then 96 + f (s - 96) else s

let op_pins (o : B.op) =
  match o with
  | Pcfg { p; _ } | Pstat { p; _ } | Pabort { p } when B.is_cond_port p -> []
  | Pcfg { p; _ } | Out { p; _ } | In { p; _ } | Drv { p; _ } | At { p } | Pabort { p } | Outc { p; _ } | Inc { p; _ } | Pstat { p; _ } | Rdp { p; _ } -> [ p ]
  | Wait { src0; src1; _ } -> List.filter_map src_pin [ src0; src1 ]
  | On { src; _ } | Evt { src; _ } -> Option.to_list (src_pin src)
  | _ -> []

(* the op with its pins renumbered to ports *)
let map_op f (o : B.op) : B.op =
  match o with
  | (Pcfg { p; _ } | Pstat { p; _ } | Pabort { p }) when B.is_cond_port p -> o
  | Pcfg x -> Pcfg { x with p = f x.p }
  | Out x -> Out { x with p = f x.p }
  | In x -> In { x with p = f x.p }
  | Drv x -> Drv { x with p = f x.p }
  | At { p } -> At { p = f p }
  | Pabort { p } -> Pabort { p = f p }
  | Outc x -> Outc { x with p = f x.p }
  | Inc x -> Inc { x with p = f x.p }
  | Pstat x -> Pstat { x with p = f x.p }
  | Rdp x -> Rdp { x with p = f x.p }
  | Wait x -> Wait { x with src0 = map_src f x.src0; src1 = map_src f x.src1 }
  | On x -> On { x with src = map_src f x.src }
  | Evt x -> Evt { x with src = map_src f x.src }
  | o -> o

(* the port features a pin's configuration uses: its modes' bits and the
   extended registers it sets (Barrel_layout.pneeds) *)
let needs_of (m, x) =
  let module P = Barrel_lower.Pm in
  List.filter_map (fun (bit, n) -> if m land bit <> 0 then Some n else None)
    [ (P.od, "od"); (P.manch, "manch"); (P.ck, "ck"); (P.es, "es"); (P.rsy, "rsy"); (P.hs, "hs"); (P.lanes, "lanes") ]
  @ List.filter_map (fun (k, n) -> if List.mem k x then Some n else None)
      [ (P.x_rnet, "rnet"); (P.x_co, "co"); (P.x_tick, "tick"); (P.x_stuff, "stuff"); (P.xl_need Js_asic.Tport.xl_rel, "nrzi"); (P.xl_need Js_asic.Tport.xl_inv, "nrzi");
        (P.xl_need Js_asic.Tport.xl_end, "lend"); (P.xl_need Js_asic.Tport.xl_pair, "pair"); (P.xl_need Js_asic.Tport.xl_keep, "ahead") ]
  |> List.sort_uniq compare

let has (f : Js_asic.Tport.features) = function
  | "od" -> f.od | "manch" -> f.manch | "ck" -> f.ck | "es" -> f.es | "rsy" -> f.rsy | "hs" -> f.hs | "lanes" -> f.lanes
  | "rnet" -> f.rnet | "co" -> f.co | "tick" -> f.tick > 0
  | "stuff" -> f.stuff | "nrzi" -> f.nrzi | "lend" -> f.lend | "pair" -> f.pair | "ahead" -> f.ahead | _ -> true

(* [uses]: pin -> the features its configuration uses. A matching of
   pins to ports (augmenting paths): pin 0 takes port 0 (the lead, whose
   lanes are uio 1..3) when it can, the others the least capable port that
   has what they use. Ok (pin -> port) or the problems. *)
let allocate_pins (uses : (int * string list) list) =
  let n = Js_asic.Bchip.ports in
  let feat = Array.init n Js_asic.Bchip.port_feat in
  let ok p (q, need) = List.for_all (has feat.(p)) need && ((not (List.mem "lanes" need)) || (p = 0 && q = 0)) in
  let rank p = List.length (List.filter (has feat.(p)) [ "od"; "manch"; "ck"; "es"; "rsy"; "hs"; "lanes"; "rnet"; "co"; "tick"; "stuff"; "nrzi"; "lend"; "pair"; "ahead" ]) in
  let order (q, need) =
    let c = List.filter (fun p -> ok p (q, need)) (List.init n Fun.id) in
    let c = List.stable_sort (fun a b -> compare (rank a) (rank b)) c in
    if q = 0 && List.mem 0 c then 0 :: List.filter (( <> ) 0) c else c
  in
  let owner = Array.make n (-1) (* port -> index into uses *) in
  let uses_a = Array.of_list uses in
  let rec try_ i seen =
    List.exists
      (fun p ->
        if List.mem p !seen then false
        else (
          seen := p :: !seen;
          if owner.(p) < 0 || try_ owner.(p) seen then (owner.(p) <- i; true) else false))
      (order uses_a.(i))
  in
  let failed = List.filter (fun i -> not (try_ i (ref []))) (List.init (Array.length uses_a) Fun.id) in
  let pin_name q = Trace.pin_name (H.phys_of_port q) in
  if failed = [] then Ok (List.filter_map (fun p -> if owner.(p) >= 0 then Some (fst uses_a.(owner.(p)), p) else None) (List.init n Fun.id))
  else if List.length uses > n then
    Error [ Printf.sprintf "pin mux: the threads use %d pins as ports (%s); package %s has %d ports" (List.length uses) (String.concat " " (List.map (fun (q, _) -> pin_name q) uses)) pkg.name n ]
  else
    Error
      (List.map
         (fun i ->
           let q, need = uses_a.(i) in
           let cap = List.filter (fun p -> ok p (q, need)) (List.init n Fun.id) in
           Printf.sprintf "pin mux: pin %s uses %s; package %s's ports with it (%s) are taken by other pins" (pin_name q) (String.concat "+" need) pkg.name
             (String.concat " " (List.map string_of_int cap)))
         failed)

(* ---------------- First start: pre-run and ready cycle ---------------- *)

(* A thread started before go (Bhost section 2 "first") runs its entry's
   line setup before cycle 0. From the entry, the segment: the ops up to
   the first that is not one of PCFG, LD, LDX, LDI, ALU, NOP (movable) or
   POP, PUSH, CHK, TIME, ADDT, SETT, a PCFG of a cond pseudo-port (24-31:
   a CLR, SFLG, PAD or run-time thr; the image's cond records are host
   writes before go, load_ops), a WAIT for T alone (kept: they run after
   go, in order: a cond command acts on fired bits and flags that the
   pins move, so it stays where the entry has it). Of the movable
   ones, those that read nothing a kept op before them writes, and write
   nothing a kept op before them reads or writes, flags included, go to
   the pre-run (P ops then DONE); every read must see the same writer and
   every register and the flags end with the same one as in the entry's
   order. The kept ones stay for after go: the ready copy (the kept ops,
   then a JMP to the segment's end), or none when the pre-run is the
   segment's head (ready_pc = entry + |P|). A PCFG is safe before go: the
   boot stopped every port, none is running, so it neither blocks nor
   moves a pin. *)
let movable (o : B.op) = match o with Pcfg { p; _ } when B.is_cond_port p -> false | Pcfg _ | Ld _ | Ldx _ | Ldi _ | Alu _ | Nop -> true | _ -> false
let keepable (o : B.op) =
  match o with
  | Pop _ | Push _ | Chk _ | Time _ | Addt _ | Sett _ -> true
  | Pcfg { p; _ } -> B.is_cond_port p
  (* a wait for T (a hold): no branch, no port it could see configured *)
  | Wait { src0; src1; _ } -> (src0 = B.src_t || src0 = B.src_always) && src1 = B.src_none
  | _ -> false

(* resources: registers 0..7, the flags 8 *)
let reads (o : B.op) = let e = B.effects o in e.r @ if e.rf then [ 8 ] else []
let writes (o : B.op) = let e = B.effects o in e.w @ if e.wf then [ 8 ] else []

(* [order]: indexes into [seg]; per op its reads' writers (-1: the entry's),
   and each resource's last writer *)
let producers (seg : B.op array) order =
  let last = Array.make 9 (-1) in
  let rd = Array.make (Array.length seg) [] in
  List.iter
    (fun i ->
      rd.(i) <- List.map (fun x -> (x, last.(x))) (reads seg.(i));
      List.iter (fun x -> last.(x) <- i) (writes seg.(i)))
    order;
  (rd, last)

let split_setup (seg : B.op array) =
  let n = Array.length seg in
  let all = List.init n Fun.id in
  let want_rd, want_last = producers seg all in
  let rec fix p =
    let order = List.filter (fun i -> List.mem i p) all @ List.filter (fun i -> not (List.mem i p)) all in
    let rd, last = producers seg order in
    (* a culprit: an op of P whose move changes what some op reads or a
       resource's last writer *)
    let culprit =
      List.find_map
        (fun i ->
          if rd.(i) = want_rd.(i) then None
          else if List.mem i p then Some i
          else
            (* a kept op now sees a P op after it: that op stays; or it
               no longer sees the P op it read (a kept op after that one
               writes the same resource: ir_tx's CMP moved before EXT's
               flags, its SEL read EXT's): the P op stays *)
            List.find_map
              (fun (x, w) ->
                let w0 = List.assoc x want_rd.(i) in
                if w <> w0 && List.mem w p then Some w else if w <> w0 && List.mem w0 p then Some w0 else None)
              rd.(i))
        all
    in
    let culprit =
      match culprit with
      | Some _ -> culprit
      | None ->
          (* r4-lowerfix (rev-lower 6): the entry's last writer moved ahead
             of a kept one (POP r2; LDI r2: the LDI to the pre-run, the POP
             last): that move is the culprit, not the kept op *)
          List.find_map
            (fun x ->
              if last.(x) = want_last.(x) then None
              else if List.mem want_last.(x) p then Some want_last.(x)
              else if List.mem last.(x) p then Some last.(x)
              else None)
            (List.init 9 Fun.id)
    in
    match culprit with Some c -> fix (List.filter (( <> ) c) p) | None -> p
  in
  fix (List.filter (fun i -> movable seg.(i)) all)

(* the segment from [pc]: (its ops, the pre-run's indexes) *)
let max_seg = 64

let setup_segment (prog : B.op array) pc =
  let rec go i = if i < Array.length prog && i - pc < max_seg && (movable prog.(i) || keepable prog.(i)) then go (i + 1) else i in
  let e = go pc in
  let seg = Array.sub prog pc (e - pc) in
  (seg, split_setup seg)

(* what a thread's timing starts from: its first port item (OUT, IN, AT,
   DRV, OUTC, INC), WAIT, or timer op (ADDT, SETT, TIME: a hold counts
   from there) *)
let first_item (o : B.op) = match o with Out _ | In _ | At _ | Drv _ | Outc _ | Inc _ | Wait _ | Addt _ | Sett _ | Time _ -> true | _ -> false

(* The cycles from go's slot-0 cycle (cycle 0 of the slot table) to the
   first item's reaching its port, from [pc], for a thread with [k] slots
   whose first slot table entry is [first]: its first op is in X at
   [first] + 1, each later one at the issue rule (Barrel_model.issue:
   exact at 1, 2, 4, 8 slots, an upper bound at others), along every
   path (both ways of a branch, JMP and CALL followed, RET back to the
   CALL (r3-b2), [max_seg] ops at
   most a path; the latest), then the pipe. *)
let use_now_after_frame = ref (Sys.getenv_opt "JS_BARREL_NOW_AFTER_FRAME" <> Some "0")
let use_lead_ready = ref (Sys.getenv_opt "JS_BARREL_LEAD_READY" <> Some "0")

(* r4: a path's length in the ready walk. At [max_seg] (64) it cut
   stuffing's sender, whose first OUT comes after its bit subroutine's
   loop (8 passes, about 110 ops): declared 141, first item in X at 256.
   Variant A's issue model (4 cycles an op at 1 slot) had hidden it; C's
   is about 2. A loop's passes are not known here, so a longer walk is a
   larger estimate, not a bound (the 4096 steps end it too) *)
let max_walk = 256

let ready_cycles ?(first = 0) (prog : B.op array) pc k =
  let best = ref 0 and steps = ref 0 in
  (* r3-b2: [ret]: the return PCs of the CALLs followed (a RET goes back
     there; a path ends at a RET only at the entry's own level) *)
  let rec walk ?(ret = []) pc st n =
    incr steps;
    let at = if pc >= 0 && pc < Array.length prog && !steps < 4096 then Some prog.(pc) else None in
    match at with
    | None -> best := max !best (R.issue_now st)
    | Some o ->
        let st = { st with R.last = st.R.last } in
        let f = Barrel_time.facts o in
        let t =
          if n = 0 then (
            st.R.base <- first + 1;
            st.R.last <- [ (first + 1, f) ];
            first + 1)
          else R.issue st f
        in
        (* r4-arm: a send's start delay (ADDT now+d, then its AT): the
           send starts at T, where the reference's starts (fb_tx: d = 104,
           its first bit 104 cycles after the ADDT) *)
        let lead =
          match o with
          | Addt { b = I d; base = 1 } when !use_lead_ready ->
              let rec at i = if i >= Array.length prog || i > pc + 8 then false else match prog.(i) with At _ -> true | o' when first_item o' || B.jumps o' -> false | _ -> at (i + 1) in
              if at (pc + 1) then d else 0
          | _ -> 0
        in
        if first_item o || n >= max_walk then best := max !best (t + lead)
        else (
          match o with
          | Jmp { target } -> walk ~ret target st (n + 1)
          | Call { target } -> walk ~ret:((pc + 1) :: ret) target st (n + 1)
          | B { cc = Always; target } -> walk ~ret target st (n + 1)
          | B { target; _ } | Bi { target; _ } | Dbnz { target; _ } ->
              walk ~ret target { st with R.last = st.R.last } (n + 1);
              walk ~ret (pc + 1) st (n + 1)
          | Ret when ret <> [] -> walk ~ret:(List.tl ret) (List.hd ret) st (n + 1)
          | Ret | Done | Fail _ -> best := max !best t
          | _ -> walk ~ret (pc + 1) st (n + 1))
  (* /r3-b2 *)
  in
  walk pc (R.issue_start k) 0;
  !best + R.pipe

(* r4-t: a hold right after a drive (drive p; hold n: DRV; ADDT now+n),
   trimmed to the reference's drive-to-next-step time. The reference
   counts the drive (1) and then n cycles: the next step starts n + 1
   after the drive. The thread's DRV issues at d, its ADDT at a (T = a +
   n), the WAIT passes at its first slot at or after T, and the next step's
   first op (its effect: a DRV, an RDP...) issues some ops later; at one
   slot that is 24 cycles more than n (onewire's reset: low 28824, not
   28801, and its presence read lands in the next slot). Here the issue
   rule (Barrel_model, the thread's slots) gives the DRV-to-effect time of
   each path into the ADDT (every CALL of its subroutine); when they
   agree, the ADDT's n is set so that this time is n + 1 rounded to the
   thread's slot gap (holds after the T chain's first one count from T:
   Barrel_lower's hold chain). JS_BARREL_HOLD_TRIM=0: off. *)
let hold_effect (o : B.op) =
  match o with
  | Drv _ | Rdp _ | Out _ | In _ | At _ | Outc _ | Inc _ | Time _ | Evt _ | Cin _ | Sett _ | Addt _ | Pstat _ | Push _ | Pop _ | Chk _ | Done | Fail _ -> true
  | _ -> false

let trim_holds (prog : B.op array) ~lo ~hi ~k =
  let inr pc = pc >= lo && pc < hi in
  let targeted = Hashtbl.create 64 in
  for pc = lo to hi - 1 do
    match Barrel_code.target prog.(pc) with Some t -> Hashtbl.add targeted t pc | None -> ()
  done;
  let targeters e = Hashtbl.find_all targeted e in
  (* from the ADDT at [pc] (its DRV at pc - 1), returning to [ret]: the
     DRV-to-effect cycles for an ADDT of [n'], or None *)
  let path pc ret n' =
    let st = R.issue_start k in
    let g = st.R.g in
    let t_drv = R.issue_now st in
    st.R.last <- [ (t_drv, Barrel_time.facts prog.(pc - 1)) ];
    let t_addt = ref 0 in
    let rec go pc ret ~waited steps =
      if steps > 64 || not (inr pc) then None
      else
        let o = prog.(pc) in
        let t = R.issue st (Barrel_time.facts o) in
        match o with
        | _ when waited && hold_effect o -> Some (t - t_drv)
        | Wait { src0; src1; _ } when (not waited) && src0 = B.src_t && src1 = B.src_none ->
            (* T = the ADDT's issue + n'; it passes at its first slot at or after *)
            let tt = !t_addt + n' in
            let pass = if tt <= t then t else t + ((tt - t + g - 1) / g * g) in
            st.R.base <- pass;
            st.R.last <- [ (pass, Barrel_time.facts o) ];
            go (pc + 1) ret ~waited:true (steps + 1)
        | Jmp { target } | B { cc = Always; target } -> go target ret ~waited (steps + 1)
        | Call { target } -> go target ((pc + 1) :: ret) ~waited (steps + 1)
        | Ret -> ( match ret with r :: rest -> go r rest ~waited (steps + 1) | [] -> None)
        | _ when B.jumps o -> None
        | _ when hold_effect o -> None
        | _ -> go (pc + 1) ret ~waited (steps + 1)
    in
    (* the ADDT itself *)
    t_addt := R.issue st (Barrel_time.facts prog.(pc));
    go (pc + 1) ret ~waited:false 0
  in
  for pc = lo + 1 to hi - 1 do
    match (prog.(pc - 1), prog.(pc)) with
    | Drv _, Addt { b = I n; base = 1 } when not (Hashtbl.mem targeted pc) && n > 0 -> (
        (* the subroutine the pair is in: the nearest CALL target at or
           before the DRV with straight ops up to it *)
        let call_target e = Hashtbl.mem targeted e && List.for_all (fun c -> match prog.(c) with Call _ -> true | _ -> false) (targeters e) in
        let rec back e =
          if e < lo then `Main
          else if Hashtbl.mem targeted e && List.exists (fun c -> match prog.(c) with Call _ -> true | _ -> false) (targeters e) then `Sub e
          else if e < pc - 1 && B.jumps prog.(e) then `Main
          else back (e - 1)
        in
        let rets =
          match back (pc - 1) with
          | `Main -> Some [ [] ]
          | `Sub e when call_target e && (e = lo || B.jumps prog.(e - 1)) -> Some (List.map (fun c -> [ c + 1 ]) (targeters e))
          | `Sub _ -> None
        in
        match rets with
        | None -> ()
        | Some rets ->
            let g = (R.issue_start k).R.g in
            let want = (n + 1 + (g / 2)) / g * g in
            (* the fixed part: the time at an aligned n' that blocks the WAIT, less n' *)
            let big = 16 * g in
            let fixed = List.map (fun r -> Option.map (fun t -> t - big) (path pc r big)) rets in
            (match fixed with
            | Some f :: rest when List.for_all (( = ) (Some f)) rest ->
                let n' = want - f in
                if n' >= big && n' <= R.t_max && Sys.getenv_opt "JS_BARREL_HOLD_TRIM" <> Some "0" then prog.(pc) <- Addt { b = I n'; base = 1 }
            | _ -> ()))
    | _ -> ()
  done
(* /r4-t *)

(* r4-t1-host (F3): yield, a 1P package whose blocked thread requests
   leave the data SRAM port to the host (barrel.ml [mem_req]): no slot
   entry is kept empty (Pkg.slot_entries 8) if the image shows that every
   8 cycles have a cycle with no memory op going (data1p's contract:
   data1p_props.ml 9, 10). [free_cycle prog table threads] shows it:
   - an empty entry is such a cycle in every 8 (the table repeats every 8
     cycles; a thread's op is in X 2 cycles after its slot);
   - thread t with n entries has n X cycles in any 8; they are all memory
     ops going only if t goes n memory ops in a row (no other op, no
     bubble, no blocked op between). From one op of t to its next: the
     next address, or an ~on vector (a fire replaces the fetch); a blocked
     op retries (a free cycle), an OUTC replayed from its stash pops
     nothing (not a memory op), a host start comes in a frame of its own,
     long after any host write. So the longest such run is at most R =
     (the longest run of consecutive memory ops in t's reachable code) +
     (its ~on entries) x (the longest run at the start of a vector: each
     fire disarms its entry, and arming it again is an ON, not a memory
     op). R < n for some thread gives the free cycle. A thread with all 8
     entries issues each cycle at most, so the issue rule's bubbles (an
     LD / LDX / POP whose result the next op reads; a port op, POP, PUSH,
     OUTC, INC, before a port user) end a run too (CAN's POP, ST pairs:
     runs of 2).
   [threads]: (tid, start PCs, ~on entries, entries). Error: why not *)
let yield = pkg.data_sram = Chip_pkg.Pkg.One_port && Chip_pkg.Pkg.has pkg "yield"

let mem_op (o : B.op) = match o with Ld _ | St _ | Ldx _ | Stx _ | Push _ | Pop _ | Outc _ | Inc _ -> true | _ -> false

let mem_run ?(every = false) (prog : B.op array) starts ons =
  let n = Array.length prog in
  let seen = Array.make n false in
  let rec go = function
    | [] -> ()
    | i :: rest when i < 0 || i >= n || seen.(i) -> go rest
    | i :: rest ->
        seen.(i) <- true;
        let o = prog.(i) in
        let next = (if Barrel_code.terminal o then [] else [ i + 1 ]) @ Option.to_list (Barrel_code.target o) in
        go (next @ rest)
  in
  go starts;
  (* [every]: the thread has all 8 entries (an X cycle each cycle); then two
     ops the issue rule separates by 2 or more (a late result read next, a
     port op then a port user: Barrel_model.separation) have an empty X
     cycle between them, which ends the run *)
  let joined i = (not every) || R.separation (Barrel_time.facts prog.(i - 1)) (Barrel_time.facts prog.(i)) <= 1 in
  let run i = let k = ref 0 in while i + !k < n && mem_op prog.(i + !k) && (!k = 0 || joined (i + !k)) do incr k done; !k in
  let straight = ref 0 and vec = ref 0 in
  Array.iteri
    (fun i o ->
      if seen.(i) then (
        if mem_op o then straight := max !straight (run i);
        match o with B.On { target; _ } when target >= 0 && target < n -> vec := max !vec (run target) | _ -> ()))
    prog;
  !straight + (ons * !vec)

let free_cycle prog table threads =
  if Array.exists (fun e -> e < 0) table then Ok ()
  else
    let runs = List.map (fun (tid, starts, ons, k) -> (tid, mem_run ~every:(k >= 8) prog starts ons, k)) threads in
    if List.exists (fun (_, r, k) -> r < k) runs then Ok ()
    else
      Error
        (Printf.sprintf "no free data SRAM cycle in 8 shown (%s)"
           (String.concat ", " (List.map (fun (t, r, k) -> Printf.sprintf "thread %d: memory-op run %d, %d entries" t r k) runs)))

let rec build ?(caps = Barrel_caps.current ()) ?(asks = []) ?(limit = max_slots) ?why ~board (members : (Ir.instance * Barrel.inst) list) ~(copies : Ir.copy list) =
  let asks0 = asks in
  let problems = ref [] and gaps = ref [] and asks = ref asks in
  let problem fmt = Printf.ksprintf (fun s -> if not (List.mem s !problems) then problems := !problems @ [ s ]) fmt in
  let gap fmt = Printf.ksprintf (fun s -> if not (List.mem s !gaps) then gaps := !gaps @ [ s ]) fmt in
  if List.length members > max_threads then problem "threads %d > %d" (List.length members) max_threads;
  (* r4-usbfs: an inverted copy of a pin whose port has the pair (tport
     section 9, x9 pair: aux = ~pin, with the pin) takes that port's aux
     through a clock net (bchip 0x3210 + k: the port, 0x3220 + pin: 4 +
     k); the lowering drives the copy only as the pair (Barrel_lower
     pair_chain) *)
  let phys_ix = function Ir.Ui i -> i | Uo i -> 8 + i | Uio i -> 16 + i in
  let paired, copies =
    List.partition
      (fun (c : Ir.copy) ->
        match (H.port_of_phys (phys_ix c.from), H.port_of_phys (phys_ix c.pin)) with
        | Some sp, Some cp -> c.inverted && cp < Js_asic.Bchip.drive_pins && (Js_asic.Bchip.pin_feat sp).pair
        | _ -> false)
      copies
  in
  if copies <> [] && not caps.Barrel_caps.copy then gap "copies: %d pin copies (bchip has no copy path)" (List.length copies);
  Option.iter (fun w -> gap "yield: one slot entry kept empty (%s)" w) why;
  let polys = ref [] in
  let poly_of wp =
    let rec ix i = function [] -> None | x :: r -> if x = wp then Some i else ix (i + 1) r in
    match ix 0 !polys with
    | Some i -> i
    | None ->
        polys := !polys @ [ wp ];
        let i = List.length !polys - 1 in
        if i >= max_polys then problem "CRC table entries %d > %d" (i + 1) max_polys;
        i
  in
  let next_ch = ref 0 in
  (* the chip channels: with the cursor / thresh tokens a channel the code
     MARKs takes chip channel 0-1 (Bchan.has_cursor), one with a threshold
     2-3 (Bchan.has_thr), others 4-7 first, then 3 down to 0; without them
     in order *)
  let used = Array.make max_chans false in
  let alloc_ch kind =
    let order = match kind with `Cur -> [ 0; 1 ] | `Thr -> [ 2; 3 ] | `Any -> [ 4; 5; 6; 7; 3; 2; 1; 0 ] in
    if not (caps.Barrel_caps.rewind || caps.thresh) then (
      let c = !next_ch in
      incr next_ch;
      c)
    else
      match List.find_opt (fun c -> c < max_chans && not used.(c)) order with
      | Some c ->
          used.(c) <- true;
          incr next_ch;
          c
      | None ->
          problem "channels: no free chip channel %s" (match kind with `Cur -> "0-1 (take cursor)" | `Thr -> "2-3 (threshold)" | `Any -> "");
          incr next_ch;
          !next_ch + max_chans
  in
  let chan_thr = Hashtbl.create 4 (* chip channel -> has_room ~words *) in
  (* condition entries: (key, low, owned), in allocation order (a
     position; numbers after all threads: [cond_num]) *)
  let cents = ref [] and cflags = ref 0 in
  let cond_fix = ref [] (* (base, length, local entry -> position, local flag -> chip flag, local net -> local entry) *) in
  let cond_init = Hashtbl.create 8 (* r3-de: tid -> its first start's cond ops (Lay.cond_init), its entry -> position map *) in
  let cond_pos (c : Lay.cond) key =
    let rec find i = function
      | [] -> None
      | (k, _, owned) :: r -> if k = key && (not owned) && not c.owned then Some i else find (i + 1) r
    in
    match find 0 !cents with
    | Some i ->
        cents := List.mapi (fun j (k, l, o) -> if j = i then (k, l || c.low, o) else (k, l, o)) !cents;
        i
    | None ->
        cents := !cents @ [ (key, c.low, c.owned) ];
        List.length !cents - 1
  in
  (* clock nets (data ports driving a clock pin) and pin drivers: each
     clock pin's data ports, collected over the threads, allocated after *)
  let ckuse = ref [] (* (clock pin, its data ports, instance) *) in
  let boot = ref [] (* (port, mode idle bits, co ext) *) in
  let chans = ref [] (* chip ch, Ir.channel *) in
  let code = ref [] (* reversed blocks *) and pc = ref 0 in
  let shared = Hashtbl.create 8 (* Barrel.code_key -> (entries, chip chans) *) in
  let tables = ref [] (* (copy's table base placeholder id, words) *) and table_words = ref 0 in
  let table_fix = ref [] (* (pc of an LDX, offset into the table region) *) in
  (* the pin mux: pin -> port (identity without it) *)
  let pmap, pinmux =
    if not pkg.mux then (Fun.id, [])
    else (
      let used = Hashtbl.create 16 in
      let use q (m, x) =
        if q >= 0 && q < Chip_pkg.Pkg.pins then (
          let m0, x0 = Option.value ~default:(0, []) (Hashtbl.find_opt used q) in
          Hashtbl.replace used q (m0 lor m, List.sort_uniq compare (x0 @ x)))
      in
      List.iter
        (fun (_, (bi : Barrel.inst)) ->
          match bi.lowered with
          | None -> ()
          | Some r ->
              Array.iter (fun o -> List.iter (fun q -> use q (0, [])) (op_pins o)) (Barrel_code.layout_a r.code).a_ops;
              List.iter (fun (q, m, x) -> use q (m, x)) r.layout.pneeds;
              List.iter (fun (q, _, _) -> use q (0, [])) r.layout.boot;
              List.iter (fun (_, dp) -> use dp (0, [])) r.layout.co)
        members;
      let uses = List.sort compare (Hashtbl.fold (fun q mx acc -> (q, needs_of mx) :: acc) used []) in
      match allocate_pins uses with
      | Ok m ->
          let f q = match List.assoc_opt q m with Some p -> p | None -> q in
          (f, List.sort compare (List.map (fun (q, p) -> (p, q)) m))
      | Error l ->
          List.iter (fun m -> problem "%s" m) l;
          (Fun.id, []))
  in
  (* lx-data: page-relative LDX / STX (arrays) and shared LD / ST, fixed
     once the pages are placed: (pc, thread, `Page offset | `Shared (reg id, word)) *)
  let lx_fix = ref [] in
  let shared_words = ref [] (* (reg id, word k), program order: the shared region *) in
  let shared_word ik = match List.find_index (( = ) ik) !shared_words with Some j -> j | None -> shared_words := !shared_words @ [ ik ]; List.length !shared_words - 1 in
  let shared_flags = Hashtbl.create 4 (* a shared var's id -> its chip soft flag *) in
  let lx_marked (o : B.op) = match o with Ldx { off; _ } | Stx { off; _ } -> Lay.is_page_rel off | Ld { off; _ } | St { off; _ } -> Lay.is_shared off | _ -> false in
  (* /lx-data *)
  let threads =
    List.mapi
      (fun tid ((ii : Ir.instance), (bi : Barrel.inst)) ->
        match bi.lowered with
        | None ->
            problem "%s: not compiled (%s)" bi.name (Option.value ~default:"?" bi.error);
            None
        | Some r ->
            let lay = r.layout in
            let pchans = chans_of ii.process in
            (* Barrel.code_key: the one copy rule (review D3: by process
               name alone, two placements of a process on other pins ran
               the first one's code, on its pins) *)
            let key = Barrel.code_key bi in
            let entries, chmap =
              (* lx-data: page-relative and shared words are the thread's own code *)
              let lx_own = List.exists (function Barrel_code.Op o -> lx_marked o | Barrel_code.Lab _ -> false) r.code in
              match if lx_own then None else Option.bind key (Hashtbl.find_opt shared) with
              | Some x -> x
              | None ->
                  (* a new copy of the code *)
                  let chmap =
                    List.map
                      (fun id ->
                        let c =
                          alloc_ch
                            (if List.mem id lay.cursor then `Cur else if List.exists (fun (c, _) -> c = id) lay.thrs then `Thr else `Any)
                        in
                        (match Hashtbl.find_opt pchans id with Some ch -> chans := !chans @ [ (c, ch, tid) ] | None -> ());
                        c)
                      lay.chans
                  in
                  let la = Barrel_code.layout_a r.code in
                  let base = !pc in
                  let tbase = !table_words in
                  List.iter (fun (off, ws) -> tables := (tbase + off, ws) :: !tables) lay.tables;
                  table_words := !table_words + r.tables;
                  let ch c = match List.nth_opt chmap c with Some x -> x land 7 | None -> problem "%s: channel index %d unmapped" bi.name c; 0 in
                  (* the code's threshold j -> chip channel c's (2-3), source 20 + c - 2 *)
                  let thr_src j =
                    match List.nth_opt lay.thrs j with
                    | None ->
                        problem "%s: threshold %d unmapped" bi.name j;
                        0
                    | Some (id, k) -> (
                        match List.find_index (( = ) id) lay.chans with
                        | Some i when i < List.length chmap ->
                            let c = List.nth chmap i in
                            if c < B.thr_first || c >= B.thr_first + B.thr_channels then problem "%s: threshold channel at chip channel %d" bi.name c;
                            Hashtbl.replace chan_thr c k;
                            B.src_thr ((c - B.thr_first) land 1)
                        | _ ->
                            problem "%s: threshold channel %d unmapped" bi.name id;
                            0)
                  in
                  let src s =
                    match chan_src s with
                    | Some (c, b) -> b + ch c
                    | None -> if s >= B.src_thr 0 && s < B.src_thr B.thr_channels then thr_src (s - B.src_thr 0) else s
                  in
                  (* the code's condition entries and soft flags -> the image's *)
                  (* lx-data: a shared var's flag is the program's, one for all its threads *)
                  let shared_ids = List.filter_map (fun (k, _, id, _) -> if k = Ir.Shared then Some id else None) (regs_of ii.process) in
                  let fmap =
                    Array.init lay.flags (fun j ->
                        match List.nth_opt lay.lx.flag_ids j with
                        | Some v when List.mem v shared_ids -> (
                            match Hashtbl.find_opt shared_flags v with
                            | Some f -> f
                            | None ->
                                let f = !cflags in
                                incr cflags;
                                Hashtbl.replace shared_flags v f;
                                f)
                        | _ ->
                            let f = !cflags in
                            incr cflags;
                            f)
                  in
                  (* /lx-data *)
                  let emap = Array.make (List.length lay.conds) 0 in
                  List.iteri
                    (fun k (c : Lay.cond) ->
                      (* r3-g: an entry reading itself (a long stable's P): `S *)
                      let src : Lay.csrc -> _ = function Cpin p -> `P p | Cflag j -> `F fmap.(j) | Cent j when j = k -> `S | Cent j -> `E emap.(j) | Czero -> `Z in
                      emap.(k) <- cond_pos c (src c.a, src c.b, c.lut, (c.held, c.count_to, c.pair, c.filt), c.thr, c.ts))
                    lay.conds;
                  let reloc k (o : B.op) : B.op =
                    let o = Barrel_code.retarget (fun t -> t + base) o in
                    let o = if pkg.mux then map_op pmap o else o in
                    match o with
                    | Push x -> Push { x with ch = ch x.ch }
                    | Pop x -> Pop { x with ch = ch x.ch }
                    | Chk x ->
                        let c = ch x.ch in
                        if x.sub <> B.Check && c >= B.cursor_channels then problem "%s: take cursor op on chip channel %d" bi.name c;
                        Chk { x with ch = c }
                    | Outc x -> Outc { x with ch = ch x.ch }
                    | Inc x -> Inc { x with ch = ch x.ch }
                    | Wait x -> Wait { x with src0 = src x.src0; src1 = src x.src1 }
                    | On x -> On { x with src = src x.src }
                    | Evt x -> Evt { x with src = src x.src }
                    | Crc x -> Crc { x with poly = (match List.nth_opt r.polys x.poly with Some wp -> poly_of wp land 3 | None -> x.poly) }
                    (* lx-data *)
                    | (Ldx { off; _ } | Stx { off; _ }) when Lay.is_page_rel off ->
                        lx_fix := (base + k, tid, `Page (off - Lay.page_rel)) :: !lx_fix;
                        o
                    | (Ld { off; _ } | St { off; _ }) when Lay.is_shared off ->
                        (match List.nth_opt lay.lx.shared (off - Lay.shared_base) with
                        | Some ik -> lx_fix := (base + k, tid, `Shared (shared_word ik)) :: !lx_fix
                        | None -> problem "%s: shared word %d unmapped" bi.name (off - Lay.shared_base));
                        o
                    (* /lx-data *)
                    | Ldx x when x.off >= Lay.table_base ->
                        table_fix := (base + k, tbase + (x.off - Lay.table_base)) :: !table_fix;
                        Ldx x
                    | o -> o
                  in
                  let ops = Array.mapi reloc la.a_ops in
                  cond_fix := (base, Array.length ops, emap, fmap, Array.of_list lay.nets, bi.name) :: !cond_fix;
                  if lay.cond_init <> [] then Hashtbl.replace cond_init tid (lay.cond_init, emap) (* r3-de *);
                  code := ops :: !code;
                  pc := !pc + Array.length ops;
                  let entries = List.map (fun (n, l) -> (n, base + Barrel_code.resolve la.a_label l)) r.entries in
                  let x = (entries, chmap) in
                  Option.iter (fun k -> Hashtbl.replace shared k x) key;
                  x
            in
            ignore chmap;
            let homes = lay.homes in
            let regs =
              List.map
                (fun (k, name, id, w) ->
                  let offs =
                    List.init (H.words_of_width w) (fun j ->
                        match List.assoc_opt (id, j) homes with Some (Lay.Page o) -> o | Some (Reg _) -> -2 | None -> -1)
                  in
                  { H.r_name = name; r_kind = (match k with Ir.Param -> H.Param | Result -> Result | Var -> Var | Shared -> Var (* lx-data: shared vars *)); r_width = w; r_offs = offs })
                (regs_of ii.process)
            in
            (* the thread's line k -> its chip ports (one port per pin) *)
            let ports = List.mapi (fun k (tx, rx, ck) -> (k, List.filter (fun p -> p >= 0) (List.sort_uniq compare (tx @ rx @ Option.to_list ck)))) lay.ports in
            let ports = if pkg.mux then List.map (fun (k, ps) -> (k, List.sort_uniq compare (List.map pmap ps))) ports else ports in
            if r.ons > Js_asic.Barrel.on_entries then problem "%s: %d ~on entries; package %s has %d a thread" bi.name r.ons pkg.name Js_asic.Barrel.on_entries;
            (* clock-out: the clock pin takes the data port's clock net, or,
               when several data ports clock it in turn (JTAG's tap and
               scan, QSPI's spi and quad), a shared clock (allocated below) *)
            List.iter
              (fun (cp, dp) ->
                if cp >= Js_asic.Bchip.drive_pins then problem "%s: clock pin %s cannot be driven" bi.name (Trace.pin_name (H.phys_of_port cp))
                else
                  match List.find_opt (fun (c, _, _) -> c = cp) !ckuse with
                  | Some (_, dps, _) when List.mem dp dps -> ()
                  | Some (_, dps, n) -> ckuse := List.map (fun ((c, _, _) as u) -> if c = cp then (cp, dps @ [ dp ], n) else u) !ckuse
                  | None -> ckuse := !ckuse @ [ (cp, [ dp ], bi.name) ])
              (if pkg.mux then List.map (fun (cp, dp) -> (cp, pmap dp)) lay.co else lay.co);
            List.iter (fun (p, m, x) -> let p = if pkg.mux then pmap p else p in if not (List.mem_assoc p !boot) then boot := !boot @ [ (p, (m, x)) ]) lay.boot;
            List.iter
              (fun ((_ : Ir.pin), ph) ->
                let i = match ph with Ir.Ui i -> i | Uo i -> 8 + i | Uio i -> 16 + i in
                if H.port_of_phys i = None then problem "%s: pin %s is the host SPI's" bi.name (Trace.pin_name i))
              ii.pins;
            let slots =
              match (bi.slots_a, bi.alone_a) with
              | Some s, _ -> s
              | None, Some s ->
                  (* its transfers fit, the work between two of them does not
                     at any slot count: it runs, late there *)
                  gap "%s: late between transfers at any slot count (runs with %d, its transfers' own)" bi.name s;
                  s
              | None, None ->
                  problem "%s: slots > 8" bi.name;
                  8
            in
            Some (tid, ii, bi, r, entries, regs, ports, slots))
      members
  in
  let threads = List.filter_map Fun.id threads in
  (* r4 / r4-size: more entries wanted than the table has: a thread whose
     transfers alone fit fewer (alone_a) than its count with the work
     between them runs at its transfers' own count, late between transfers
     (as one whose work between fits no count, above); the one that gives
     up the most first, until the table holds them. If even all of them
     at their transfers' own count don't fit, nothing changes (the table
     check below refuses the image). dshot/quad: 4 x 4 > 8 -> 4 + 1 + 1 + 1 *)
  let threads =
    let a = Array.of_list threads in
    let total () = Array.fold_left (fun s (_, _, _, _, _, _, _, k) -> s + k) 0 a in
    let alone_total =
      Array.fold_left (fun s (_, _, (bi : Barrel.inst), _, _, _, _, k) -> s + match bi.alone_a with Some x when x < k -> x | _ -> k) 0 a
    in
    if total () <= limit || alone_total > limit then threads
    else (
      while total () > limit do
        let best = ref None in
        Array.iteri
          (fun i (_, _, (bi : Barrel.inst), _, _, _, _, k) ->
            match bi.alone_a with
            | Some s when s < k -> ( match !best with Some (_, _, d) when d >= k - s -> () | _ -> best := Some (i, s, k - s))
            | _ -> ())
          a;
        match !best with
        | None -> assert false (* alone_total <= limit *)
        | Some (i, s, _) ->
            let tid, ii, bi, r, entries, regs, ports, k = a.(i) in
            gap "%s: late between transfers: runs with %d slots, its transfers' own (%d fit between them; the table has %d)" bi.name s k limit;
            a.(i) <- (tid, ii, bi, r, entries, regs, ports, s)
      done;
      Array.to_list a)
  in
  (* r3-b1: the slot entries no thread needs go to the threads: each, in
     order, to the next even count (1 -> 2 -> 4 -> 8) while the table has
     room. The timing checks hold at more slots (an op issues no later),
     and the reference has no issue latency: a thread whose timing the
     checks do not bound (an ~on handler against the next edge, a wait's
     reaction before a their-clock transfer, a hold between drives) runs
     closer to it. The fit report keeps the counts needed.
     JS_BARREL_SPARE=0: the counts needed only. *)
  (* not a thread with a delay from an op's issue (ADDT now+): the
     compiler sizes it for its own slot count (dshot's gap after a frame,
     ADDT now+half: at more slots each frame starts earlier, and the
     drift adds a frame), when it has port items *)
  let now_timed (bi : Barrel.inst) =
    match bi.lowered with
    | Some r ->
        (* with port items (a frame's end is the port's, the delay the op's:
           sized for the slots); drives alone (ons) only gain *)
        let ops = (Barrel_code.layout_a r.code).a_ops in
        if not !use_now_after_frame then
          Array.exists (function B.Addt { base = 1; _ } -> true | _ -> false) ops && Array.exists (function B.Out _ | B.Outc _ -> true | _ -> false) ops
        else
          (* r4-arm: only where such a delay may be issued behind a
             frame: back from the ADDT along every path (fall-through and
             jumps to it, through register work and branches) an OUT,
             OUTC, AT or CALL comes before any drive, port stop, PCFG or
             wait (dshot's gap behind its frame's CALL, ws2812's reset
             after its pixel loop: sized for their slots). A hold after a
             drive or a wait (jtag's TRST pulse, qspi's CS setup, can_fd's
             timeouts) is timed from its op at any slot count *)
          let n = Array.length ops in
          let preds = Array.make n [] in
          Array.iteri
            (fun i o ->
              let falls = match o with B.Jmp _ | Ret | Done | Fail _ | B { cc = Always; _ } -> false | _ -> true in
              if falls && i + 1 < n then preds.(i + 1) <- i :: preds.(i + 1);
              match Barrel_code.target o with Some t when t >= 0 && t < n -> preds.(t) <- i :: preds.(t) | _ -> ())
            ops;
          let seen = Hashtbl.create 64 in
          let rec behind depth i =
            if depth > 48 || Hashtbl.mem seen i then false
            else (
              Hashtbl.replace seen i ();
              match ops.(i) with
              | B.Out _ | Outc _ | At _ | Call _ -> true
              | Alu _ | Ld _ | Ldi _ | Ldx _ | St _ | Stx _ | Nop | B _ | Bi _ | Jmp _ | Dbnz _ -> List.exists (behind (depth + 1)) preds.(i)
              | _ -> false)
          in
          let found = ref false in
          Array.iteri
            (fun i o ->
              match o with
              | B.Addt { base = 1; _ } ->
                  Hashtbl.reset seen;
                  if List.exists (behind 0) preds.(i) then found := true
              | _ -> ())
            ops;
          (* r4-lowerfix (rev-lower 7): an OUTC frame too *)
          !found && Array.exists (function B.Out _ | B.Outc _ -> true | _ -> false) ops
    | None -> false
  in
  let need = List.fold_left (fun s (_, _, _, _, _, _, _, k) -> s + k) 0 threads in
  let threads =
    if need > limit || Sys.getenv_opt "JS_BARREL_SPARE" = Some "0" then threads
    else
      let a = Array.of_list threads in
      let total () = Array.fold_left (fun s (_, _, _, _, _, _, _, k) -> s + k) 0 a in
      let bumped = ref true in
      while !bumped do
        bumped := false;
        Array.iteri
          (fun i (tid, ii, bi, r, entries, regs, ports, k) ->
            let k' = if k < 2 then 2 else if k < 4 then 4 else 8 in
            if k < 8 && total () - k + k' <= limit && not (now_timed bi) then (
              a.(i) <- (tid, ii, bi, r, entries, regs, ports, k');
              bumped := true))
          a
      done;
      Array.to_list a
  in
  (* /r3-b1 *)
  (* the clock nets: a shared clock pin of 3 or 4 data ports takes all 4
     (pin driver 3; a missing one repeats the last), shared pins of 2 a
     pair each (nets 0-1, 2-3: driver 1 + j), then the single ones *)
  let cknets = ref [] and pindrv = ref [] in
  (* r4-usbfs *)
  List.iter
    (fun (c : Ir.copy) ->
      match (H.port_of_phys (phys_ix c.from), H.port_of_phys (phys_ix c.pin)) with
      | Some sp, Some cp ->
          if List.exists (fun (c', _, _) -> c' = cp) !ckuse then problem "copy: pin %s is also a clock pin" (Trace.pin_name (phys_ix c.pin))
          else ckuse := !ckuse @ [ (cp, [ (if pkg.mux then pmap sp else sp) ], "copy") ]
      | _ -> ())
    paired;
  (* /r4-usbfs *)
  let shared, single = List.partition (fun (_, dps, _) -> List.length dps > 1) !ckuse in
  let wide, pairs = List.partition (fun (_, dps, _) -> List.length dps > 2) shared in
  let nck = Js_asic.Bchip.ck_nets in
  (match wide with
  | [] -> ()
  | (cp, dps, name) :: rest ->
      if List.length dps > nck then problem "%s: clock pin %s driven by %d ports (a shared clock takes %d)" name (Trace.pin_name (H.phys_of_port cp)) (List.length dps) nck
      else if rest <> [] || pairs <> [] || single <> [] then problem "%s: a clock pin of %d ports takes all %d clock nets" name (List.length dps) nck
      else (
        cknets := List.init nck (fun k -> List.nth dps (min k (List.length dps - 1)));
        pindrv := [ (cp, 3) ]));
  if wide = [] then
    List.iteri
      (fun j (cp, dps, name) ->
        if j < nck / 2 then (
          cknets := !cknets @ dps;
          pindrv := !pindrv @ [ (cp, 1 + j) ])
        else problem "%s: shared clock pins %d > %d" name (j + 1) (nck / 2))
      pairs;
  List.iter
    (fun (cp, dps, _) ->
      let k = List.length !cknets in
      if wide <> [] then ()
      else if k >= Js_asic.Bchip.ck_nets then problem "clock nets %d > %d" (k + 1) Js_asic.Bchip.ck_nets
      else (
        cknets := !cknets @ dps;
        pindrv := !pindrv @ [ (cp, 4 + k) ]))
    single;
  if !next_ch > max_chans then problem "channels %d > %d" !next_ch max_chans;
  (* condition entries: those needing a counter or a net in 0-3 *)
  let ne = List.length !cents in
  let lows = List.filter (fun i -> let _, l, _ = List.nth !cents i in l) (List.init ne Fun.id) in
  (* r4-netf: filtered entries first (the filter is on entries 0 .. cond_filters - 1) *)
  let filtered i = let (_, _, _, (_, _, _, filt), _, _), _, _ = List.nth !cents i in filt > 1 in
  let lows = List.filter filtered lows @ List.filter (fun i -> not (filtered i)) lows in
  if List.length (List.filter filtered lows) > pkg.cond_filters then problem "condition entries with the filter %d > %d" (List.length (List.filter filtered lows)) pkg.cond_filters;
  let rest = List.filter (fun i -> not (List.mem i lows)) (List.init ne Fun.id) in
  if ne > Cond_net.entries then problem "condition entries %d > %d" ne Cond_net.entries;
  if List.length lows > Cond_net.low_entries then problem "condition entries with a counter or a net %d > %d" (List.length lows) Cond_net.low_entries;
  if !cflags > 8 then problem "soft flags %d > 8" !cflags;
  let cond_num = Array.make ne 0 in
  List.iteri (fun n i -> cond_num.(i) <- n land 7) (lows @ rest);
  (* r4-casc: a cascade's high entry (ts 3) right after its low (the same
     pair code); both are lows, so both have a counter *)
  List.iteri
    (fun i ((_, _, _, (_, _, pair, _), _, ts), _, _) ->
      if ts = 3 then
        let lo = List.find_opt (fun j -> cond_num.(j) = cond_num.(i) - 1) (List.init ne Fun.id) in
        match lo with
        | Some j when let (_, _, _, (_, _, pj, _), _, tj), _, _ = List.nth !cents j in pj = pair && tj <> 3 -> ()
        | _ when List.length lows > Cond_net.low_entries -> () (* reported above *)
        | _ -> problem "condition entry %d: a cascade's high entry not right after its low" cond_num.(i))
    !cents;
  let conds_img =
    let by_num = List.sort compare (List.mapi (fun i _ -> (cond_num.(i), i)) !cents) in
    List.map
      (fun (_, i) ->
        let (a, b, lut, (held, cto, _, filt), thr, ts), _, _ = List.nth !cents i in
        let s = function `P p -> p | `F f -> Js_asic.Cond.src_flag + (f land 7) | `E j -> Js_asic.Cond.src_entry + cond_num.(j) | `S -> Js_asic.Cond.src_entry + cond_num.(i) | `Z -> 40 in
        (* r3-g: count-to *)
        let mode = if cto then Some Js_asic.Cond.m_count_to else if held then Some Js_asic.Cond.m_held else None in
        (Js_asic.Cond.src_word (s a) (s b), lut, (match mode with Some mode -> Js_asic.Cond.ctl_word ~ts ~mode ~n:1 () | None -> Js_asic.Cond.ctl_word ~mode:0 ~n:filt ()), thr))
      by_num
  in
  (* the boot program: each port's idle (mode idle bits; clock-out's ext
     register; a STOP puts the pin there), then DONE; run by the host
     before cycle 0 (Bhost section 2) *)
  let boot_ops =
    List.concat_map
      (fun (p, (m, x)) ->
        (* the mode, the clock-out register, then STOP: the port's level and
           drive go to the idle ones only at an item's end or a STOP *)
        if m = 0 && x = [] then []
        else
          (if m <> 0 then [ B.Pcfg { p; reg = 0; sub = 0; b = I m } ] else [])
          @ List.map (fun (k, v) -> B.Pcfg { p; reg = 3; sub = k; b = I v }) x
          @ [ B.Pabort { p } ])
      !boot
  in
  let boot_pc = if boot_ops = [] then None else Some !pc in
  if boot_ops <> [] then code := Array.of_list (boot_ops @ [ B.Done ]) :: !code;
  let prog = Array.concat (List.rev !code) in
  (* r4-t: holds after drives, at the threads' slots *)
  List.iter
    (fun (base, len, _, _, _, name) ->
      match List.filter (fun (_, _, (bi : Barrel.inst), _, _, _, _, _) -> bi.name = name) threads with
      | [ (_, _, _, _, _, _, _, k) ] -> trim_holds prog ~lo:base ~hi:(base + len) ~k
      | _ -> ())
    !cond_fix;
  (* the code's entries, soft flags and nets, numbered *)
  List.iter
    (fun (base, len, emap, fmap, nets, name) ->
      let e k = if k < Array.length emap then cond_num.(emap.(k)) else (problem "%s: condition entry %d unmapped" name k; k) in
      let f j = if j < Array.length fmap then fmap.(j) land 7 else (problem "%s: soft flag %d unmapped" name j; j) in
      let net k = if k < Array.length nets then (let g = e nets.(k) in if g >= 4 then problem "%s: net %d in entry %d" name k g; g land 3) else k in
      let masks m g = List.fold_left (fun acc j -> if m land (1 lsl j) <> 0 then acc lor (1 lsl g j) else acc) 0 (List.init 8 Fun.id) in
      let src s =
        if s >= 120 then B.src_level (e (s - 120))
        else if s >= 84 && s < 88 then B.src_fired (e (s - 84))
        else if s >= 116 && s < 120 then B.src_fired (e (s - 112))
        else s
      in
      let cp p = B.cond_port (e (p - 24)) in
      for k = base to base + len - 1 do
        prog.(k) <-
          (match prog.(k) with
          | Wait x -> Wait { x with src0 = src x.src0; src1 = src x.src1 }
          | On x -> On { x with src = src x.src }
          | Evt x -> Evt { x with src = src x.src }
          | Pcfg ({ p; reg; b = I m; _ } as x) when B.is_cond_port p && reg = B.ca_sflg -> Pcfg { x with b = I (masks m f lor (masks (m lsr 8) f lsl 8)) }
          | Pcfg ({ p; reg; b = I m; _ } as x) when B.is_cond_port p && reg = B.ca_clr -> Pcfg { x with b = I (masks m e lor (masks (m lsr 8) e lsl 8)) }
          | Pcfg { p; reg; b = R _; _ } when B.is_cond_port p && (reg = B.ca_sflg || reg = B.ca_clr) ->
              problem "%s: a register-form SFLG / CLR (the image cannot renumber its masks)" name;
              prog.(k)
          | Pcfg ({ p; _ } as x) when B.is_cond_port p -> Pcfg { x with p = cp p }
          | Pstat ({ p; _ } as x) when B.is_cond_port p -> Pstat { x with p = cp p }
          | Pabort { p } when B.is_cond_port p -> Pabort { p = cp p }
          | Cin x -> Cin { x with k = e x.k }
          | Pcfg ({ reg = 0; b = I v; _ } as x) when v land pm_ck <> 0 -> Pcfg { x with b = I ((v land lnot 0xC0) lor (net ((v lsr 6) land 3) lsl 6)) }
          | Pcfg ({ reg = 3; sub; b = I v; _ } as x) when sub = x_rnet && v land 1 = 1 -> Pcfg { x with b = I ((v land lnot 6) lor (net ((v lsr 1) land 3) lsl 1)) }
          (* r4-usbfs: the line register's esel (x9 bits 4:3, with end
             bit 2), set from the LDI just before (configure's form) *)
          | Pcfg { reg = 3; sub; b = R r; _ } when sub = Barrel_lower.Pm.x_line && k > base -> (
              (match prog.(k - 1) with
              | Ldi ({ rd; imm } as l) when rd = r ->
                  if imm land 4 <> 0 then prog.(k - 1) <- Ldi { l with imm = (imm land lnot 0x18) lor (net ((imm lsr 3) land 3) lsl 3) }
              | _ -> problem "%s: a line register (x9) not set by the LDI before it (the image cannot renumber its net)" name);
              prog.(k))
          | Pcfg { reg; sub; b = R _; _ } when (reg = 0 || (reg = 3 && sub = x_rnet)) && Array.length nets > 0 ->
              problem "%s: a register-form PCFG of a net field (the image cannot renumber its nets)" name;
              prog.(k)
          | o -> o)
      done)
    !cond_fix;
  if Array.length prog > prog_words then problem "program %d words > %d" (Array.length prog) prog_words;
  (* data: pages, tables, rings *)
  let next = ref 0 in
  let pages =
    List.map
      (fun (tid, _, _, (r : L.result), _, _, _, _) ->
        let n = max 1 ((r.page + H.page_words - 1) / H.page_words) in
        let p = !next / H.page_words in
        next := !next + (n * H.page_words);
        (tid, p, n))
      threads
  in
  let tables_at = !next in
  next := !next + !table_words;
  (* lx-data: the shared vars' words, after the tables *)
  let shared_at = !next in
  next := !next + List.length !shared_words;
  let page_of tid = match List.find_opt (fun (t, _, _) -> t = tid) pages with Some (_, p, _) -> p * H.page_words | None -> 0 in
  (* a shared word as its thread's LD / ST offset (page + off, 10 bits) and as its host offset *)
  let shared_off tid j = shared_at + j - page_of tid in
  (* /lx-data *)
  (* packing: a byte FIFO whose code moves pairs *)
  let packed = Hashtbl.create 8 in
  (* a pair also moves as one 16-bit port word (INC, OUTC of a byte channel) *)
  let width_of c = List.find_map (fun (c', (ch : Ir.channel), _) -> if c' = c then Some ch.chan_width else None) !chans in
  Array.iter
    (fun (o : B.op) ->
      match o with
      | Push { ch; pair = true; _ } | Pop { ch; pair = true; _ } -> Hashtbl.replace packed ch ()
      | (Inc { ch; n; _ } | Outc { ch; n; _ }) when n > 8 && width_of ch = Some 8 -> Hashtbl.replace packed ch ()
      | _ -> ())
    prog;
  let byte_rings = ref [] in
  let rings =
    List.map
      (fun (c, (ch : Ir.channel), tid) ->
        let pk = Hashtbl.mem packed c && ch.chan_width <= 8 in
        (* the bytes capability: every byte FIFO two a ring word, whatever its code moves *)
        let bytes = caps.Barrel_caps.bytes && (not pk) && ch.chan_width <= 8 && ch.chan_depth > 1 in
        if bytes then byte_rings := (ch.chan_name, ch.chan_depth) :: !byte_rings;
        let size = if pk || bytes then (ch.chan_depth + 1) / 2 else ch.chan_depth * H.words_of_width ch.chan_width in
        let size = max 1 size in
        let base = !next in
        next := !next + size;
        (* the threshold: flag = count < thr, count in ring entries (a byte
           of a byte ring, a word else), so "room >= k items" *)
        let thr =
          match Hashtbl.find_opt chan_thr c with
          | None -> 0
          | Some k ->
              if pk then problem "%s: has_room ~words:%d on a packed byte FIFO (no threshold)" ch.chan_name k;
              let u = if bytes then 1 else H.words_of_width ch.chan_width in
              let t = ((ch.chan_depth - k) * u) + 1 in
              if t < 1 || t > 0xfff then problem "%s: threshold %d out of range" ch.chan_name t;
              t
        in
        (c, ch, tid, pk, { H.ch = c; base = base land 1023; size; bytes; thr }))
      !chans
  in
  (if !byte_rings <> [] && not Barrel_caps.chip.bytes then
     let saved = List.fold_left (fun a (_, d) -> a + d - ((d + 1) / 2)) 0 !byte_rings in
     asks :=
       !asks
       @ [ Printf.sprintf "byte rings: %d FIFOs (data SRAM %d words, %d without; the largest %s)" (List.length !byte_rings) !next (!next + saved)
             (let n, d = List.fold_left (fun (n, d) (n', d') -> if d' > d then (n', d') else (n, d)) ("", 0) !byte_rings in Printf.sprintf "%s, %d bytes in %d words" n d ((d + 1) / 2)) ]);
  if !next > data_words then problem "data SRAM %d words > %d (pages %d, tables %d, rings %d)" !next data_words tables_at !table_words (!next - tables_at - !table_words);
  (* the LDX offsets, now that the table region is placed *)
  List.iter (fun (k, off) -> match prog.(k) with Ldx x -> prog.(k) <- Ldx { x with off = tables_at + off } | _ -> ()) !table_fix;
  (* lx-data: arrays at their page's words, shared words at theirs *)
  List.iter
    (fun (k, tid, fix) ->
      let abs = match fix with `Page rel -> (page_of tid + rel) land 1023 | `Shared j -> shared_off tid j land 1023 in
      prog.(k) <-
        (match prog.(k) with
        | Ldx x -> Ldx { x with off = abs }
        | Stx x -> Stx { x with off = abs }
        | Ld x -> Ld { x with off = abs }
        | St x -> St { x with off = abs }
        | o -> o))
    !lx_fix;
  (* /lx-data *)
  (* each entry's first start: its pre-run and ready copy after the code
     (one per entry PC; dropped, whole, if they do not fit) *)
  let extra = ref [] and at = ref (Array.length prog) in
  let add ops =
    let pc = !at in
    extra := !extra @ ops;
    at := !at + List.length ops;
    pc
  in
  let split = Hashtbl.create 8 in
  (* r3-de: the held entries count from the board's start. proto.mli's
     stable counts from reset (the interpreter's cycle 0, the RTL's ready
     cycle); a counter configured with the load has counted through it,
     the boot and the pre-runs, so a [stable] would hold at once. The
     ready copy zeroes every held entry's counter (CLR cnt mask) just
     before its first timed op (the first item, a hold or a WAIT: where
     its ready cycle is counted to, the RTL's cycle 0): the copy goes on
     past the segment, every path up to its first timed op (or CALL), and
     there a CLR, that op and a JMP back into the code after it; at most [max_trace] ops,
     else the CLR ends the copy. *)
  let held_mask = List.fold_left (fun m (j, (_, _, ctl, _)) -> if ctl land 3 = Js_asic.Cond.m_held then m lor (1 lsl (8 + j)) lor (if Sys.getenv_opt "JS_IMAGE_CLR_INLINE" <> Some "0" then 1 lsl j else 0) (* r4-t: and its fired bit *) else m) 0 (List.mapi (fun j c -> (j, c)) conds_img) in
  let with_clr (ops : B.op list) =
    let clr = B.Pcfg { p = B.cond_port 0; reg = B.ca_clr; sub = 0; b = I held_mask } in
    let rec ins = function [] -> [ clr ] | o :: r when first_item o -> clr :: o :: r | o :: r -> o :: ins r in
    if held_mask = 0 then ops else ins ops
  in
  let max_trace = 48 in
  (* the code from [from] up to each path's first timed op, copied to
     [base]: branches between copied ops retargeted, the rest as they are *)
  let trace_copy from base =
    let clr = B.Pcfg { p = B.cond_port 0; reg = B.ca_clr; sub = 0; b = I held_mask } in
    let idx = Hashtbl.create 16 and slots = ref [] and n = ref 0 and queue = Queue.create () in
    let push x = slots := x :: !slots; incr n in
    let rec chain pc =
      if !n > max_trace || pc < 0 || pc >= Array.length prog then raise Exit
      else if Hashtbl.mem idx pc then push (`Copy pc)
      else (
        Hashtbl.replace idx pc !n;
        let o = prog.(pc) in
        (* r4-t: a CALL of a straight subroutine with no timed op (an
           outlined assignment, a run-time length's ticks) is copied in
           whole: the CLR goes at the first timed op itself, not at the
           first CALL (modbus: ~20 ops, 250 cycles early at 1 slot) *)
        let straight_body target =
          let rec go k acc =
            if k >= Array.length prog || List.length acc > 16 then None
            else
              match prog.(k) with
              | Ret -> Some (List.rev acc)
              | op when first_item op -> None
              | B _ | Bi _ | Dbnz _ | Jmp _ | Call _ | Done | Fail _ | On _ | Off _ -> None
              | op -> go (k + 1) (op :: acc)
          in
          go target []
        in
        match o with
        | Call { target } when Sys.getenv_opt "JS_IMAGE_CLR_INLINE" <> Some "0" && (match straight_body target with Some b -> !n + List.length b <= max_trace | None -> false) ->
            List.iter (fun op -> push (`Op op)) (Option.get (straight_body target));
            chain (pc + 1)
        | _ ->
        (* /r4-t *)
        if first_item o || (match o with Call _ -> true | _ -> false) then (push (`Op clr); push (`Op o); push (`Op (B.Jmp { target = pc + 1 })))
        else
          match o with
          | Done | Fail _ | Ret -> push (`Orig pc)
          | Jmp { target } | B { cc = Always; target } -> push (`Orig pc); Queue.add target queue
          | B { target; _ } | Bi { target; _ } | Dbnz { target; _ } -> push (`Orig pc); Queue.add target queue; chain (pc + 1)
          | _ -> push (`Orig pc); chain (pc + 1))
    in
    match
      chain from;
      while not (Queue.is_empty queue) do
        let t = Queue.pop queue in
        if not (Hashtbl.mem idx t) then chain t
      done
    with
    | exception Exit -> None
    | () ->
        let at t = base + Hashtbl.find idx t in
        Some
          (List.rev_map
             (function
               | `Op o -> o
               | `Copy pc -> B.Jmp { target = at pc }
               | `Orig pc -> (
                   match prog.(pc) with
                   | (B _ | Bi _ | Dbnz _ | Jmp _) as o -> Barrel_code.retarget at o
                   | o -> o))
             !slots)
  in
  (* /r3-de *)
  (* r3-de: the copied paths first; without them if that does not fit;
     then the CLR alone *)
  let build_firsts ?(clr_only = false) ~trace () =
    extra := [];
    at := Array.length prog;
    Hashtbl.reset split;
    List.iter
      (fun (tid, _, _, _, entries, _, _, _) ->
        (* r3-de: the thread's run-time tick selects, renumbered, head each pre-run *)
        let ci =
          match Hashtbl.find_opt cond_init tid with
          | None -> []
          | Some (ops, emap) ->
              List.map (fun (o : B.op) -> match o with Pcfg ({ p; _ } as x) when B.is_cond_port p -> B.Pcfg { x with p = B.cond_port cond_num.(emap.(p - 24)) } | o -> o) ops
        in
        (* /r3-de *)
        List.iter
          (fun (_, pc) ->
            if not (Hashtbl.mem split pc) then
              let seg, p = setup_segment prog pc in
              let n = Array.length seg in
              let f =
                (* r3-de: with held entries, a ready copy always (its CLR) *)
                if held_mask <> 0 && clr_only then (None, add (with_clr [] @ [ B.Jmp { target = pc } ]))
                else if held_mask <> 0 then
                  let pre = if p = [] && ci = [] then None else Some (add (ci @ List.map (fun i -> seg.(i)) p @ [ B.Done ])) in
                  let kept = List.map (fun i -> seg.(i)) (List.filter (fun i -> not (List.mem i p)) (List.init n Fun.id)) in
                  let tail = if (not trace) || List.exists first_item kept then None else trace_copy (pc + n) (!at + List.length kept) in
                  match tail with
                  | Some t -> (pre, add (kept @ t))
                  | None when p = [] && not trace -> (pre, add (with_clr [] @ [ B.Jmp { target = pc } ]))
                  | None -> (pre, add (with_clr kept @ [ B.Jmp { target = pc + n } ]))
                else (* /r3-de *)
                if p = [] then (None, pc)
                else
                  let pre = add (List.map (fun i -> seg.(i)) p @ [ B.Done ]) in
                  let kept = List.filter (fun i -> not (List.mem i p)) (List.init n Fun.id) in
                  if kept = List.init (List.length kept) (fun j -> List.length p + j) then (Some pre, pc + List.length p)
                  else (Some pre, add (List.map (fun i -> seg.(i)) kept @ [ B.Jmp { target = pc + n } ]))
              in
              Hashtbl.replace split pc f)
          entries)
      threads
  in
  let over () = Array.length prog + List.length !extra > prog_words in
  build_firsts ~trace:true ();
  if over () then build_firsts ~trace:false ();
  (* at last, no pre-runs: only the CLR *)
  if over () && held_mask <> 0 then build_firsts ~clr_only:true ~trace:false ();
  (* /r3-de *)
  let fits = Array.length prog + List.length !extra <= prog_words in
  (* r4-size: without the ready copies the held counters do not start at
     the instance's first start: the image does not fit *)
  if (not fits) && held_mask <> 0 && Array.length prog <= prog_words then
    problem "program %d words + first starts (the held counters' CLR) %d > %d" (Array.length prog) (List.length !extra) prog_words;
  let prog = if fits then Array.append prog (Array.of_list !extra) else prog in
  (* the slot table (as below): each thread's first entry *)
  let table = slot_table (List.map (fun (tid, _, _, _, _, _, _, slots) -> (tid, slots)) threads) in
  let first_slot tid = match List.find_opt (fun i -> table.(i) = tid) (List.init 8 Fun.id) with Some i -> i | None -> 0 in
  let first_of tid pc slots =
    let pre, ready_pc = match Hashtbl.find_opt split pc with Some f when fits -> f | _ -> (None, pc) in
    { H.pre; ready_pc; ready = ready_cycles ~first:(first_slot tid) prog ready_pc slots }
  in
  (* rev-tport 1: a repeating TX word rotates the port's whole register
     (tport section 2's legal items): 16 bits, no keep, no arb *)
  Array.iteri
    (fun k (o : B.op) ->
      match o with
      | (Out { f; n = _; _ } | Outc { f; _ }) when f.tx && f.rep && (not f.seg) && (f.keep || f.arb || (match o with Out { n = N 16; _ } | Outc { n = 16; _ } -> false | _ -> true)) ->
          problem "word %d (%s): a repeating TX word must be 16 bits, without keep or arb (tport: it rotates the whole register)" k (B.show o)
      | _ -> ())
    prog;
  let words =
    Array.mapi
      (fun k o ->
        match B.encode_a o with
        | w -> w
        | exception Invalid_argument m ->
            problem "word %d (%s) does not encode: %s" k (B.show o) m;
            0)
      prog
  in
  let data =
    List.map (fun (_, p, n) -> (p * H.page_words, Array.make (n * H.page_words) 0)) pages
    @ List.map (fun (off, ws) -> (tables_at + off, Array.of_list ws)) (List.rev !tables)
    @ (if !shared_words = [] then [] else [ (shared_at, Array.make (List.length !shared_words) 0) ]) (* lx-data *)
  in
  let threads_img =
    List.map
      (fun (tid, (ii : Ir.instance), (bi : Barrel.inst), _, entries, regs, ports, slots) ->
        let _, page, _ = List.find (fun (t, _, _) -> t = tid) pages in
        let fifos =
          List.filter_map
            (fun (c, (ch : Ir.channel), t, pk, _) ->
              if t = tid then Some { H.f_name = ch.chan_name; f_ch = c; f_width = ch.chan_width; f_depth = ch.chan_depth; f_to_host = ch.to_host; f_packed = pk } else None)
            rings
        in
        ignore ii;
        let firsts = List.map (fun (n, pc) -> (n, first_of tid pc slots)) entries in
        (* lx-data: shared words at the program's; each array element a host reg [name[i]] (a host array's a param) *)
        let lay = (List.find (fun (t, _, _, _, _, _, _, _) -> t = tid) threads |> fun (_, _, _, (r : L.result), _, _, _, _) -> r.layout) in
        let regs =
          List.map
            (fun (r : H.reg) ->
              { r with r_offs = List.map (fun o -> if Lay.is_shared o then (match List.nth_opt lay.lx.shared (o - Lay.shared_base) with Some ik -> shared_off tid (shared_word ik) | None -> -1) else o) r.r_offs })
            regs
          @ List.concat_map
              (fun (name, elt, len, off, host) ->
                let ne = H.words_of_width elt in
                List.init len (fun i -> { H.r_name = Printf.sprintf "%s[%d]" name i; r_kind = (if host then H.Param else H.Var); r_width = elt; r_offs = List.init ne (fun k -> off + (i * ne) + k) }))
              lay.lx.arrays
        in
        (* /lx-data *)
        { H.tid; inst = bi.name; process = bi.process; page; t_slots = slots; entries; firsts; regs; fifos; ports })
      threads
  in
  let want = List.map (fun (t : H.thread) -> (t.tid, t.t_slots)) threads_img in
  let used = List.fold_left (fun s (_, k) -> s + k) 0 want in
  if used > limit then
    (if limit < 8 then
       problem "slot entries %d > %d (a 1P package keeps one empty: the host's data SRAM cycles%s)" used limit
         (match why with Some w -> "; yield: " ^ w | None -> "")
     else problem "slot entries %d > 8" used);
  (* r3-b1: the fit report's count: the entries needed (spares aside) *)
  let used = if used <= limit then need else used in
  (* /r3-b1 *)
  let table = slot_table want in
  if used <= limit then
    List.iter (fun (t, k) -> if not (slot_gaps_ok table (t, k)) then problem "slot table: thread %d's %d entries are not evenly spaced (H6)" t k) want;
  (* r4-t1-host (F3, yield): every 8 cycles a free data SRAM cycle, or
     the entry stays empty after all (built again at 7) *)
  match
    if limit = 8 && yield && used <= limit then
      free_cycle prog table
        (List.map (fun (tid, _, _, (r : Barrel_lower.result), entries, _, _, slots) ->
             let readies = List.concat_map (fun (t : H.thread) -> if t.tid = tid then List.map (fun (_, (f : H.first)) -> f.ready_pc) t.firsts else []) threads_img in
             let starts = List.map snd entries @ readies in
             (tid, starts, r.ons, slots)) threads)
    else Ok ()
  with
  | Error w -> build ~caps ~asks:asks0 ~limit:7 ~why:w ~board members ~copies
  | Ok () ->
  (* /r4-t1-host *)
  let image =
    {
      H.board;
      prog = words;
      data;
      slot_table = table;
      threads = threads_img;
      chans = List.map (fun (_, _, _, _, c) -> c) rings;
      (* r3-de: the CRC table holds each poly MSB-aligned in 32 bits (Bhost
         polys; the CRC op's feedback is bit 31, Bisa section 3) *)
      polys = List.map (fun (w, p) -> (w, (p lsl (32 - w)) land 0xFFFFFFFF)) !polys;
      conds = conds_img;
      cknets = !cknets;
      pindrv = !pindrv;
      boot = boot_pc;
      pinmux;
      chip_id = H.chip_id;
      gaps = !gaps;
    }
  in
  { image; problems = !problems; words = Array.length words; data_words = !next; slots_used = used; asks = !asks }

(* a whole board: its program compiled (Barrel.compile_program) *)
let of_program ~board (p : Ir.program) (insts : Barrel.inst list) =
  let caps = Barrel_caps.current () in
  build ~caps ~asks:(Barrel_caps.asks caps p) ~board (List.combine p.instances insts) ~copies:p.copies


(* ---------------- jsc -emit ---------------- *)

let file_name s = String.map (fun c -> match c with 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '-' -> c | _ -> '_') s

(* [compiled]: (board, IR, its instances). Each board's image, then each of
   Barrel.combos', as DIR/<name>.img; the fit table on stdout and in
   DIR/fit.txt: "fit <name> <ok|NO> words <n> data <n> threads <n> slots
   <n> | problems | gaps" *)
let emit_all ~dir (compiled : (string * Ir.program * Barrel.inst list) list) =
  (try Sys.mkdir dir 0o755 with Sys_error _ -> ());
  let pairs = List.concat_map (fun (b, (p : Ir.program), l) -> List.map (fun (ii, bi) -> (b, ii, bi)) (List.combine p.instances l)) compiled in
  let caps = Barrel_caps.current () in
  let boards = List.map (fun (b, (p : Ir.program), l) -> (b, build ~caps ~asks:(Barrel_caps.asks caps p) ~board:b (List.combine p.instances l) ~copies:p.copies)) compiled in
  let combos =
    List.map
      (fun (name, parts) ->
        let members =
          List.concat_map
            (fun (b, only) -> List.filter_map (fun (b', ii, (bi : Barrel.inst)) -> if b' = b && (only = [] || List.mem bi.name only) then Some (ii, bi) else None) pairs)
            parts
        in
        let copies = List.concat_map (fun (b, _) -> match List.find_opt (fun (b', _, _) -> b' = b) compiled with Some (_, p, _) -> p.copies | None -> []) parts in
        ("combo " ^ name, build ~board:name members ~copies:(List.sort_uniq compare copies)))
      Barrel.combos
  in
  let fit = Buffer.create 4096 in
  Printf.bprintf fit "--- images (hw/src/bhost.ml v%d): words <= %d, data SRAM <= %d, threads <= %d, slot entries <= %d%s\n" Js_asic.Bhost.version prog_words data_words max_threads max_slots
    (if Chip_pkg.Pkg.is_default then "" else ", package " ^ Chip_pkg.Pkg.describe pkg);
  List.iter
    (fun (name, b) ->
      let f = file_name name in
      Out_channel.with_open_text (Filename.concat dir (f ^ ".img")) (fun oc -> output_string oc (Js_asic.Bhost.to_string b.image));
      Printf.bprintf fit "fit %s %s words %d data %d threads %d slots %d | %s | %s\n" f (if b.problems = [] then "ok" else "NO") b.words b.data_words
        (List.length b.image.threads) b.slots_used (String.concat "; " b.problems) (String.concat "; " b.image.gaps);
      (* with a capability on (Barrel_caps): what this image asks of the hardware *)
      List.iter (fun a -> Printf.bprintf fit "  ask %s: %s\n" f a) b.asks)
    (boards @ combos);
  List.iter (fun (b, (p : Ir.program), _) -> Printf.bprintf fit "program %s %s\n" b p.prog_name) compiled;
  Out_channel.with_open_text (Filename.concat dir "fit.txt") (fun oc -> Buffer.output_buffer oc fit);
  print_string (Buffer.contents fit)
