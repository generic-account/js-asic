(* A differential check of the barrel back end's code transforms
   (Barrel_opt, Barrel_outline): an interpreter of ISA A (hw/src/bisa.ml
   section 3) runs a program as lowered and the program as emitted from
   each transaction entry, with the same inputs, and compares what they
   do outside the thread.

   The environment is a stream of pseudo-random draws, taken in program
   order by the ops that read the outside (IN, POP, CHK, PSTAT, TIME, EVT,
   RDP, TSMP, WAIT's source, PUSH's drop); the transforms keep those ops and
   their order, so both runs see the same values. At each blocking op an
   armed ~on entry may fire (a draw decides), cutting the op. A run stops
   at DONE or FAIL, or after [max_events] blocking ops. The log: every op
   with an effect outside (OUT, PUSH, PCFG, PSTART, PABORT, SETT, ADDT,
   DRV, SFLG, WAIT, ON, OFF, a firing, FAIL, DONE) with its operand values
   (not register numbers or addresses), then at the end the data page and
   the registers.

   The data semantics (ALU, cc, CRC, branches, OUT's word, IN's
   alignment) are hw/src/bisa_sem.ml's, over Bits: the one definition TV
   and the RTL proofs use too. The CRC poly table and IN's port word are
   draws. Not a model of the port's timing. *)
module B = Js_asic.Bisa
module C = Barrel_code

type st = {
  ops : B.op array;
  r : int array;
  mutable z : bool;
  mutable c : bool;
  mutable n : bool;
  mutable p : bool;
  mutable pc : int;
  mutable lr : int;
  page : (int, int) Hashtbl.t;
  ons : (int * int) option array; (* src, target *)
  mutable draws : int;
  seed : int;
  log : Buffer.t;
  crc_wide : int -> bool;
}

let m16 = 0xFFFF

(* the environment's k-th draw *)
let draw s =
  s.draws <- s.draws + 1;
  Hashtbl.hash (s.seed, s.draws, 0x5eed) land 0x3FFFFFFF

let init_page seed off = Hashtbl.hash (seed, off, 0xda7a) land m16
let init_reg seed r = Hashtbl.hash (seed, r, 0x4e9) land m16
let table seed a = Hashtbl.hash (seed, a, 0x7ab1e) land m16

let ld s off = match Hashtbl.find_opt s.page off with Some v -> v | None -> init_page s.seed off
let ev s fmt = Printf.ksprintf (fun x -> Buffer.add_string s.log x; Buffer.add_char s.log ';') fmt

(* the data semantics: the one definition (hw/src/bisa_sem.ml) over Bits *)
module Sem = Js_asic.Bisa_sem.Make (Hardcaml.Bits)
module Bt = Hardcaml.Bits

let w16 v = Sem.k16 v
let i16 b = Bt.to_int b land m16
let flags s : Sem.flags = { z = Bt.of_bool s.z; c = Bt.of_bool s.c; n = Bt.of_bool s.n; p = Bt.of_bool s.p }

let set_flags s (fl : Sem.flags) =
  s.z <- Bt.to_bool fl.z;
  s.c <- Bt.to_bool fl.c;
  s.n <- Bt.to_bool fl.n;
  s.p <- Bt.to_bool fl.p

let cc s c = Bt.to_bool (Sem.cc (flags s) c)

let alu s (f : B.alu) rd ra b aux =
  let v, fl = Sem.alu f ~rd:(w16 s.r.(rd)) ~a:(w16 s.r.(ra)) ~b:(w16 b) ~aux:(w16 aux) (flags s) in
  set_flags s fl;
  Option.iter (fun v -> s.r.(rd) <- i16 v) v

exception Stop of string

let blocking (o : B.op) = B.blocks o

let count s (n : B.count) = match n with N k -> k | Nr c -> Js_asic.Bisa_sem.count_of_reg s.r.(c)

(* an OUT's word in wire order (LSB first) *)
let wire ~msb k v = i16 (Sem.out_word ~msb:(Sem.b1 msb) ~n:(Sem.k 5 k) (w16 v))

(* IN: the port's q (a draw) as the op returns it *)
let align (al : B.align) k q = i16 (Sem.align_of al ~n:(Sem.k 5 k) (w16 q))

let step s ~events =
  if s.pc < 0 || s.pc >= Array.length s.ops then raise (Stop "off the end");
  let o = s.ops.(s.pc) in
  let next = s.pc + 1 in
  s.pc <- next;
  (* a blocking op: an armed ~on may cut it *)
  let fired =
    blocking o
    && (incr events;
        let d = draw s in
        let armed = List.filter (fun e -> s.ons.(e) <> None) [ 0; 1; 2; 3 ] in
        if armed <> [] && d mod 7 = 0 then (
          let e = List.nth armed (d / 7 mod List.length armed) in
          let src, t = Option.get s.ons.(e) in
          ev s "fire%d/%d" e src;
          s.ons.(e) <- None;
          s.pc <- t;
          true)
        else false)
  in
  if not fired then
    match o with
    | Nop -> ()
    | Alu { f; rd; ra; b; aux } -> alu s f rd ra (match b with R r -> s.r.(r) | I i -> i land m16) aux
    | Ldi { rd; imm } -> s.r.(rd) <- imm land m16
    | Crc { rd; rb; n; lsb; hi; poly; wide } ->
        (* the chip's poly table: a draw per entry (the same for both runs) *)
        let wide = wide || s.crc_wide poly in
        let poly32 = (table s.seed (0x10000 + poly) lsl 16) lor table s.seed (0x20000 + poly) in
        let rd1 = if wide then s.r.(rd + 1) else 0 in
        let lo, hi1 = Sem.crc ~wide:(Sem.b1 wide) ~poly32:(Sem.k 32 poly32) ~rd:(w16 s.r.(rd)) ~rd1:(w16 rd1) ~rb:(w16 s.r.(rb)) ~nm1:(Sem.k 3 (n - 1)) ~lsb:(Sem.b1 lsb) ~hi:(Sem.b1 hi) in
        s.r.(rd) <- i16 lo;
        if wide then s.r.(rd + 1) <- i16 hi1
    | Ld { rd; off } -> s.r.(rd) <- ld s off
    | St { rd; off } -> Hashtbl.replace s.page off s.r.(rd)
    | Ldx { rd; ra; off } -> s.r.(rd) <- table s.seed (s.r.(ra) + off)
    | Push { ch; rd; pair } ->
        ev s "push%d%s=%d" ch (if pair then "p" else "") s.r.(rd);
        s.p <- draw s mod 16 = 0
    | Pop { rd; ch; pair; nowait } ->
        let d = draw s in
        if nowait && d mod 8 = 0 then (s.r.(rd) <- 0; s.p <- true) else (s.r.(rd) <- (d lsr 3) land m16; s.p <- false);
        ev s "pop%d%s" ch (if pair then "p" else "")
    | Chk { ch; sub } ->
        s.z <- draw s mod 2 = 0;
        ev s "%s%d" (match sub with Check -> "chk" | Mark -> "mark" | Commit -> "commit" | Rewind -> "rewind") ch
    | Out { p; r; n; f; msb } ->
        let k = count s n in
        (* the word as it goes out (wire order), and what it carries *)
        let v = if f.tx || f.seg then wire ~msb k s.r.(r) else 0 in
        ev s "out%d/%d=%d/%d" p k v (B.pf_bits f)
    | At { p } -> ev s "at%d" p
    | Outc { p; ch; n; f; msb } ->
        let d = draw s in
        ev s "pop%d" ch;
        ev s "out%d/%d=%d/%d" p n (wire ~msb n ((d lsr 3) land m16)) (B.pf_bits f)
    | In { r; p; n; al } ->
        let k = count s n in
        let d = draw s in
        s.r.(r) <- align al k ((d lsr 3) land m16);
        s.p <- d mod 8 = 0;
        ev s "in%d/%d" p k
    | Inc { ch; p; n; al } ->
        let d = draw s in
        ev s "in%d/%d" p n;
        ev s "push%d=%d" ch (align al n ((d lsr 3) land m16));
        s.p <- d mod 8 = 0
    | Pcfg { p; reg; sub; b } -> ev s "pcfg%d/%d/%d=%d" p reg sub (match b with R r -> s.r.(r) | I i -> i land m16)
    | Pstat { r; p } -> s.r.(r) <- draw s land 0xFF; ev s "pstat%d" p
    | Cin { r; k; cnt } ->
        s.r.(r) <- (draw s lsr 3) land m16;
        s.p <- false;
        ev s "cin%d%s" k (if cnt then "c" else "")
    | Pabort { p } -> ev s "pabort%d" p
    | Time { rd } -> s.r.(rd) <- draw s land m16
    | Sett { ra } -> ev s "sett=%d" s.r.(ra)
    | Addt { b; base } -> ev s "addt%d=%d" base (match b with R r -> s.r.(r) | I i -> i land m16)
    | Drv { p; level } -> ev s "drv%d/%d" p level
    | Rdp { rd; p } -> s.r.(rd) <- draw s land 1; ignore p
    | Evt { rd; src } -> s.r.(rd) <- draw s land 1; ignore src
    | Stx { rd; ra; off } -> Hashtbl.replace s.page (0x10000 + s.r.(ra) + off) s.r.(rd)
    | Dbnz { ra; target } ->
        let v, taken = Sem.dbnz (w16 s.r.(ra)) in
        s.r.(ra) <- i16 v;
        if Bt.to_bool taken then s.pc <- target
    | B { cc = c; target } -> if cc s c then s.pc <- target
    | Bi { kind; ra; imm; target } -> if Bt.to_bool (Sem.bi kind (w16 s.r.(ra)) ~imm:(Sem.k 8 imm)) then s.pc <- target
    | Jmp { target } -> s.pc <- target
    | Call { target } ->
        s.lr <- next;
        s.pc <- target
    | Ret -> s.pc <- s.lr
    | Done -> raise (Stop "done")
    | Fail { e } -> raise (Stop (Printf.sprintf "fail %d" e))
    | Wait { src0; src1; target } ->
        (* src0 fired: on; else src1: to the target *)
        let j = src1 <> B.src_none && (src0 = B.src_none || draw s mod 2 = 0) in
        if j then s.pc <- target;
        ev s "wait%d/%d%s" src0 src1 (if j then "j" else "")
    | On { entry; src; target } ->
        s.ons.(entry) <- Some (src, target);
        ev s "on%d/%d" entry src
    | Off { mask } ->
        Array.iteri (fun e _ -> if mask land (1 lsl e) <> 0 then s.ons.(e) <- None) s.ons;
        ev s "off%d" mask

let max_events = 400
let max_steps = 200_000

(* one run: the log *)
let run ~crc_wide ~persist (la : C.laid_a) entry seed =
  let s =
    { ops = la.a_ops; r = Array.init 8 (init_reg seed); z = false; c = false; n = false; p = false; pc = C.resolve la.a_label entry; lr = 0; page = Hashtbl.create 64;
      ons = Array.make 4 None; draws = 0; seed; log = Buffer.create 256; crc_wide }
  in
  let events = ref 0 and steps = ref 0 in
  let why =
    try
      while !events < max_events do
        incr steps;
        if !steps > max_steps then raise (Stop "no event for too long");
        step s ~events
      done;
      "events"
    with Stop w -> w
  in
  let page = Hashtbl.fold (fun k v acc -> (k, v) :: acc) s.page [] |> List.sort compare in
  (* at DONE / FAIL: the page and the registers *)
  let fin =
    if why = "done" || String.starts_with ~prefix:"fail" why then
      String.concat "," (List.map (fun (k, v) -> Printf.sprintf "%d:%d" k v) page)
      ^ " regs "
      ^ String.concat "," (List.filteri (fun i _ -> persist land (1 lsl i) <> 0) (Array.to_list (Array.map string_of_int s.r)))
    else ""
  in
  (why, Buffer.contents s.log, fin)

(* the lowered and the emitted code alike from every entry over [seeds]
   seeds: the first difference. [persist]: the registers that outlive a
   transaction (promoted vars; bit i = r_i), compared at its end *)
let compare ?(seeds = 24) ?(persist = 0xFF) ~crc_wide ~entries (lowered : C.ins list) (emitted : C.ins list) =
  let la = C.layout_a lowered and lb = C.layout_a emitted in
  let diff = ref None in
  List.iter
    (fun e ->
      for seed = 1 to seeds do
        if !diff = None then
          let (w1, l1, f1) = run ~crc_wide ~persist la e seed and (w2, l2, f2) = run ~crc_wide ~persist lb e seed in
          (* a run cut by the event bound: the logs agree as far as both go *)
          let prefix a b = String.length a <= String.length b && String.sub b 0 (String.length a) = a in
          let ok =
            if w1 = "events" || w2 = "events" then prefix l1 l2 || prefix l2 l1
            else w1 = w2 && l1 = l2 && f1 = f2
          in
          if not ok then
            let rec first i = if i < String.length l1 && i < String.length l2 && l1.[i] = l2.[i] then first (i + 1) else i in
            let i = first 0 in
            let ctx s = String.sub s (max 0 (i - 60)) (min (String.length s - max 0 (i - 60)) 140) in
            diff := Some (Printf.sprintf "entry %d seed %d: %s / %s; lowered ...%s | emitted ...%s%s" e seed w1 w2 (ctx l1) (ctx l2) (if l1 = l2 then " (end state: " ^ f1 ^ " | " ^ f2 ^ ")" else ""))
      done)
    entries;
  !diff
