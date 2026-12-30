(* ISA-level differential fuzzer: random constraint-guided ISA A programs
   for up to 8 threads, run on the barrel chip's RTL (hw/src/bchip.ml in
   Cyclesim, loaded over its SPI host) and on a reference executor whose
   op meanings are the spec's: Bisa.decode_a (the encoding), Barrel_check's
   ALU and condition codes (the ISA's data semantics, compile/
   barrel_check.ml; verif/tv/isa_sem.ml is its symbolic copy), bisa.ml
   sections 1-3 for the rest (memory, channels, control, ~on, waits) and
   tport.ml section 2 for the port bus each port op writes.

   Determinism by construction: what a thread does must not depend on the
   timing. So each thread owns its data region (pages 4t..4t+3), a TX port
   and an RX port whose pin the bench holds constant (an RX word reads n
   equal bits), and channels are either pipes (one producer thread, one
   consumer thread, blocking ops only) or host-prefilled (one consumer:
   CHK and POP nowait are then deterministic). Timing-dependent results
   (TIME, PSTAT, RDP of a TX pin, IN raw) only go to r7, which no op
   reads; the reference marks r7 unknown after them. P is unknown until an
   op defines it. WAIT on T only as a delay (src1 never) after ADDT now.

   Compared per thread: status (done / failed + code / blocked), the PC of
   a blocked thread, r0..r7 (known ones), the data region; per channel the
   words left; per port the commands on the barrel's port bus (op, f, wd;
   masked where the value is timing: AT's delay, PSTAT's CLR).

   fuzz_isa.exe [-seed S] [-n N] [-v] [-repro SEED]: N programs from seed S;
   a failure is shrunk (units dropped) and printed. *)
module B = Js_asic.Bisa
module Bc = Jscompile.Barrel_check
module Bchip = Js_asic.Bchip
module Spi = Js_asic.Host_spi_model
module Cs = Hardcaml.Cyclesim
module Bits = Hardcaml.Bits
module Sim = Cs.With_interface (Bchip.I) (Bchip.O)

let m16 = 0xFFFF
let mask n = if n >= 16 then m16 else (1 lsl n) - 1

(* ------------------------------------------------------------------ *)
(* Resources *)

let tx_port t = if t < 7 then 8 + t else 0
let rx_port t = if t < 5 then 15 + t else t (* ui0..4, uio5..7 *)
let page_of t = 4 * t
let region t = (64 * t, 64)
(* the program SRAM is Bchip.prog_words (1024) words: 128 per thread *)
let prog_words = Bchip.prog_words
let prog_per = prog_words / 8
let prog_base t = prog_per * t
let ring_base c = 512 + (64 * c)

(* the bench: ui[4:0] and uio[7:5] constants *)
type bench = { ui : int; uio : int }

let rx_level bench t = let p = rx_port t in if p >= 15 then (bench.ui lsr (p - 15)) land 1 = 1 else (bench.uio lsr p) land 1 = 1

type chan_kind = Off | Pipe of int * int (* producer, consumer *) | Pre of int * int list (* consumer, words *)

type chan = { kind : chan_kind; size : int }

(* ------------------------------------------------------------------ *)
(* Programs: items with symbolic labels *)

type item = Lbl of string | Op of ((string -> int) -> B.op) | Raw of int | Noisy of int * B.op (* noise bits, op *)

type thread_prog = {
  tid : int;
  units : item list list; (* main body units; unit i is preceded by label b<i> *)
  term : item list; (* the end *)
  subs : item list list; (* subroutines, each ends with RET *)
}

type prog = { threads : thread_prog list; slots : int array; chans : chan array; bench : bench; init_mem : (int * int) list; seed : int }

let lbl t s = Printf.sprintf "t%d_%s" t s

let assemble (tp : thread_prog) =
  let body = List.concat (List.mapi (fun i u -> Lbl (lbl tp.tid (Printf.sprintf "b%d" i)) :: u) tp.units) in
  let items = body @ [ Lbl (lbl tp.tid (Printf.sprintf "b%d" (List.length tp.units))) ] @ tp.term @ List.concat (List.mapi (fun j s -> Lbl (lbl tp.tid (Printf.sprintf "s%d" j)) :: s) tp.subs) in
  let org = prog_base tp.tid in
  let tbl = Hashtbl.create 16 in
  let _ = List.fold_left (fun a it -> match it with Lbl s -> Hashtbl.replace tbl s a; a | _ -> a + 1) org items in
  let look s = match Hashtbl.find_opt tbl s with Some a -> a | None -> failwith ("label " ^ s) in
  let words = List.filter_map (function Lbl _ -> None | Op f -> Some (B.encode_a (f look)) | Raw w -> Some w | Noisy (n, o) -> Some (B.encode_a o lxor n)) items in
  if List.length words > prog_per then failwith "thread program too long";
  words

(* ------------------------------------------------------------------ *)
(* Reference executor *)

type cmd = { c_op : int; c_f : int; c_wd : int; fm : int; wm : int }

let show_cmd c = Printf.sprintf "%s f=%04x/%04x wd=%04x/%04x" (match c.c_op with 0 -> "ITEM" | 1 -> "CFG" | 2 -> "STOP" | _ -> "CLR") (c.c_f land c.fm) c.fm (c.c_wd land c.wm) c.wm
let cmd_eq a b = a.c_op = b.c_op && a.fm = b.fm && a.wm = b.wm && a.c_f land a.fm = b.c_f land b.fm && a.c_wd land a.wm = b.c_wd land b.wm

type status = Run | Done | Failed of int | Blocked

let show_status = function Run -> "run" | Done -> "done" | Failed e -> Printf.sprintf "failed %d" e | Blocked -> "blocked"

type rth = {
  t : int;
  s : Bc.st;
  mutable st : status;
  mutable r7_known : bool;
  mutable p_known : bool;
  mutable tfresh : bool;
}

type world = {
  prog_mem : int array;
  mem : int array;
  q : int Queue.t array; (* channels *)
  csize : int array;
  cmds : cmd list ref array; (* per port, reversed *)
  res : int Queue.t array; (* per port: held results (the n-bit word, wire order) *)
  bench : bench;
}

let mk_st () =
  { Bc.ops = [||]; r = Array.make 8 0; z = false; c = false; n = false; p = false; pc = 0; lr = 0; page = Hashtbl.create 1; ons = Array.make 4 None; draws = 0; seed = 0;
    log = Buffer.create 1; crc_wide = (fun _ -> false) }

let emit w p c = w.cmds.(p) := c :: !(w.cmds.(p))
let all = 0x1FFF

let item_f n (f : B.pf) = ((n - 1) land 15) lor (B.pf_bits f lsl 4)

(* the level of a source as one thread sees it: `One, `Zero, `Later (T: a
   delay), or `Unknown *)
let src_val w th src =
  if src = B.src_always then `One
  else if src = B.src_none then `Zero
  else if src = B.src_t then if th.tfresh then `Later else `Unknown
  else if src >= 24 && src < 32 then if Queue.is_empty w.q.(src - 24) then `Zero else `One
  else if src >= 56 && src < 64 then if Queue.length w.q.(src - 56) < w.csize.(src - 56) then `One else `Zero
  else `Unknown

exception Unknown_behaviour of string

let trace = ref (Sys.getenv_opt "FUZZ_TRACE" <> None)

(* one step; false: blocked (no progress) *)
let step w th =
  let s = th.s in
  (* an armed ~on whose source is 1 fires at the issue *)
  let firing = ref None in
  Array.iteri
    (fun e x ->
      match x with
      | Some (src, tg) when !firing = None -> (
          match src_val w th src with `One -> firing := Some (e, tg) | `Zero -> () | _ -> raise (Unknown_behaviour "~on source"))
      | _ -> ())
    s.ons;
  match !firing with
  | Some (e, tg) ->
      s.ons.(e) <- None;
      s.pc <- tg;
      true
  | None -> (
      let word = w.prog_mem.(s.pc land (prog_words - 1)) in
      if !trace then Printf.printf "ref t%d %03x %s\n" th.t s.pc (match B.decode_a word with o -> B.show o | exception _ -> "undef");
      match B.decode_a word with
      | exception Invalid_argument _ -> th.st <- Failed B.fail_undef; true
      | o -> (
          let next = s.pc + 1 in
          let go () = s.pc <- next; true in
          let rv r = s.r.(r) in
          let setr r v ~known = s.r.(r) <- v land m16; if r = 7 then th.r7_known <- known in
          let addr_page off = ((page_of th.t * 16) + off) land 1023 in
          match o with
          | Nop -> go ()
          | Alu { f; rd; ra; b; aux } ->
              let bv = match b with R r -> rv r | I i -> i land m16 in
              let p_in = match f with SET -> (match B.cc_of (aux land 7) with P | NP -> true | _ -> false) | _ -> false in
              Bc.alu s f rd ra bv aux;
              (* CMP CMPC TST write no register *)
              (* INS reads rd: an unknown r7 stays unknown *)
              if rd = 7 && not (List.mem f [ B.CMP; CMPC; TST ]) then th.r7_known <- (not (p_in && not th.p_known)) && (f <> INS || th.r7_known);
              if f = PAR then ();
              go ()
          | Ldi { rd; imm } -> setr rd imm ~known:true; go ()
          | Crc _ -> raise (Unknown_behaviour "crc")
          | Ld { rd; off } -> setr rd w.mem.(addr_page off) ~known:true; go ()
          | St { rd; off } -> w.mem.(addr_page off) <- rv rd; go ()
          | Ldx { rd; ra; off } -> setr rd w.mem.((rv ra + off) land 1023) ~known:true; go ()
          | Stx { rd; ra; off } -> w.mem.((rv ra + off) land 1023) <- rv rd; go ()
          | Push { ch; rd; _ } ->
              if Queue.length w.q.(ch) < w.csize.(ch) then (Queue.push (rv rd) w.q.(ch); go ()) else false
          | Pop { rd; ch; nowait; _ } ->
              if Queue.is_empty w.q.(ch) then
                if nowait then (setr rd 0 ~known:true; s.p <- true; th.p_known <- true; go ()) else false
              else (
                setr rd (Queue.pop w.q.(ch)) ~known:true;
                (* P: nowait only (bisa.ml section 3; Barrel_check clears it on every POP) *)
                if nowait then (s.p <- false; th.p_known <- true);
                go ())
          | Chk { ch } ->
              s.z <- Queue.is_empty w.q.(ch);
              s.c <- Queue.length w.q.(ch) < w.csize.(ch);
              go ()
          | Out { p; r; n; f; msb } ->
              let k = Bc.count s n in
              let v = rv r in
              emit w p { c_op = 0; c_f = item_f k f; c_wd = (if msb then Bc.wire ~msb:true k v else v); fm = all; wm = m16 };
              if f.keep && not f.tx then (* the port word q: the n bits in q[15:16-n] (Bc.align takes q) *)
                Queue.push (if rx_level w.bench th.t then (mask k lsl (16 - k)) land m16 else 0) w.res.(p);
              go ()
          | At { p } ->
              (* seg raw, last 0; level / drive the pin's (timing); late timing; wd the delay *)
              emit w p { c_op = 0; c_f = (1 lsl 8) lor (1 lsl 12); c_wd = 0; fm = (1 lsl 8) lor (1 lsl 12) lor (1 lsl 6) lor 0xF lor (1 lsl 7) lor (1 lsl 9) lor (1 lsl 10); wm = 0 };
              go ()
          | In { r; p; n; al } ->
              if Queue.is_empty w.res.(p) then false
              else
                let k = Bc.count s n in
                let v = Queue.pop w.res.(p) in
                (match al with Raw -> setr r 0 ~known:false | _ -> setr r (Bc.align al k v) ~known:true);
                s.p <- false;
                th.p_known <- false (* P := the port event flag: under is timing (an RX word without last) *);
                go ()
          | Drv { p; level } ->
              let f = (1 lsl 8) lor (1 lsl 12) lor (1 lsl 6) lor (if level land 1 = 1 then 1 lsl 5 else 0) lor (if level land 2 = 0 then 1 lsl 4 else 0) in
              emit w p { c_op = 0; c_f = f; c_wd = 1; fm = all; wm = m16 };
              go ()
          | Pcfg { p; reg; sub; b } ->
              if B.is_cond_port p then raise (Unknown_behaviour "cond");
              let v = match b with R r -> rv r | I i -> i land m16 in
              (* f[8:2] (the extended register number) only matters for reg 3 *)
              emit w p { c_op = 1; c_f = reg lor (sub lsl 2); c_wd = v; fm = (if reg = 3 then all else all land lnot (0x7F lsl 2)); wm = m16 };
              go ()
          | Pstat { r; p } ->
              emit w p { c_op = 3; c_f = 0; c_wd = 0; fm = 0; wm = 0 };
              setr r 0 ~known:false;
              go ()
          | Pabort { p } ->
              emit w p { c_op = 2; c_f = 0; c_wd = 0; fm = 0; wm = 0 };
              Queue.clear w.res.(p);
              go ()
          | Cin _ -> raise (Unknown_behaviour "cin")
          | Outc { p; ch; n; f; msb } ->
              if Queue.is_empty w.q.(ch) then false
              else
                let v = Queue.pop w.q.(ch) in
                emit w p { c_op = 0; c_f = item_f n f; c_wd = (if msb then Bc.wire ~msb:true n v else v); fm = all; wm = m16 };
                go ()
          | Inc { ch; p; n; al } ->
              if Queue.is_empty w.res.(p) || Queue.length w.q.(ch) >= w.csize.(ch) then false
              else (
                let v = Queue.pop w.res.(p) in
                Queue.push (Bc.align al n v) w.q.(ch);
                s.p <- false;
                th.p_known <- false;
                go ())
          | Time { rd } -> setr rd 0 ~known:false; go ()
          | Sett _ -> th.tfresh <- false; go ()
          | Addt { base; _ } -> if base = 1 then th.tfresh <- true; go ()
          | Rdp { rd; p } ->
              if p = rx_port th.t then setr rd (if rx_level w.bench th.t then 1 else 0) ~known:true else setr rd 0 ~known:false;
              go ()
          | Evt { rd; src } -> (
              match src_val w th src with
              | `One -> setr rd 1 ~known:true; go ()
              | `Zero -> setr rd 0 ~known:true; go ()
              | _ -> setr rd 0 ~known:false; go ())
          | B { cc; target } ->
              (match cc with P | NP when not th.p_known -> raise (Unknown_behaviour "B on P") | _ -> ());
              if Bc.cc s cc then s.pc <- target else s.pc <- next;
              true
          | Bi { kind; ra; imm; target } ->
              let v = rv ra in
              s.pc <- (if (match kind with Beq -> v = imm | Bne -> v <> imm | Bltu -> v < imm) then target else next);
              true
          | Dbnz { ra; target } ->
              s.r.(ra) <- (s.r.(ra) - 1) land m16;
              s.pc <- (if s.r.(ra) <> 0 then target else next);
              true
          | Jmp { target } -> s.pc <- target; true
          | Call { target } -> s.lr <- next; s.pc <- target; true
          | Ret -> s.pc <- s.lr; true
          | Done -> th.st <- Done; true
          | Fail { e } -> th.st <- Failed e; true
          | Wait { src0; src1; target } -> (
              match (src_val w th src0, src_val w th src1) with
              | (`One | `Later), _ -> go ()
              | `Zero, `One -> s.pc <- target; true
              | `Zero, `Zero -> false
              | _ -> raise (Unknown_behaviour "wait"))
          | On { entry; src; target } -> s.ons.(entry) <- Some (src, target); go ()
          | Off { mask } ->
              Array.iteri (fun e _ -> if mask land (1 lsl e) <> 0 then s.ons.(e) <- None) s.ons;
              go ()))

type result = {
  status : status array; (* per thread; Run: not used *)
  pcs : int array;
  regs : int option array array;
  mem : int array;
  left : int list array; (* per channel *)
  pcmds : cmd list array; (* per port, in order *)
}

let reference (p : prog) words_of =
  let w =
    { prog_mem = Array.make prog_words 0; mem = Array.make 1024 0; q = Array.init 8 (fun _ -> Queue.create ()); csize = Array.map (fun c -> c.size) p.chans;
      cmds = Array.init 20 (fun _ -> ref []); res = Array.init 32 (fun _ -> Queue.create ()); bench = p.bench }
  in
  List.iter (fun (a, v) -> w.mem.(a) <- v) p.init_mem;
  Array.iteri (fun c ch -> match ch.kind with Pre (_, ws) -> List.iter (fun x -> Queue.push x w.q.(c)) ws | _ -> ()) p.chans;
  let ths =
    List.map
      (fun tp ->
        List.iteri (fun i x -> w.prog_mem.(prog_base tp.tid + i) <- x) (words_of tp);
        let s = mk_st () in
        s.pc <- prog_base tp.tid;
        { t = tp.tid; s; st = Run; r7_known = false; p_known = false; tfresh = false })
      p.threads
  in
  let steps = ref 0 in
  let progress = ref true in
  while !progress do
    progress := false;
    List.iter
      (fun th ->
        let k = ref 0 in
        while th.st = Run && !k < 64 && step w th do
          incr k;
          incr steps;
          progress := true
        done)
      ths;
    if !steps > 200_000 then raise (Unknown_behaviour "runaway")
  done;
  let status = Array.make 8 Run and pcs = Array.make 8 0 and regs = Array.make 8 [||] in
  List.iter
    (fun th ->
      status.(th.t) <- (if th.st = Run then Blocked else th.st);
      pcs.(th.t) <- th.s.pc;
      regs.(th.t) <- Array.init 8 (fun r -> if r = 7 && not th.r7_known then None else Some th.s.r.(r)))
    ths;
  { status; pcs; regs; mem = w.mem; left = Array.map (fun q -> List.of_seq (Queue.to_seq q)) w.q; pcmds = Array.map (fun l -> List.rev !l) w.cmds }

(* ------------------------------------------------------------------ *)
(* RTL *)

type rtl = { sim : Sim.t; i : Bits.t ref Bchip.I.t; o : Bits.t ref Bchip.O.t; mutable host : int; bench_ : bench; mutable cyc : int; tap : (Cs.Node.t * Cs.Node.t * Cs.Node.t * Cs.Node.t) option; rcmds : cmd list ref array }

let names = [ "port_wr"; "port_op"; "port_f"; "port_wd"; "sched_vx"; "sched_tidx"; "pcx"; "port_replay" ]
let rtrace = Sys.getenv_opt "FUZZ_RTRACE" <> None

let config =
  { Cs.Config.default with
    is_internal_port = Some (fun s -> List.exists (fun n -> List.mem n names || (String.length n > 2 && String.sub n 0 2 = "rf")) (Hardcaml.Signal.names s)) }

let value x = Bits.to_int !x

let cycle t =
  let out = value t.o.uio_out and oe = value t.o.uio_oe in
  t.i.uio_in := Bits.of_int ~width:8 ((out land oe) lor (t.bench_.uio land lnot oe));
  t.i.ui_in := Bits.of_int ~width:8 (t.host lor (t.bench_.ui land 0x1f));
  Cs.cycle t.sim;
  if rtrace then (
    let g n = match Cs.lookup_reg_by_name t.sim n with Some r -> Bits.to_int (Cs.Reg.to_bits r) | None -> (match Cs.lookup_node_by_name t.sim n with Some x -> Bits.to_int (Cs.Node.to_bits x) | None -> -1) in
    if g "sched_vx" = 1 then Printf.printf "rtl %d X t%d pc %03x%s\n" t.cyc (g "sched_tidx") (g "pcx") (if g "port_replay" = 1 then " (replay in W)" else ""));
  (match t.tap with
  | Some (wr, op, f, wd) ->
      let wr = Bits.to_int (Cs.Node.to_bits wr) in
      if wr <> 0 then
        let c = { c_op = Bits.to_int (Cs.Node.to_bits op); c_f = Bits.to_int (Cs.Node.to_bits f); c_wd = Bits.to_int (Cs.Node.to_bits wd); fm = all; wm = m16 } in
        for p = 0 to 19 do
          if (wr lsr p) land 1 = 1 then t.rcmds.(p) := c :: !(t.rcmds.(p))
        done
  | None -> ());
  t.cyc <- t.cyc + 1

let run t n = for _ = 1 to n do cycle t done

let pins t ~cs ~sclk ~mosi =
  let b x k = if x then 1 lsl k else 0 in
  t.host <- b (not cs) 7 lor b sclk 5 lor b mosi 6

let transfer t bits =
  pins t ~cs:true ~sclk:false ~mosi:false;
  run t 2;
  let byte = ref 0 and got = ref [] in
  List.iteri
    (fun n bit ->
      if n > 0 && n mod 8 = 0 then run t Js_asic.Bhost.host_gap;
      pins t ~cs:true ~sclk:false ~mosi:bit;
      run t 2;
      pins t ~cs:true ~sclk:true ~mosi:bit;
      cycle t;
      byte := ((!byte lsl 1) lor (value t.o.uo_out lsr 7)) land 255;
      if n >= 32 && n mod 8 = 7 then got := !byte :: !got;
      cycle t)
    bits;
  pins t ~cs:true ~sclk:false ~mosi:false;
  run t 2;
  pins t ~cs:false ~sclk:false ~mosi:false;
  run t 3;
  List.rev !got

let write t addr bytes = ignore (transfer t (Spi.write addr bytes))
let read t addr n = transfer t (Spi.read addr n)
let le16 x = [ x land 255; (x lsr 8) land 255 ]
let le32 x = le16 (x land m16) @ le16 ((x lsr 16) land m16)
let rec words16 = function lo :: hi :: r -> (lo lor (hi lsl 8)) :: words16 r | _ -> []

let rtl_create bench =
  let sim = Sim.create ~config Bchip.create in
  let i = Cs.inputs sim and o = Cs.outputs ~clock_edge:Before sim in
  let node n = match Cs.lookup_node_by_name sim n with Some x -> x | None -> failwith ("no node " ^ n) in
  let tap = Some (node "port_wr", node "port_op", node "port_f", node "port_wd") in
  let t = { sim; i; o; host = 0x80; bench_ = bench; cyc = 0; tap; rcmds = Array.init 20 (fun _ -> ref []) } in
  i.rst_n := Bits.gnd;
  i.ui_in := Bits.of_int ~width:8 0x80;
  Cs.cycle sim;
  Cs.cycle sim;
  i.rst_n := Bits.vdd;
  run t 4;
  t

let rtl_reg t tid r =
  let n = Printf.sprintf "rf%d_%s" ((tid * 4) + (r / 2)) (if r land 1 = 0 then "lo" else "hi") in
  match Cs.lookup_reg_by_name t.sim n with Some x -> Bits.to_int (Cs.Reg.to_bits x) | None -> failwith ("no reg " ^ n)

let max_cycles = ref 400_000

let rtl_run (p : prog) words_of (expect_running : int) =
  let t = rtl_create p.bench in
  (* data, channels, programs, pages *)
  List.iter (fun (a, v) -> write t (0x2000 + (2 * a)) (le16 v)) p.init_mem;
  Array.iteri
    (fun c ch ->
      if ch.size > 0 then (
        (match Js_asic.Bhost.chan_ops { ch = c; base = ring_base c; size = ch.size } with Js_asic.Bhost.Write (a, bs) -> write t a bs | Js_asic.Bhost.Read _ -> assert false);
        match ch.kind with Pre (_, ws) when ws <> [] -> write t (0x4000 + (0x100 * c)) (List.concat_map le16 ws) | _ -> ()))
    p.chans;
  List.iter
    (fun tp ->
      write t (4 * prog_base tp.tid) (List.concat_map le32 (words_of tp));
      write t (0x3040 + tp.tid) [ page_of tp.tid ])
    p.threads;
  run t 50;
  let nib e = if e < 0 then 0 else 8 lor e in
  write t 0x3000 (List.init 4 (fun k -> nib p.slots.(2 * k) lor (nib p.slots.((2 * k) + 1) lsl 4)));
  write t 0x3004 [ 1 ];
  run t 20;
  List.iter (fun tp -> let pc = prog_base tp.tid in write t (0x3010 + (4 * tp.tid)) [ pc land 255; pc lsr 8 ]) p.threads;
  (* run until only the expected threads still run *)
  let started = t.cyc in
  let rec wait () =
    run t 1500;
    let r = List.hd (read t 0x3008 1) in
    if r land lnot expect_running = 0 && r land expect_running = expect_running then `Ok
    else if t.cyc - started > !max_cycles then `Timeout r
    else wait ()
  in
  let w = wait () in
  run t 4000;
  let status = Array.make 8 Run and pcs = Array.make 8 0 and regs = Array.make 8 [||] in
  List.iter
    (fun tp ->
      let tid = tp.tid in
      let b = read t (0x3010 + (4 * tid)) 4 in
      let s = List.nth b 0 in
      status.(tid) <- (if s land 4 <> 0 then Failed (List.nth b 1) else if s land 2 <> 0 then Done else if s land 1 <> 0 then Blocked else Run);
      pcs.(tid) <- List.nth b 2 lor ((List.nth b 3 land 0xF) lsl 8);
      regs.(tid) <- Array.init 8 (fun r -> Some (rtl_reg t tid r)))
    p.threads;
  (* stop every thread before the drain below: the host's pops would free
     room for a thread blocked on a full channel; the port commands seen so
     far are the result *)
  let tap_cmds = Array.map (fun l -> List.rev !l) t.rcmds in
  List.iter (fun tp -> write t (0x3012 + (4 * tp.tid)) [ 0 ]) p.threads;
  run t 50;
  let mem = Array.make 1024 0 in
  List.iter
    (fun tp ->
      let base, n = region tp.tid in
      List.iteri (fun k v -> mem.(base + k) <- v) (words16 (read t (0x2000 + (2 * base)) (2 * n))))
    p.threads;
  let left =
    Array.mapi
      (fun c ch ->
        if ch.size = 0 then []
        else
          let n = List.hd (words16 (read t (0x3104 + (8 * c)) 2)) in
          if n = 0 then [] else words16 (read t (0x4000 + (0x100 * c)) (2 * n)))
      p.chans
  in
  (w, { status; pcs; regs; mem; left; pcmds = tap_cmds }, t.cyc)

(* ------------------------------------------------------------------ *)
(* Compare *)

let compare_results (p : prog) (a : result) (b : result) =
  let errs = ref [] in
  let e fmt = Printf.ksprintf (fun s -> errs := s :: !errs) fmt in
  List.iter
    (fun tp ->
      let t = tp.tid in
      if a.status.(t) <> b.status.(t) then e "t%d status ref %s rtl %s" t (show_status a.status.(t)) (show_status b.status.(t));
      (* the host's PC of a blocked thread under B/C may be the op after it
         (the next fetch's PC: docs/reviews/fuzz.md) *)
      if a.status.(t) = Blocked && b.status.(t) = Blocked && a.pcs.(t) <> b.pcs.(t) && a.pcs.(t) + 1 <> b.pcs.(t) then e "t%d blocked pc ref %03x rtl %03x" t a.pcs.(t) b.pcs.(t);
      Array.iteri (fun r x -> match (x, b.regs.(t).(r)) with Some v, Some u when v <> u -> e "t%d r%d ref %04x rtl %04x" t r v u | _ -> ()) a.regs.(t);
      let base, n = region t in
      for k = base to base + n - 1 do
        if a.mem.(k) <> b.mem.(k) then e "mem[%03x] (t%d) ref %04x rtl %04x" k t a.mem.(k) b.mem.(k)
      done)
    p.threads;
  Array.iteri
    (fun c l ->
      if p.chans.(c).size > 0 && l <> b.left.(c) then
        e "ch%d left ref [%s] rtl [%s]" c (String.concat " " (List.map (Printf.sprintf "%04x") l)) (String.concat " " (List.map (Printf.sprintf "%04x") b.left.(c))))
    a.left;
  Array.iteri
    (fun port l ->
      let r = b.pcmds.(port) in
      let rec go i x y =
        match (x, y) with
        | [], [] -> ()
        | c :: x, d :: y -> if cmd_eq c { d with fm = c.fm; wm = c.wm } then go (i + 1) x y else e "port %d cmd %d ref %s rtl %s" port i (show_cmd c) (show_cmd { d with fm = c.fm; wm = c.wm })
        | c :: _, [] -> e "port %d cmd %d ref %s rtl (none)" port i (show_cmd c)
        | [], d :: _ -> e "port %d cmd %d ref (none) rtl %s" port i (show_cmd d)
      in
      go 0 l r)
    a.pcmds;
  List.rev !errs

(* ------------------------------------------------------------------ *)
(* Generator *)

let pick rng l = List.nth l (Random.State.int rng (List.length l))
let chance rng pr = Random.State.float rng 1.0 < pr
let rint rng lo hi = lo + Random.State.int rng (hi - lo + 1)

(* bits of w that decode_a ignores (flipping one leaves the op the same) *)
let dont_care w =
  match B.decode_a w with
  | exception _ -> 0
  | o ->
      let m = ref 0 in
      for k = 0 to 31 do
        match B.decode_a (w lxor (1 lsl k)) with o' when o' = o -> m := !m lor (1 lsl k) | _ | (exception _) -> ()
      done;
      !m

let alu_uses_aux (f : B.alu) = match f with SEL | SET | EXT | INS | BREV -> true | _ -> false

(* noise: random don't-care bits; for ALU ops that ignore aux, aux too *)
let noisy rng o =
  let w = B.encode_a o in
  let dc = dont_care w in
  let dc = match o with B.Alu { f; b = R _; _ } when not (alu_uses_aux f) -> dc lor 0xFFFF | _ -> dc in

  let n = Random.State.bits rng land dc in
  if n = 0 then Op (fun _ -> o) else Noisy (n, o)

type gctx = {
  rng : Random.State.t;
  t : int;
  produce : int list; (* pipe channels this thread pushes *)
  consume : int list; (* pipe / prefilled channels it pops *)
  pre : int list; (* prefilled channels it consumes *)
  noise : float;
}

let op g o = if chance g.rng g.noise then noisy g.rng o else Op (fun _ -> o)
let jop f = Op f
let reg g = Random.State.int g.rng 7 (* operands: r0..r6 *)
let dst g ~loop = let r = Random.State.int g.rng 8 in if loop && r = 6 then 7 else r
let imm g = pick g.rng [ 0; 1; 2; 0xFF; 0x8000; 0xFFFF; 0x7FFF; Random.State.int g.rng 0x10000; Random.State.int g.rng 16 ]

let gen_alu g ~loop =
  let rng = g.rng in
  let f = pick rng B.alu_ops in
  let rd = dst g ~loop and ra = reg g in
  let aux =
    match f with
    | SEL -> Random.State.int rng 2
    | SET -> Random.State.int rng 8
    | EXT | INS -> let pos = Random.State.int rng 16 and len = rint rng 1 16 in pos lor ((len - 1) lsl 4)
    | BREV -> Random.State.int rng 16
    | _ -> 0
  in
  let b = if alu_uses_aux f || chance rng 0.5 then B.R (reg g) else B.I (imm g) in
  let aux = match b with I _ -> 0 | R _ -> aux in
  (* SET reading P while P may be unknown: only into r7 (the reference marks it) *)
  let rd = match f with SET when (match B.cc_of (aux land 7) with P | NP -> true | _ -> false) -> 7 | _ -> rd in
  [ op g (B.Alu { f; rd; ra; b; aux }) ]

(* a register pointing into the thread's region: rX := (rX & 31) | base *)
let point g r = [ op g (B.Alu { f = AND; rd = r; ra = r; b = I 31; aux = 0 }); op g (B.Alu { f = OR; rd = r; ra = r; b = I (fst (region g.t)); aux = 0 }) ]

let pf ?(tx = false) ?(keep = false) ?(last = false) ?(seg = false) () = { B.no_flags with tx; keep; last; seg }

(* a unit that cannot jump: safe in loop bodies and subroutines *)
let rec simple g ~loop =
  let rng = g.rng in
  let tx = tx_port g.t and rx = rx_port g.t in
  let lr () = if loop then rint rng 0 5 else reg g in
  match Random.State.int rng 28 with
  | 0 | 1 | 2 | 3 | 4 -> gen_alu g ~loop
  | 5 -> [ op g (B.Ldi { rd = dst g ~loop; imm = imm g }) ]
  | 6 -> [ op g (B.Ld { rd = dst g ~loop; off = Random.State.int rng 64 }) ]
  | 7 -> [ op g (B.St { rd = reg g; off = Random.State.int rng 64 }) ]
  | 8 ->
      let r = lr () in
      point g r @ [ op g (B.Ldx { rd = dst g ~loop; ra = r; off = Random.State.int rng 32 }) ]
  | 9 ->
      let r = lr () in
      point g r @ [ op g (B.Stx { rd = reg g; ra = r; off = Random.State.int rng 32 }) ]
  | 10 | 11 ->
      (* TX word *)
      let n = if chance rng 0.2 then B.Nr (reg g) else B.N (rint rng 1 16) in
      [ op g (B.Out { p = tx; r = reg g; n; f = pf ~tx:true ~last:(chance rng 0.5) (); msb = chance rng 0.3 }) ]
  | 12 ->
      (* a driven segment of 1..32 cycles *)
      let r = lr () in
      [ op g (B.Alu { f = AND; rd = r; ra = r; b = I 31; aux = 0 }); op g (B.Alu { f = OR; rd = r; ra = r; b = I 1; aux = 0 });
        op g (B.Out { p = tx; r; n = N 1; f = pf ~tx:true ~keep:(chance rng 0.5) ~seg:true ~last:(chance rng 0.5) (); msb = false }) ]
  | 13 -> [ op g (B.Drv { p = tx; level = Random.State.int rng 4 }) ]
  | 14 ->
      (* AT then an item *)
      [ op g (B.Addt { b = I (rint rng 4 300); base = 1 }); op g (B.At { p = tx }); op g (B.Out { p = tx; r = reg g; n = N (rint rng 1 16); f = pf ~tx:true ~last:true (); msb = false }) ]
  | 15 | 16 ->
      (* RX word, a few ALU ops, IN with the same n *)
      let nr = chance rng 0.25 in
      let rs = rint rng 0 5 in
      let n = if nr then B.Nr rs else B.N (rint rng 1 16) in
      let mid = List.concat (List.init (Random.State.int rng 3) (fun _ -> gen_alu g ~loop)) in
      let mid = List.filter (function Op f -> (match f (fun _ -> 0) with B.Alu { rd; _ } -> rd <> rs | _ -> true) | Noisy (_, B.Alu { rd; _ }) -> rd <> rs | _ -> true) mid in
      let al = pick rng [ B.Lsb; Msb; Lsb; Raw ] in
      let rd = if al = Raw then 7 else dst g ~loop in
      [ op g (B.Out { p = rx; r = reg g; n; f = pf ~keep:true (); msb = false }) ] @ mid @ [ op g (B.In { r = rd; p = rx; n; al }) ]
  | 17 ->
      let mode = Random.State.int rng 8 in
      [ op g (B.Pcfg { p = tx; reg = 0; sub = 0; b = I mode }) ]
  | 18 ->
      let r = lr () in
      [ op g (B.Alu { f = AND; rd = r; ra = r; b = I 7; aux = 0 }); op g (B.Alu { f = OR; rd = r; ra = r; b = I 1; aux = 0 });
        op g (B.Pcfg { p = pick rng [ tx; rx ]; reg = rint rng 1 2; sub = 0; b = R r }) ]
  | 19 -> [ op g (B.Pcfg { p = pick rng [ tx; rx ]; reg = 3; sub = 127; b = R (reg g) }) ]
  | 20 -> [ op g (B.Pstat { r = 7; p = pick rng [ tx; rx ] }) ]
  | 21 -> [ op g (B.Pabort { p = tx }) ]
  | 22 -> [ op g (B.Time { rd = 7 }) ]
  | 23 -> [ op g (B.Rdp { rd = 7; p = tx }); op g (B.Rdp { rd = dst g ~loop; p = rx }) ]
  | 24 -> [ op g (B.Evt { rd = dst g ~loop; src = pick rng [ B.src_always; B.src_none ] }) ]
  | 25 -> (
      match (g.produce, g.consume) with
      | [], [] -> simple g ~loop
      | pr, co ->
          if pr <> [] && (co = [] || chance rng 0.5) then
            let ch = pick rng pr in
            if chance rng 0.25 then
              let n = rint rng 1 16 in
              [ op g (B.Out { p = rx; r = reg g; n = N n; f = pf ~keep:true (); msb = false }); op g (B.Inc { ch; p = rx; n; al = pick rng [ B.Lsb; Msb ] }) ]
            else [ op g (B.Push { ch; rd = reg g; pair = chance rng 0.2 }) ]
          else
            let ch = pick rng co in
            if chance rng 0.25 then [ op g (B.Outc { p = tx; ch; n = rint rng 1 16; f = pf ~tx:true ~last:(chance rng 0.5) (); msb = chance rng 0.3 }) ]
            else
              let nowait = List.mem ch g.pre && chance rng 0.5 in
              [ op g (B.Pop { rd = dst g ~loop; ch; pair = chance rng 0.2; nowait }) ])
  | 26 -> (match g.pre with [] -> simple g ~loop | l -> [ op g (B.Chk { ch = pick rng l }) ])
  | _ -> [ op g (B.Sett { ra = reg g }); op g (B.Addt { b = (if chance rng 0.5 then I (imm g) else R (reg g)); base = 0 }) ]

(* gen unit i is units[i + 1] (units[0] is the prologue), after label
   b<i+1>; the end label is b<n+1>: a forward target *)
let target g i n = lbl g.t (Printf.sprintf "b%d" (rint g.rng (i + 2) (n + 1)))

(* unit i of n in the main body *)
let unit_ g i n nsubs =
  let rng = g.rng in
  match Random.State.int rng 14 with
  | 0 | 1 | 2 | 3 | 4 | 5 -> simple g ~loop:false
  | 6 ->
      (* a forward branch *)
      let tg = target g i n in
      let cc = pick rng [ B.Always; Z; NZ; C; NC; N ] in
      [ jop (fun l -> B.B { cc; target = l tg }) ]
  | 7 ->
      let tg = target g i n in
      let kind = pick rng [ B.Beq; Bne; Bltu ] and ra = reg g and imm = pick rng [ 0; 1; Random.State.int rng 256 ] in
      [ jop (fun l -> B.Bi { kind; ra; imm; target = l tg }) ]
  | 8 ->
      (* a DBNZ loop on r6 *)
      let k = rint rng 1 4 in
      let top = lbl g.t (Printf.sprintf "loop%d" i) in
      let body = List.concat (List.init (rint rng 1 3) (fun _ -> simple g ~loop:true)) in
      [ op g (B.Ldi { rd = 6; imm = k }); Lbl top ] @ body @ [ jop (fun l -> B.Dbnz { ra = 6; target = l top }) ]
  | 9 -> if nsubs = 0 then simple g ~loop:false else let j = Random.State.int rng nsubs in [ jop (fun l -> B.Call { target = l (lbl g.t (Printf.sprintf "s%d" j)) }) ]
  | 10 ->
      (* waits *)
      let tg = target g i n in
      (match Random.State.int rng 4 with
      | 0 -> [ jop (fun l -> B.Wait { src0 = B.src_always; src1 = pick rng [ B.src_always; B.src_none ]; target = l tg }) ]
      | 1 -> [ jop (fun l -> B.Wait { src0 = B.src_none; src1 = B.src_always; target = l tg }) ]
      | 2 -> [ op g (B.Addt { b = I (rint rng 1 200); base = 1 }); jop (fun l -> B.Wait { src0 = B.src_t; src1 = B.src_none; target = l tg }) ]
      | _ -> (
          match g.consume with
          | [] -> [ op g (B.Addt { b = R (reg g); base = 1 }); op g (B.Addt { b = I (rint rng 1 100); base = 1 }); jop (fun l -> B.Wait { src0 = B.src_t; src1 = B.src_none; target = l tg }) ]
          | l -> let c = pick rng l in [ jop (fun lk -> B.Wait { src0 = B.src_chan c 0; src1 = B.src_none; target = lk tg }) ]))
  | 11 ->
      (* ~on: armed always (fires at the next issue) or never, OFF *)
      let tg = target g i n in
      let e = Random.State.int rng 4 in
      if chance rng 0.5 then [ jop (fun l -> B.On { entry = e; src = B.src_always; target = l tg }) ]
      else [ jop (fun l -> B.On { entry = e; src = B.src_none; target = l tg }); op g (B.Off { mask = Random.State.int rng 16 }) ]
  | 12 -> let tg = target g i n in [ jop (fun l -> B.Jmp { target = l tg }) ]
  | _ -> (
      (* an early end *)
      match Random.State.int rng 6 with
      | 0 -> [ op g (B.Fail { e = Random.State.int rng 255 }) ]
      | 1 -> let opc = pick rng [ 31; 45; 47; 61; 62; 63; 0 ] in [ Raw ((opc lsl 26) lor (1 + Random.State.bits rng land 0x3FFFFFF)) ]
      | _ -> simple g ~loop:false)

let gen_thread rng t ~produce ~consume ~pre =
  let g = { rng; t; produce; consume; pre; noise = (if chance rng 0.5 then 0.3 else 0.0) } in
  let tx = tx_port t and rx = rx_port t in
  let prologue =
    List.init 8 (fun r -> op g (B.Ldi { rd = r; imm = imm g }))
    @ [ op g (B.Pcfg { p = tx; reg = 0; sub = 0; b = I (Random.State.int rng 8) });
        op g (B.Pcfg { p = tx; reg = 1; sub = 0; b = I (rint rng 1 8) });
        op g (B.Pcfg { p = tx; reg = 2; sub = 0; b = I (rint rng 1 8) });
        op g (B.Pcfg { p = rx; reg = 0; sub = 0; b = I (pick rng [ 0; 1; 4; 5 ]) });
        op g (B.Pcfg { p = rx; reg = 1; sub = 0; b = I (rint rng 1 8) });
        op g (B.Pcfg { p = rx; reg = 2; sub = 0; b = I (rint rng 1 8) });
        op g (B.Alu { f = CMP; rd = 0; ra = 0; b = R 0; aux = 0 }) ]
  in
  let n = rint rng 3 20 in
  let nsubs = Random.State.int rng 3 in
  let units = List.init n (fun i -> unit_ g i n nsubs) in
  let term =
    match Random.State.int rng 10 with
    | 0 -> [ op g (B.Fail { e = Random.State.int rng 255 }) ]
    | 1 -> [ op g (B.Wait { src0 = B.src_none; src1 = B.src_none; target = 0 }) ]
    | _ -> [ op g B.Done ]
  in
  let subs = List.init nsubs (fun _ -> List.concat (List.init (rint rng 1 4) (fun _ -> simple g ~loop:false)) @ [ op g B.Ret ]) in
  { tid = t; units = prologue :: units; term; subs }

let gen seed =
  let rng = Random.State.make [| seed; 0x15a |] in
  let nth = rint rng 1 8 in
  let tids = List.sort compare (List.filteri (fun i _ -> i < nth) (List.sort (fun _ _ -> if Random.State.bool rng then 1 else -1) (List.init 8 Fun.id))) in
  let tids = if tids = [] then [ 0 ] else tids in
  let arr = Array.of_list tids in
  let any () = arr.(Random.State.int rng (Array.length arr)) in
  let chans =
    (* rings of 2^k words (bchan.ml) on the package's channels *)
    Array.init 8 (fun c ->
        if c >= Js_asic.Bchan.channels then { kind = Off; size = 0 }
        else if c < 4 then
          if chance rng 0.7 then { kind = Pipe (any (), any ()); size = 1 lsl rint rng 0 (if chance rng 0.5 then 2 else 6) } else { kind = Off; size = 0 }
        else if chance rng 0.7 then
          let size = 1 lsl rint rng 0 6 in
          { kind = Pre (any (), List.init (Random.State.int rng (size + 1)) (fun _ -> Random.State.int rng 0x10000)); size }
        else { kind = Off; size = 0 })
  in
  let threads =
    List.map
      (fun t ->
        let produce = List.filter_map Fun.id (Array.to_list (Array.mapi (fun c ch -> match ch.kind with Pipe (p, _) when p = t -> Some c | _ -> None) chans)) in
        let pre = List.filter_map Fun.id (Array.to_list (Array.mapi (fun c ch -> match ch.kind with Pre (k, _) when k = t -> Some c | _ -> None) chans)) in
        let consume = List.filter_map Fun.id (Array.to_list (Array.mapi (fun c ch -> match ch.kind with Pipe (_, k) when k = t -> Some c | _ -> None) chans)) @ pre in
        gen_thread rng t ~produce ~consume ~pre)
      tids
  in
  (* slots: every thread at least one; the rest random (or empty) *)
  let slots = Array.make 8 (-1) in
  let free = ref (List.sort (fun _ _ -> if Random.State.bool rng then 1 else -1) (List.init 8 Fun.id)) in
  List.iter (fun t -> match !free with s :: r -> slots.(s) <- t; free := r | [] -> ()) tids;
  List.iter (fun s -> if chance rng 0.6 then slots.(s) <- any ()) !free;
  let bench = { ui = Random.State.int rng 32; uio = Random.State.int rng 256 land 0xE0 } in
  (* a few initialised words per region (each host write costs ~50 cycles a byte) *)
  let init_mem = List.concat_map (fun t -> let b, _ = region t in List.init 8 (fun k -> (b + (8 * k) + Random.State.int rng 8, Random.State.int rng 0x10000))) tids in
  { threads; slots; chans; bench; init_mem; seed }

(* ------------------------------------------------------------------ *)
(* Driver, shrinking *)

let verbose = ref false

let show_prog (p : prog) =
  let b = Buffer.create 1024 in
  let pr fmt = Printf.bprintf b fmt in
  pr "seed %d slots %s; bench ui=%02x uio=%02x\n" p.seed (String.concat " " (Array.to_list (Array.map string_of_int p.slots))) p.bench.ui p.bench.uio;
  Array.iteri
    (fun c ch ->
      match ch.kind with
      | Off -> ()
      | Pipe (a, k) -> pr "ch%d pipe t%d->t%d size %d\n" c a k ch.size
      | Pre (k, ws) -> pr "ch%d prefilled %d words -> t%d size %d\n" c (List.length ws) k ch.size)
    p.chans;
  List.iter
    (fun tp ->
      pr "thread %d (tx %d rx %d):\n" tp.tid (tx_port tp.tid) (rx_port tp.tid);
      List.iteri (fun i w -> pr "  %03x: %08x  %s\n" (prog_base tp.tid + i) w (match B.decode_a w with o -> B.show o | exception _ -> "(undefined)")) (assemble tp))
    p.threads;
  Buffer.contents b

let check p =
  (* assembled once: the reference and the RTL run the same words *)
  match List.map (fun tp -> (tp.tid, assemble tp)) p.threads with
  | exception Failure why -> `Skip why
  | words ->
  let assemble tp = List.assoc tp.tid words in
  match reference p assemble with
  | exception Unknown_behaviour why -> `Skip why
  | exception Failure why -> `Skip why
  | r ->
      let running = List.fold_left (fun a tp -> if r.status.(tp.tid) = Blocked then a lor (1 lsl tp.tid) else a) 0 p.threads in
      let w, x, cyc = rtl_run p assemble running in
      let errs = compare_results p r x in
      let errs = match w with `Timeout v -> Printf.sprintf "timeout: running %02x expected %02x" v running :: errs | `Ok -> errs in
      if errs = [] then `Pass cyc else `Fail errs

(* drop threads, then chunks of units (not the prologue; a dropped unit
   becomes [] so the labels stay), halving the chunk; keep while it fails *)
let shrink p =
  let fails p =
    match check p with
    | `Fail e ->
        let again = match check p with `Fail e' -> if e' = e then "same" else "DIFFERENT: " ^ List.hd e' | _ -> "NOW PASSES" in
        Printf.printf "  shrink step fails: %s (recheck %s)\n%!" (List.hd e) again;
        true
    | _ -> false
    | exception _ -> false
  in
  let best = ref p in
  List.iter
    (fun tp ->
      if List.length !best.threads > 1 then
        let q = { !best with threads = List.filter (fun x -> x.tid <> tp.tid) !best.threads } in
        if fails q then best := q)
    !best.threads;
  let cur tid = List.find (fun x -> x.tid = tid) !best.threads in
  let set tp = { !best with threads = List.map (fun x -> if x.tid = tp.tid then tp else x) !best.threads } in
  List.iter
    (fun tid ->
      let n = List.length (cur tid).units in
      let chunk = ref (max 1 (n / 2)) in
      while !chunk >= 1 do
        let i = ref 1 in
        while !i < n do
          let lo = !i and hi = !i + !chunk in
          let tp = cur tid in
          if List.exists (fun u -> u <> []) (List.filteri (fun j _ -> j >= lo && j < hi) tp.units) then (
            let q = set { tp with units = List.mapi (fun j u -> if j >= lo && j < hi then [] else u) tp.units } in
            if fails q then best := q);
          i := hi
        done;
        chunk := if !chunk = 1 then 0 else !chunk / 2
      done;
      (* subroutines and the terminator: try a bare RET / DONE *)
      let tp = cur tid in
      List.iteri
        (fun j _ ->
          let tp = cur tid in
          let q = set { tp with subs = List.mapi (fun k s -> if k = j then [ Op (fun _ -> B.Ret) ] else s) tp.subs } in
          if fails q then best := q)
        tp.subs)
    (List.map (fun x -> x.tid) !best.threads);
  !best

(* ------------------------------------------------------------------ *)
(* Directed cases: the shrunk repros of findings (docs/reviews/fuzz.md),
   each under a few slot tables. -cases runs them. *)

let o x = Op (fun _ -> x)
let j f = Op f
let one_thread ?(tid = 0) ?(chans = Array.make 8 { kind = Off; size = 0 }) ~slots name items =
  ( name,
    { threads = [ { tid; units = [ items ]; term = [ o B.Done ]; subs = [] } ]; slots; chans; bench = { ui = 0x15; uio = 0xA0 }; init_mem = []; seed = 0 } )

let tables = [ ("1 slot", [| 0; -1; -1; -1; -1; -1; -1; -1 |]); ("2 slots", [| 0; -1; -1; -1; 0; -1; -1; -1 |]); ("4 slots 1,3,6,7", [| -1; 0; -1; 0; -1; -1; 0; 0 |]); ("8 slots", Array.make 8 0) ]

let cases () =
  let l s = lbl 0 s in
  List.concat_map
    (fun (tn, slots) ->
      List.map
        (fun (n, p) -> (n ^ ", " ^ tn, p))
        [ one_thread ~slots "JMP over an ON (the ON must not arm)"
            [ o (B.Ldi { rd = 6; imm = 0 }); j (fun lk -> B.Jmp { target = lk (l "x") }); j (fun lk -> B.On { entry = 2; src = B.src_always; target = lk (l "y") }); Lbl (l "x");
              o (B.Ldi { rd = 6; imm = 1 }); o (B.Ldi { rd = 5; imm = 2 }); Lbl (l "y") ];
          one_thread ~slots "taken B over an ALU op"
            [ o (B.Ldi { rd = 6; imm = 0 }); j (fun lk -> B.B { cc = Always; target = lk (l "x") }); o (B.Ldi { rd = 6; imm = 9 }); Lbl (l "x"); o (B.Ldi { rd = 5; imm = 2 }) ];
          (let chans = Array.init 8 (fun c -> if c = 0 then { kind = Pipe (0, 0); size = 8 } else { kind = Off; size = 0 }) in
           let rx = rx_port 0 in
           let cfg = [ o (B.Pcfg { p = rx; reg = 0; sub = 0; b = I 0 }); o (B.Pcfg { p = rx; reg = 1; sub = 0; b = I 2 }); o (B.Pcfg { p = rx; reg = 2; sub = 0; b = I 2 }) ] in
           let inc n al = [ o (B.Out { p = rx; r = 0; n = N n; f = pf ~keep:true (); msb = false }); o (B.Inc { ch = 0; p = rx; n; al }) ] in
           one_thread ~chans ~slots "INC lsb/msb n=4,5,16 from a high pin" (cfg @ inc 4 Lsb @ inc 5 Lsb @ inc 16 Lsb @ inc 4 Msb @ inc 5 Msb));
          (let rx = rx_port 0 in
           let cfg = [ o (B.Pcfg { p = rx; reg = 0; sub = 0; b = I 0 }); o (B.Pcfg { p = rx; reg = 1; sub = 0; b = I 2 }); o (B.Pcfg { p = rx; reg = 2; sub = 0; b = I 2 }) ] in
           let in_ r n al = [ o (B.Out { p = rx; r = 0; n = N n; f = pf ~keep:true (); msb = false }); o (B.In { r; p = rx; n = N n; al }) ] in
           one_thread ~slots "IN lsb/msb n=4,5,16 from a high pin" (cfg @ in_ 1 4 Lsb @ in_ 2 5 Lsb @ in_ 3 16 Lsb @ in_ 4 4 Msb @ in_ 5 5 Msb));
          one_thread ~slots "ADDC / SUBC chain Z (Z stays 0 after a zero result)"
            [ o (B.Ldi { rd = 0; imm = 1 }); o (B.Ldi { rd = 1; imm = 0 }); o (B.Alu { f = CMP; rd = 0; ra = 0; b = R 1; aux = 0 }) (* Z 0 C 0 *);
              o (B.Alu { f = ADDC; rd = 2; ra = 1; b = R 1; aux = 0 }) (* 0: Z stays 0 *); o (B.Alu { f = SET; rd = 3; ra = 0; b = R 0; aux = 1 });
              o (B.Alu { f = CMP; rd = 0; ra = 0; b = R 1; aux = 0 }); o (B.Alu { f = SUBC; rd = 4; ra = 1; b = R 1; aux = 0 }); o (B.Alu { f = SET; rd = 5; ra = 0; b = R 0; aux = 1 }) ];
          (let rx = rx_port 0 in
           let chans = Array.init 8 (fun c -> if c = 0 then { kind = Pipe (0, 0); size = 8 } else { kind = Off; size = 0 }) in
           one_thread ~chans ~slots "INC with aux nr set (I2, fixed upstream)"
             [ o (B.Pcfg { p = rx; reg = 1; sub = 0; b = I 2 }); o (B.Pcfg { p = rx; reg = 2; sub = 0; b = I 2 }); o (B.Ldi { rd = 6; imm = 0xF });
               o (B.Out { p = rx; r = 0; n = N 5; f = pf ~keep:true (); msb = false });
               Noisy ((1 lsl B.F.a_nr) lor (6 lsl 4), B.Inc { ch = 0; p = rx; n = 5; al = Lsb }) ]);
          one_thread ~slots "blocked: WAIT never, never" [ o (B.Ldi { rd = 1; imm = 1 }); o (B.Wait { src0 = B.src_none; src1 = B.src_none; target = 0 }) ];
          (let chans = Array.init 8 (fun c -> if c = 1 then { kind = Pipe (0, 0); size = 4 } else { kind = Off; size = 0 }) in
           one_thread ~chans ~slots "blocked: POP of an empty channel" [ o (B.Ldi { rd = 1; imm = 1 }); o (B.Pop { rd = 2; ch = 1; pair = false; nowait = false }) ]);
          one_thread ~slots "blocked: IN with no word" [ o (B.Ldi { rd = 1; imm = 1 }); o (B.In { r = 2; p = rx_port 0; n = N 4; al = Lsb }) ];
          one_thread ~slots "JMP over a ST"
            [ o (B.Ldi { rd = 6; imm = 7 }); j (fun lk -> B.Jmp { target = lk (l "x") }); o (B.St { rd = 6; off = 3 }); Lbl (l "x"); o (B.Ldi { rd = 5; imm = 2 }) ];
        ])
    tables
  @ [ (let l s = lbl 5 s in
       let chans = Array.init 8 (fun c -> if c = 4 then { kind = Pre (5, [ 0xcb3a; 0x8937 ]); size = 32 } else { kind = Off; size = 0 }) in
       one_thread ~tid:5 ~chans ~slots:[| 7; 5; 4; 5; 7; 7; 5; 5 |] "seed 5 shrunk"
         [ o (B.Ldi { rd = 0; imm = 0 }); o (B.Ldi { rd = 5; imm = 7 }); o (B.Ldi { rd = 6; imm = 0 });
           o (B.Pcfg { p = 5; reg = 0; sub = 0; b = I 0 }); o (B.Pcfg { p = 5; reg = 1; sub = 0; b = I 4 }); o (B.Pcfg { p = 5; reg = 2; sub = 0; b = I 5 });
           o (B.Alu { f = AND; rd = 0; ra = 0; b = I 31; aux = 0 }); o (B.Alu { f = OR; rd = 0; ra = 0; b = I 320; aux = 0 }); o (B.Stx { rd = 5; ra = 0; off = 1 });
           j (fun lk -> B.Jmp { target = lk (l "x") }); j (fun lk -> B.On { entry = 2; src = B.src_always; target = lk (l "y") }); Lbl (l "x");
           o (B.Pop { rd = 6; ch = 4; pair = true; nowait = true }); o (B.Pcfg { p = 5; reg = 3; sub = 127; b = R 6 }); Lbl (l "y") ]) ]

let run_cases () =
  let bad = ref 0 in
  List.iter
    (fun (n, p) ->
      match check p with
      | `Pass _ -> Printf.printf "ok    %s\n%!" n
      | `Skip w -> Printf.printf "skip  %s: %s\n%!" n w
      | `Fail e -> incr bad; Printf.printf "FAIL  %s\n  %s\n%!" n (String.concat "\n  " e))
    (List.filter (fun (n, _) -> match Sys.getenv_opt "FUZZ_CASE" with Some k -> (try ignore (Str.search_forward (Str.regexp_string k) n 0); true with Not_found -> false) | None -> true) (cases ()));
  !bad

let do_cases = ref false
let load = ref ""
let again = ref 0

let () =
  let seed = ref 1 and n = ref 20 and repro = ref (-1) in
  Arg.parse
    [ ("-seed", Arg.Set_int seed, "first seed"); ("-n", Arg.Set_int n, "programs"); ("-v", Arg.Set verbose, "verbose"); ("-repro", Arg.Set_int repro, "one seed, shrunk, printed");
      ("-max-cycles", Arg.Set_int max_cycles, "RTL cycle cap"); ("-again", Arg.Set_int again, "check -seed's program this many times in one process (determinism)"); ("-load", Arg.Set_string load, "check a shrunk program (shrunk_<seed>.bin, the same binary)"); ("-cases", Arg.Set do_cases, "the directed cases (after the seeds, -n 0 for none)") ]
    (fun _ -> ()) "fuzz_isa.exe";
  if !again > 0 then (
    for k = 1 to !again do
      let p = gen !seed in
      Printf.printf "run %d: %s\n%!" k (match check p with `Fail e -> String.concat " / " e | `Pass c -> Printf.sprintf "pass %d" c | `Skip w -> w)
    done;
    exit 0);
  if !load <> "" then (
    let q : prog = In_channel.with_open_bin !load (fun ic -> Marshal.from_channel ic) in
    print_string (show_prog q);
    if Sys.getenv_opt "FUZZ_BISECT" <> None then (
      let g = gen q.seed in
      let raw = { q with threads = List.map (fun tp -> { tid = tp.tid; units = [ List.map (fun w -> Raw w) (assemble tp) ]; term = []; subs = [] }) q.threads } in
      let r name x = Printf.printf "%s: %s\n%!" name (match check x with `Fail e -> "FAIL " ^ List.hd e | `Pass _ -> "pass" | `Skip w -> "skip " ^ w) in
      Printf.printf "init_mem same as gen: %b; chans same: %b; slots same: %b\n" (q.init_mem = g.init_mem) (q.chans = g.chans) (q.slots = g.slots);
      List.iter (fun tp -> Printf.printf "t%d units %d term %d subs %d\n" tp.tid (List.length tp.units) (List.length tp.term) (List.length tp.subs)) q.threads;
      r "raw" raw);
    (match check q with `Fail e -> Printf.printf "FAIL\n  %s\n" (String.concat "\n  " e) | `Pass _ -> print_endline "pass" | `Skip w -> print_endline ("skip " ^ w));
    exit 0);
  let seeds = if !repro >= 0 then [ !repro ] else List.init !n (fun k -> !seed + k) in
  let pass = ref 0 and fail = ref 0 and skip = ref 0 in
  List.iter
    (fun s ->
      let p = gen s in
      match check p with
      | `Pass cyc -> incr pass; if !verbose then Printf.printf "seed %d pass (%d cycles)\n%!" s cyc
      | `Skip why -> incr skip; Printf.printf "seed %d skip: %s\n%!" s why
      | `Fail errs ->
          incr fail;
          Printf.printf "seed %d FAIL\n  %s\n%!" s (String.concat "\n  " (List.filteri (fun i _ -> i < 12) errs));
          if !repro >= 0 then (
            let q = shrink p in
            let raw = { q with threads = List.map (fun tp -> { tid = tp.tid; units = [ List.map (fun w -> Raw w) (assemble tp) ]; term = []; subs = [] }) q.threads } in
            Out_channel.with_open_bin (Printf.sprintf "shrunk_%d.bin" s) (fun oc -> Marshal.to_channel oc raw []);
            Printf.printf "shrunk (shrunk_%d.bin):\n%s" s (show_prog q);
            match check q with `Fail e -> Printf.printf "  %s\n" (String.concat "\n  " e) | _ -> ()))
    seeds;
  Printf.printf "pass %d fail %d skip %d\n" !pass !fail !skip;
  if !do_cases then fail := !fail + run_cases ();
  if !fail > 0 then exit 1
