(* The RTL side of the co-simulation: a program's chip (hw/src/chip_top.ml)
   built from the compiler's output (compile/: per instance its engine
   class, channels, pins and host image), simulated with Hardcaml's
   Cyclesim, and driven through its register bus by host operations that
   take no time.

   Host operations, zero time: the interpreter's host calls act between two
   cycles; the chip's bus moves a byte a cycle. An operation runs its bus
   cycles from the simulation's state S0 (the pins held), giving S1; then
   again from S0 with the bus idle, giving S2; the state kept is S1 where
   S1 and S2 differ (what the bus did), else S0 (the engines, frozen). The
   state is Cyclesim's whole runtime buffer, merged per 64-bit word (every
   register of <= 64 bits is one word). An operation's effects must not
   reach the engine before its last bus cycle (true of every one here: a
   word enters a FIFO at its last byte, a start acts after its strobe).
   A host stop is the exception: written in cycle t it is pending from t,
   so it is written in the next real cycle instead. *)
open Protodsl
module I = Js_asic.Isa
module Sim = Hardcaml.Cyclesim
module Bits = Hardcaml.Bits

exception Not_compiled of string

type inst = {
  name : string;
  engine : int;
  base : int;
  c : Jscompile.Compile.compiled;
  p : I.params;
  slots : Js_asic.Chan_port.slot list;
  chan_at : int list; (* per channel: its FIFO / FB region, from the engine's base *)
}

type t = {
  prog : Ir.program;
  insts : inst list;
  sim : Sim.t_port_list;
  rt : Bytes.t; (* Cyclesim's runtime buffer *)
  lay : Js_asic.Chip_top.layout;
  mutable now : int; (* the next real cycle *)
  mutable wire : bool array; (* the pins as last stepped *)
  mutable pending : (int * int) list; (* bus writes for the next real cycle *)
  i_bus_addr : Bits.t ref;
  i_bus_wdata : Bits.t ref;
  i_bus_write : Bits.t ref;
  i_bus_read : Bits.t ref;
  i_ui : Bits.t ref;
  i_uio : Bits.t ref;
  i_clear : Bits.t ref;
  o_rdata : Bits.t ref;
  o_uo : Bits.t ref;
  o_uio : Bits.t ref;
  o_oe : Bits.t ref;
  mutable frozen_cycles : int;
  mutable preset : bool; (* the pins' history set from the first cycle's *)
}

(* ---------------- The chip, from the compiler ---------------- *)

let pow2_at_least n =
  let rec go k = if k >= n then k else go (2 * k) in
  go 1

let slot_of (ch : Ir.channel) : Js_asic.Chan_port.slot =
  let dir = if ch.to_host then Js_asic.Channel.To_host else From_host in
  let k = Jscompile.Target.chunks ch.chan_width in
  let kind =
    if Jscompile.Tables.frame_buffer ch then
      let rows = if ch.chan_width <= 8 then (ch.chan_depth + 1) / 2 else ch.chan_depth * k in
      Js_asic.Chan_port.Frame { entries = max 4 (pow2_at_least rows) }
    else Flop
  in
  { dir; kind; width = ch.chan_width; depth = ch.chan_depth }

let phys_of : Ir.phys -> Js_asic.Pin_share.Phys.t = function Ui i -> Ui i | Uo i -> Uo i | Uio i -> Uio i
let phys_number x = Js_asic.Pin_share.Phys.number (phys_of x)

let compile (prog : Ir.program) =
  List.map
    (fun (r : Jscompile.Compile.result) ->
      match r.out with Ok c -> (r.inst, c) | Error m -> raise (Not_compiled (Printf.sprintf "%s (%s): %s" r.inst.i_name r.cls m)))
    (Jscompile.Compile.program prog)

(* pin_share's configuration: bindings, kinds, copies. *)
let pin_share_writes (prog : Ir.program) lay (insts : inst list) =
  let n = lay.Js_asic.Chip_top.engine_pins and base = lay.pin_share_base in
  let bind =
    List.concat_map
      (fun (it : inst) ->
        List.map (fun (j, ph) -> (base + (it.engine * n) + j, 0x80 lor phys_number ph)) it.c.env.phys)
      insts
  in
  let od = ref 0 and drivable = Hashtbl.create 8 in
  List.iter
    (fun (it : inst) ->
      List.iter
        (fun (j, (ph : Ir.phys)) ->
          let q = it.c.env.pins.(j) in
          (match ph with
          | Ui _ -> ()
          | Uo _ | Uio _ ->
              let d = Js_asic.Pin_share.Phys.drivable (phys_of ph) in
              if q.kind = Open_drain then od := !od lor (1 lsl d);
              if q.kind <> Input then Hashtbl.replace drivable d ()))
        it.c.env.phys)
    insts;
  let kinds = [ (base + Js_asic.Pin_share.kinds_offset, !od land 0xff); (base + Js_asic.Pin_share.kinds_offset + 1, !od lsr 8) ] in
  let copies =
    List.map
      (fun (c : Ir.copy) ->
        let follow = match c.from with Ui _ -> false | _ -> Hashtbl.mem drivable (Js_asic.Pin_share.Phys.drivable (phys_of c.from)) in
        let byte = 0x80 lor (if c.inverted then 0x40 else 0) lor (if follow then 0x20 else 0) lor phys_number c.from in
        (base + Js_asic.Pin_share.copy_offset + Js_asic.Pin_share.Phys.drivable (phys_of c.pin), byte))
      prog.copies
  in
  bind @ kinds @ copies

(* ---------------- Simulation ---------------- *)

(* An input the circuit may have dropped (unused): a dummy then. *)
let in_port sim name = try Sim.in_port sim name with _ -> ref (Bits.zero 1)

let b1 x = Bits.of_int ~width:1 (if x then 1 else 0)
let set r w v = r := Bits.of_int ~width:w v

let runtime sim =
  let tr = Sim.traced sim in
  let rec find = function
    | [] -> failwith "cosim: no traced register to reach the runtime buffer"
    | (s : Sim.Traced.internal_signal) :: rest -> (
        match Sim.lookup_reg sim s with Some r -> Sim.Reg.data r | None -> find rest)
  in
  find tr.internal_signals

let pins_in t =
  let byte off = List.fold_left (fun acc i -> if t.wire.(off + i) then acc lor (1 lsl i) else acc) 0 (List.init 8 Fun.id) in
  set t.i_ui 8 (byte 0);
  set t.i_uio 8 (byte 16)

(* Address and data too: an idle core's next PC is ENTRY[wdata] whether or
   not the bus writes (core.ml), so a start's replay with its wdata kept
   would equal its run and the merge would drop the start's PC. *)
let idle_bus t =
  set t.i_bus_write 1 0;
  set t.i_bus_read 1 0;
  set t.i_bus_addr 16 0;
  set t.i_bus_wdata 8 0

(* One cycle, split so that a caller may look between its halves. *)
let before t =
  pins_in t;
  Sim.cycle_check t.sim;
  Sim.cycle_before_clock_edge t.sim

let after t =
  Sim.cycle_at_clock_edge t.sim;
  Sim.cycle_after_clock_edge t.sim

let cycle t =
  before t;
  after t

type bus_op = Write of int * int | Read of int | Pop of int (* a read with the strobe: a FIFO's last byte *) | Gap of int

(* Run bus operations, frozen (see the top); the bytes read, in order. *)
let frozen t ops =
  let s0 = Bytes.copy t.rt in
  let reads = ref [] in
  let ncyc = ref 0 in
  let one ~addr ~wdata ~write ~read =
    set t.i_bus_addr 16 addr;
    set t.i_bus_wdata 8 wdata;
    set t.i_bus_write 1 write;
    set t.i_bus_read 1 read;
    cycle t;
    incr ncyc
  in
  List.iter
    (function
      | Write (a, b) -> one ~addr:a ~wdata:b ~write:1 ~read:0
      | Read a ->
          one ~addr:a ~wdata:0 ~write:0 ~read:0;
          reads := Bits.to_int !(t.o_rdata) :: !reads
      | Pop a ->
          one ~addr:a ~wdata:0 ~write:0 ~read:1;
          reads := Bits.to_int !(t.o_rdata) :: !reads
      | Gap n ->
          for _ = 1 to n do
            one ~addr:0 ~wdata:0 ~write:0 ~read:0
          done)
    ops;
  idle_bus t;
  if List.for_all (function Read _ -> true | _ -> false) ops then (
    (* reads without the strobe change nothing: S1 = S2, the state is S0 *)
    Bytes.blit s0 0 t.rt 0 (Bytes.length s0);
    t.frozen_cycles <- t.frozen_cycles + !ncyc;
    List.rev !reads)
  else
  let s1 = Bytes.copy t.rt in
  Bytes.blit s0 0 t.rt 0 (Bytes.length s0);
  for _ = 1 to !ncyc do
    cycle t
  done;
  let n = Bytes.length t.rt / 8 in
  for i = 0 to n - 1 do
    let a = Bytes.get_int64_le s1 (8 * i) and b = Bytes.get_int64_le t.rt (8 * i) in
    Bytes.set_int64_le t.rt (8 * i) (if Int64.equal a b then Bytes.get_int64_le s0 (8 * i) else a)
  done;
  t.frozen_cycles <- t.frozen_cycles + (2 * !ncyc);
  List.rev !reads

let create (prog : Ir.program) =
  let compiled = compile prog in
  let engines =
    List.map
      (fun ((_ : Ir.instance), (c : Jscompile.Compile.compiled)) ->
        (* one slot per channel of the class: the unused ones the smallest *)
        let unused : Js_asic.Chan_port.slot = { dir = From_host; kind = Flop; width = 1; depth = 2 } in
        let used = List.map slot_of c.env.chans in
        { Js_asic.Chip_top.p = c.env.p; slots = used @ List.init (c.env.p.channels - List.length used) (fun _ -> unused) })
      compiled
  in
  let circuit, lay = Js_asic.Chip_top.create engines in
  let insts =
    List.mapi
      (fun k ((inst : Ir.instance), (c : Jscompile.Compile.compiled)) ->
        let e = List.nth engines k in
        {
          name = inst.i_name;
          engine = k;
          base = List.nth lay.bases k;
          c;
          p = c.env.p;
          slots = e.slots;
          chan_at = Js_asic.Chan_port.regions e.p e.slots;
        })
      compiled
  in
  let sim = Sim.create ~config:(Sim.Config.trace `All_named) circuit in
  let t =
    {
      prog;
      insts;
      sim;
      rt = runtime sim;
      lay;
      now = 0;
      wire = Array.make 24 false;
      pending = [];
      i_bus_addr = in_port sim "bus_addr";
      i_bus_wdata = in_port sim "bus_wdata";
      i_bus_write = in_port sim "bus_write";
      i_bus_read = in_port sim "bus_read";
      i_ui = in_port sim "ui_in";
      i_uio = in_port sim "uio_in";
      i_clear = in_port sim "clear";
      o_rdata = Sim.out_port sim "bus_rdata";
      o_uo = Sim.out_port ~clock_edge:Before sim "uo_out";
      o_uio = Sim.out_port ~clock_edge:Before sim "uio_out";
      o_oe = Sim.out_port ~clock_edge:Before sim "uio_oe";
      frozen_cycles = 0;
      preset = false;
    }
  in
  (* reset, then load every engine's image and pin_share's configuration *)
  t.i_clear := b1 true;
  cycle t;
  t.i_clear := b1 false;
  (* in real cycles (before cycle 0 nothing is compared), and a few more:
     an idle engine's held drives take its pin table's REST a cycle later,
     as a chip loaded long before its first start has them *)
  let image = List.concat_map (fun it -> List.map (fun (a, b) -> (it.base + a, b)) it.c.image.writes) insts in
  List.iter
    (fun (a, b) ->
      set t.i_bus_addr 16 a;
      set t.i_bus_wdata 8 b;
      set t.i_bus_write 1 1;
      set t.i_bus_read 1 0;
      cycle t)
    (image @ pin_share_writes prog lay insts);
  idle_bus t;
  for _ = 1 to 4 do
    cycle t
  done;
  t

(* ---------------- Cycles and pins ---------------- *)

(* The chip's pins in the cycle being evaluated (its registered outputs):
   Interp's numbering, (value, enable). *)
let pins_out t =
  let uo = Bits.to_int !(t.o_uo) and uio = Bits.to_int !(t.o_uio) and oe = Bits.to_int !(t.o_oe) in
  Array.init 24 (fun i ->
      if i < 8 then (false, false)
      else if i < 16 then ((uo lsr (i - 8)) land 1 = 1, true)
      else ((uio lsr (i - 16)) land 1 = 1, (oe lsr (i - 16)) land 1 = 1))

(* A debug port of engine [k] in the cycle being evaluated (valid inside
   [step]'s [look]). *)
let debug_bits t k name = !(Sim.out_port ~clock_edge:Before t.sim (Printf.sprintf "e%d_%s" k name))
let debug t k name = Bits.to_int (debug_bits t k name)

(* One real cycle with these pin levels (and a pending host write); [look]
   sees the pins (and may read [debug]) before the clock edge. *)
let step t (levels : bool array) ~look =
  t.wire <- Array.copy levels;
  (* the interpreter sees, before cycle 0, the pins as in cycle 0: so do
     pin_share's synchronizers *)
  if not t.preset then (
    t.preset <- true;
    pins_in t;
    List.iter
      (fun (name, v) ->
        match Sim.lookup_reg_by_name t.sim name with Some r -> Sim.Reg.of_bits r !v | None -> failwith ("cosim: no register " ^ name))
      [ ("ps_ui_sync1", t.i_ui); ("ps_ui_sync2", t.i_ui); ("ps_uio_sync1", t.i_uio); ("ps_uio_sync2", t.i_uio) ];
    (* stables count from cycle 0 (the interpreter's reset), not from the
       image load before it *)
    let is_cnt n = String.length n >= 10 && String.sub n 0 10 = "stable_cnt" in
    List.iter
      (fun (s : Sim.Traced.internal_signal) ->
        if List.exists is_cnt s.mangled_names then
          match Sim.lookup_reg t.sim s with
          | Some r -> Sim.Reg.of_bits r (Bits.zero (Hardcaml.Signal.width s.signal))
          | None -> ())
      (Sim.traced t.sim).internal_signals);
  (match t.pending with
  | [] -> idle_bus t
  | (a, b) :: rest ->
      set t.i_bus_addr 16 a;
      set t.i_bus_wdata 8 b;
      set t.i_bus_write 1 1;
      set t.i_bus_read 1 0;
      t.pending <- rest);
  before t;
  look (pins_out t);
  after t;
  idle_bus t;
  t.now <- t.now + 1

(* ---------------- Host ---------------- *)

let inst t name =
  match List.find_opt (fun it -> it.name = name) t.insts with Some i -> i | None -> invalid_arg ("cosim: no instance " ^ name)

let region (it : inst) name = (Js_asic.Core.Map.find it.p name).at
let addr it name off = it.base + region it name + off

let reg_info (it : inst) name =
  match List.find_opt (fun (r : Jscompile.Target.reg_info) -> r.name = name) it.c.env.reg_list with
  | Some r -> r
  | None -> invalid_arg ("cosim: no register " ^ name)

let chan (it : inst) name =
  let rec go i = function
    | [] -> invalid_arg ("cosim: no FIFO " ^ name)
    | (c : Ir.channel) :: rest -> if c.chan_name = name then (i, c) else go (i + 1) rest
  in
  go 0 it.c.env.chans

let bytes_of_bits v n = List.init n (fun b -> Bits.to_int (Bits.select (Bits.uresize v ((8 * n) + 8)) ((8 * b) + 7) (8 * b)))

let of_bytes width l =
  let v = List.fold_left (fun (acc, i) b -> (Bits.( |: ) acc (Bits.sll (Bits.of_int ~width:(width + 16) b) (8 * i)), i + 1)) (Bits.zero (width + 16), 0) l |> fst in
  Bits.select v (width - 1) 0

let write t iname name (v : Bits.t) =
  let it = inst t iname in
  let r = reg_info it name in
  match r.place with
  | Rf w ->
      let n = 2 * Jscompile.Target.chunks r.rwidth in
      ignore (frozen t (List.mapi (fun b x -> Write (addr it "rf" ((2 * w) + b), x)) (bytes_of_bits v n)))
  | Fl f ->
      let a = addr it "fl" (f / 8) in
      let cur = List.hd (frozen t [ Read a ]) in
      let bit = 1 lsl (f mod 8) in
      let nb = if Bits.to_int v land 1 = 1 then cur lor bit else cur land lnot bit in
      ignore (frozen t [ Write (a, nb) ])

let read t iname name =
  let it = inst t iname in
  let r = reg_info it name in
  match r.place with
  | Rf w ->
      let n = 2 * Jscompile.Target.chunks r.rwidth in
      of_bytes r.rwidth (frozen t (List.init n (fun b -> Read (addr it "rf" ((2 * w) + b)))))
  | Fl f ->
      let b = List.hd (frozen t [ Read (addr it "fl" (f / 8)) ]) in
      Bits.of_int ~width:1 ((b lsr (f mod 8)) land 1)

let entry_index (it : inst) tname =
  let rec go i = function
    | [] -> invalid_arg ("cosim: no transaction " ^ tname)
    | (tr : Ir.transaction) :: rest -> if tr.t_name = tname then i else go (i + 1) rest
  in
  go 0 it.c.env.inst.process.transactions

let start t iname tname =
  let it = inst t iname in
  ignore (frozen t [ Write (addr it "ctrl" 0, 0x80 lor entry_index it tname) ])

let stop t iname =
  let it = inst t iname in
  t.pending <- t.pending @ [ (addr it "ctrl" 0, 0x40) ]

type status = { busy : bool; done_ : bool; failed : bool; stopped : bool; err : int }

let status t iname =
  let it = inst t iname in
  match frozen t [ Read (addr it "status" 0); Read (addr it "status" 1) ] with
  | [ s; e ] -> { busy = s land 1 = 1; done_ = s land 2 = 2; failed = s land 4 = 4; stopped = s land 8 = 8; err = e }
  | _ -> assert false

let is_frame (s : Js_asic.Chan_port.slot) = match s.kind with Frame _ -> true | Flop -> false

let level t iname name =
  let it = inst t iname in
  let i, _ = chan it name in
  let s = List.nth it.slots i and at = it.base + List.nth it.chan_at i in
  if is_frame s then match frozen t [ Read (at + 1); Read (at + 2) ] with [ lo; hi ] -> lo lor (hi lsl 8) | _ -> assert false
  else List.hd (frozen t [ Read (at + Js_asic.Chan_port.data_bytes s) ])

let fb_gap = 40 (* channel.ml: host DATA strobes >= 32 cycles apart *)

(* Push a word (the caller checked the interpreter took it). *)
let push t iname name (v : Bits.t) =
  let it = inst t iname in
  let i, _ = chan it name in
  let s = List.nth it.slots i and at = it.base + List.nth it.chan_at i in
  let bytes = bytes_of_bits v (Js_asic.Chan_port.data_bytes s) in
  let gap = if is_frame s then [ Gap fb_gap ] else [] in
  ignore (frozen t (List.concat_map (fun b -> Write (at, b) :: gap) bytes))

let pop t iname name width =
  let it = inst t iname in
  let i, _ = chan it name in
  let s = List.nth it.slots i and at = it.base + List.nth it.chan_at i in
  let n = Js_asic.Chan_port.data_bytes s in
  let gap = if is_frame s then [ Gap fb_gap ] else [] in
  (* every byte is a DATA strobe (the FIFO's byte index moves on each; the
     last pops) *)
  let ops = List.concat (List.init n (fun _ -> Pop at :: gap)) in
  of_bytes width (frozen t ops)

let fifo_flags t iname name =
  let it = inst t iname in
  let i, _ = chan it name in
  let b = List.hd (frozen t [ Read (addr it "chan" i) ]) in
  (b land 1 = 1, b land 2 = 2)

let clear_fifo_flags t iname name =
  let it = inst t iname in
  let i, _ = chan it name in
  ignore (frozen t [ Write (addr it "chan" i, 3) ])

let conflict t (x : Ir.phys) =
  match x with
  | Ui _ -> false
  | _ ->
      let d = Js_asic.Pin_share.Phys.drivable (phys_of x) in
      let b = List.hd (frozen t [ Read (t.lay.pin_share_base + Js_asic.Pin_share.conflicts_offset + (d / 8)) ]) in
      (b lsr (d mod 8)) land 1 = 1

let clear_conflict t (x : Ir.phys) =
  match x with
  | Ui _ -> ()
  | _ ->
      let d = Js_asic.Pin_share.Phys.drivable (phys_of x) in
      ignore (frozen t [ Write (t.lay.pin_share_base + Js_asic.Pin_share.conflicts_offset + (d / 8), 1 lsl (d mod 8)) ])
