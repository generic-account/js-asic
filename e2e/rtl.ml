(* The barrel chip (hw/src/bchip.ml, the TT top) in Cyclesim, driven the
   way a board drives it: its 20 port pins from the bench, and a host on
   the SPI pins (ui5-7, uo7) speaking hw/src/bhost.ml's protocol.

   The host runs its frames in real time (4 cycles an SPI clock, 15 MHz):
   one job at a time, each a list of frames and what to do with the bytes
   read. Before the bench's first cycle the chip is loaded (Bhost.load_ops),
   the boot runs, the host calls made before it run (params, pushes,
   starts), each started thread's first start (pre-run, ready PC: Bhost
   section 2), and the slot table goes in last, so every started thread
   begins in the same cycle, go's: the cycle the table applies (seen at
   the edge the active table changes). The RTL's cycle 0 is the board's
   ready cycle after it; until then the bench's cycle-0 levels hold and
   pins are stamped negative. Host calls made later run when the host
   gets to them; their trace events are stamped with the cycle their last
   frame ended.

   The trace (dsl/trace/trace.ml): every protocol pin each cycle (uo[0..6],
   uio[0..7]; ui are inputs), host results, and a Fault when a port's
   underrun, overrun or late flag (tport.ml flags 0, 1, 4: late is the
   barrel's @T guard) rises. The ready
   measure: per started thread the cycle after go its first item (a port
   item, WAIT or timer op: Barrel_image.first_item) was in X (sched_vx, sched_tidx, pcx). *)
module Trace = Jstrace.Trace
module H = Js_asic.Bhost
module Bc = Js_asic.Bchip
module Sim = Hardcaml.Cyclesim.With_interface (Bc.I) (Bc.O)
module Bits = Hardcaml.Bits
module Cs = Hardcaml.Cyclesim

type job = { frames : H.op list; k : int list list -> unit (* bytes read per Read frame *) }

type t = {
  sim : Sim.t;
  i : Bits.t ref Bc.I.t;
  o : Bits.t ref Bc.O.t;
  o_after : Bits.t ref Bc.O.t; (* the outputs after the edge: the next cycle's drive (the pads are registered) *)
  img : H.image;
  trace : Trace.t;
  rec_ : Trace.pins;
  mutable cycle : int; (* simulated cycles since reset *)
  mutable zero : int option; (* the sim cycle that is the RTL's cycle 0 *)
  jobs : job Queue.t;
  mutable spi : (bool * bool * bool * bool) array; (* cs, sclk, mosi, sample miso; one per cycle *)
  mutable spi_at : int;
  mutable rx : bool list; (* miso bits sampled, reversed *)
  mutable cur : (H.op * job * H.op list * int list list) option; (* frame running, its job, frames left, results *)
  mutable levels : bool array; (* the bench's wire levels, as last given *)
  flags : Cs.Node.t option;
  slot : Cs.Reg.t option;
  mutable last_flags : Bits.t option;
  mutable faults : int;
  mutable pre_started : (int * string) list; (* threads started before go: (tid, transaction) *)
  mutable go_at : int; (* the sim cycle of go's slot-0 cycle *)
  mutable ready : int; (* the board's ready cycle (Bhost "ready"): the hold *)
  x_v : Cs.Reg.t option; (* X stage: valid, thread, PC (the ready measure) *)
  x_t : Cs.Reg.t option;
  x_pc : Cs.Reg.t option;
  mutable seen : (int * int) list; (* thread -> the cycle after go its first item was in X *)
  table : Cs.Reg.t option; (* the active slot table *)
  p_wr : Cs.Node.t option; (* the port bus in W: a write, its op (the cycle-0 rule) *)
  p_op : Cs.Node.t option;
  mutable first_wr : int option; (* the sim cycle of the first item written after go *)
  mutable first_item_zero : bool; (* the cycle-0 rule (go): set where the reference is the core's *)
  mutable arm : int option; (* go is on its way: the hold, set at the cycle its table applies *)
  (* r4-e2e-start: the closed-loop reference's hooks (e2e/interp.ml):
     each cycle from cycle 0, before it runs, with the bench's levels; and
     each host call as the chip takes it (the cycle its last frame ended,
     [now]): op, instance, name, the value (None: a pop given up) *)
  mutable on_cycle : int -> bool array -> unit;
  mutable on_host : string -> string -> string -> string option -> unit;
  (* r5-w8b: the closed-loop peers (e2e/interp.ml, worlds): from go on,
     each cycle's levels in from the bench's and the chip's drive in this
     cycle ([drive]) *)
  mutable inputs : bool array -> bool array;
  uid : int; (* r4-oracles / r4-fuzz3: the chip's number, in creation order (the host's half words, [key_of]) *)
}

let names = [ "port_flags"; "slot_ctr"; "slot_table"; "sched_vx"; "sched_tidx"; "pcx"; "port_wr"; "port_op" ]

let config = { Cs.Config.default with is_internal_port = Some (fun s -> List.exists (fun n -> List.mem n names) (Hardcaml.Signal.names s)) }

(* verif/e2e_hw (the chip-level formal): when set, each simulated cycle's
   inputs (rst_n, ui_in, uio_in) are prepended to the list, so a run's
   setup (load, boot, starts, go) can be replayed into the formal model *)
let record : (int * int * int) list ref option ref = ref None

let sim_cycle sim (i : Bits.t ref Bc.I.t) =
  (match !record with Some r -> r := (Bits.to_int !(i.rst_n), Bits.to_int !(i.ui_in), Bits.to_int !(i.uio_in)) :: !r | None -> ());
  Cs.cycle sim

let wave = Js_asic.Host_spi_model.wave

let value x = Bits.to_int !x
let now t = match t.zero with Some z -> t.cycle - z | None -> -1
let started t = t.zero <> None

let fault t what =
  t.faults <- t.faults + 1;
  Trace.add t.trace (Fault { t = now t; what })

(* E2E_VCD=dir: each RTL chip's whole design (internals too) to
   dir/<n>.vcd, numbered in creation order (the ISA probes, created at exit,
   come last; slow: for tracing one test) *)
let vcd_n = ref 0

(* r4-fuzz3: chips created so far (each chip's uid). It was a list of
   (chip, number) kept for the process's life, which held every chip's
   simulator: the DSL fuzzer's shrink (hundreds of chips) grew by about
   19 MB a run, to 31 GB at seed 12 *)
let chip_n = ref 0

let make_sim () =
  match Sys.getenv_opt "E2E_VCD" with
  | None -> Sim.create ~config Bc.create
  | Some dir ->
      incr vcd_n;
      (try Sys.mkdir dir 0o755 with Sys_error _ -> ());
      let oc = open_out (Filename.concat dir (Printf.sprintf "%d.vcd" !vcd_n)) in
      (* not closed: the chip runs on in the harness's at_exit; the
         runtime flushes open channels last *)
      let sim = Sim.create ~config:Cs.Config.trace_all Bc.create in
      Hardcaml.Vcd.wrap oc sim

let create img =
  let sim = make_sim () in
  let t =
    {
      sim;
      i = Cs.inputs sim;
      o = Cs.outputs ~clock_edge:Before sim;
      o_after = Cs.outputs ~clock_edge:After sim;
      img;
      trace = Trace.create ();
      rec_ = Trace.pins (Trace.create ());
      cycle = 0;
      zero = None;
      jobs = Queue.create ();
      spi = [||];
      spi_at = 0;
      rx = [];
      cur = None;
      levels = Array.make 24 true;
      flags = Cs.lookup_node_by_name sim "port_flags";
      slot = Cs.lookup_reg_by_name sim "slot_ctr";
      last_flags = None;
      faults = 0;
      pre_started = [];
      go_at = 0;
      ready = 0;
      x_v = Cs.lookup_reg_by_name sim "sched_vx";
      x_t = Cs.lookup_reg_by_name sim "sched_tidx";
      x_pc = Cs.lookup_reg_by_name sim "pcx";
      seen = [];
      table = Cs.lookup_reg_by_name sim "slot_table";
      p_wr = Cs.lookup_node_by_name sim "port_wr";
      p_op = Cs.lookup_node_by_name sim "port_op";
      first_wr = None;
      first_item_zero = false;
      arm = None;
      on_cycle = (fun _ _ -> ());
      on_host = (fun _ _ _ _ -> ());
      inputs = Fun.id;
      uid = (incr chip_n; !chip_n);
    }
  in
  let t = { t with rec_ = Trace.pins t.trace } in
  t.i.ui_in := Bits.of_int ~width:8 0x80;
  t.i.ena := Bits.vdd;
  (* a real reset (Cyclesim does not simulate bchip's asynchronous reset:
     hw/src/reset_model.ml); in reset the pads are safe: every uio
     released, uo low (MISO 0, cs_n high) *)
  Js_asic.Reset_model.pulse (Js_asic.Reset_model.create ()) sim t.i.rst_n ~during:(fun () ->
      if value t.o.uio_oe <> 0 || value t.o.uo_out <> 0 then
        failwith (Printf.sprintf "e2e: in reset uio_oe %02x uo %02x (want 0 0)" (value t.o.uio_oe) (value t.o.uo_out)))
    ~after:0;
  (* the free cycles after it through [sim_cycle]: [record] (verif/e2e_hw)
     starts here, where every register is at its reset value, Cyclesim's
     initial state, which the formal fold starts from *)
  for _ = 1 to Js_asic.Reset_model.free_after do
    sim_cycle sim t.i
  done;
  t

let submit t frames k = Queue.add { frames; k } t.jobs
let submit_front t frames k =
  let rest = Queue.fold (fun acc j -> j :: acc) [] t.jobs |> List.rev in
  Queue.clear t.jobs;
  Queue.add { frames; k } t.jobs;
  List.iter (fun j -> Queue.add j t.jobs) rest

let idle t = t.cur = None && Queue.is_empty t.jobs

(* the next frame, if the host is free *)
let rec next_frame t =
  match t.cur with
  | Some _ -> ()
  | None -> (
      match Queue.take_opt t.jobs with
      | None -> ()
      | Some j -> (
          match j.frames with
          | [] ->
              j.k [];
              next_frame t
          | f :: rest -> begin_frame t f j rest []))

and begin_frame t f j rest res =
  t.cur <- Some (f, j, rest, res);
  t.spi <- wave (H.bits f);
  t.spi_at <- 0;
  t.rx <- []

let end_frame t =
  match t.cur with
  | None -> ()
  | Some (f, j, rest, res) -> (
      let res =
        match f with
        | H.Read (_, n) ->
            let bits = List.rev t.rx in
            (* the payload: bytes from bit 32 *)
            let bytes = List.init n (fun b -> List.fold_left (fun acc k -> (acc lsl 1) lor if List.nth bits (32 + (8 * b) + k) then 1 else 0) 0 (List.init 8 Fun.id)) in
            res @ [ bytes ]
        | Write _ -> res
      in
      t.cur <- None;
      match rest with
      | f' :: rest' -> begin_frame t f' j rest' res
      | [] -> j.k res)

(* one cycle: the bench's levels in, the chip's pins out (what it does to
   them in this cycle) *)
(* the protocol pins (the IR's indexes) as (value, enable): uo 0..6,
   uio 0..7; the host's (uo 7) and the inputs not *)
let pins_of (o : Bits.t ref Bc.O.t) =
  let uo = value o.uo_out and uo_ = value o.uio_out and oe = value o.uio_oe in
  Array.init 24 (fun p ->
      if p < 8 then (false, false)
      else if p < 15 then ((uo lsr (p - 8)) land 1 = 1, true)
      else if p = 15 then (false, false) (* uo7: the host's miso *)
      else ((uo_ lsr (p - 16)) land 1 = 1, (oe lsr (p - 16)) land 1 = 1))

(* what the chip drives in the cycle about to run (the pads' registers) *)
let drive t = pins_of t.o_after

let cycle t =
  next_frame t;
  let cs, sclk, mosi, sample = if t.cur <> None && t.spi_at < Array.length t.spi then t.spi.(t.spi_at) else (false, false, false, false) in
  let b x k = if x then 1 lsl k else 0 in
  let ui = ref (b (not cs) 7 lor b sclk 5 lor b mosi 6) in
  let levels = if started t then t.inputs t.levels else t.levels in
  for k = 0 to 4 do
    if levels.(k) then ui := !ui lor (1 lsl k)
  done;
  let uio = ref 0 in
  for k = 0 to 7 do
    if levels.(16 + k) then uio := !uio lor (1 lsl k)
  done;
  t.i.ui_in := Bits.of_int ~width:8 !ui;
  t.i.uio_in := Bits.of_int ~width:8 !uio;
  let tbl () = match t.table with Some r -> Some (Cs.Reg.to_bits r) | None -> None in
  let before = if t.arm <> None then tbl () else None in
  if started t && now t >= 0 then t.on_cycle (now t) levels;
  sim_cycle t.sim t.i;
  (* the cycle-0 rule: the port bus's first item write after go (W) *)
  (match (t.p_wr, t.p_op, t.first_wr) with
  | Some w, Some op, None when t.go_at > 0 && t.cycle >= t.go_at ->
      if Bits.to_int (Cs.Node.to_bits w) <> 0 && Bits.to_int (Cs.Node.to_bits op) = Js_asic.Tport.op_item then t.first_wr <- Some t.cycle
  | _ -> ());
  (* go's table applied at this edge: the next cycle is go's slot-0 cycle *)
  (match t.arm with
  | Some ready when tbl () <> before ->
      t.arm <- None;
      t.go_at <- t.cycle + 1;
      t.ready <- ready;
      t.zero <- Some (t.cycle + 1 + ready)
  | _ -> ());
  if sample then t.rx <- (value t.o.uo_out lsr 7 land 1 = 1) :: t.rx;
  (* the pins *)
  let outs = pins_of t.o in
  if started t then Trace.sample t.rec_ (now t) outs;
  (* the ready measure: each started thread's first item (Barrel_image.first_item) in X *)
  (match (t.x_v, t.x_t, t.x_pc) with
  | Some v, Some th, Some pc when started t && Bits.to_int (Cs.Reg.to_bits v) = 1 ->
      let th = Bits.to_int (Cs.Reg.to_bits th) and pc = Bits.to_int (Cs.Reg.to_bits pc) in
      if (not (List.mem_assoc th t.seen)) && pc < Array.length t.img.prog then (
        match Jscompile.Barrel_image.first_item (Js_asic.Bisa.decode_a t.img.prog.(pc)) with
        | true -> t.seen <- (th, t.cycle - t.go_at) :: t.seen
        | false | (exception _) -> ())
  | _ -> ());
  (* late ports *)
  (match t.flags with
  | Some n when started t ->
      let f = Cs.Node.to_bits n in
      (match t.last_flags with
      | Some l when not (Bits.equal f l) ->
          for p = 0 to Js_asic.Barrel.ports - 1 do
            List.iter
              (fun (k, what) ->
                let nf = Js_asic.Tport.nflags in
                if Bits.to_int (Bits.select f ((nf * p) + k) ((nf * p) + k)) = 1 && Bits.to_int (Bits.select l ((nf * p) + k) ((nf * p) + k)) = 0 then
                  fault t (Printf.sprintf "port %d (%s) %s" p (Trace.pin_name (H.phys_of_port (match List.assoc_opt p t.img.pinmux with Some q -> q | None -> p))) what))
              [ (Js_asic.Tport.fl_under, "underrun"); (Js_asic.Tport.fl_over, "overrun"); (Js_asic.Tport.fl_late, "late @T") ]
          done
      | _ -> ());
      t.last_flags <- Some f
  | _ -> ());
  t.cycle <- t.cycle + 1;
  if t.cur <> None then (
    t.spi_at <- t.spi_at + 1;
    if t.spi_at >= Array.length t.spi then end_frame t);
  outs

let run_until_idle ?(limit = 2_000_000) t =
  let n = ref 0 in
  while (not (idle t)) && !n < limit do
    ignore (cycle t);
    incr n
  done;
  idle t

(* the load, the boot, the calls before the first cycle, each started
   thread's first start (its pre-run, then its ready PC: Bhost section 2),
   then go. The board's ready cycle (the largest ready of the started
   threads) after go's slot-0 cycle is the RTL's cycle 0: until then the
   bench's levels hold (those of its cycle 0) and the pins are recorded at
   negative cycles. *)
(* W7f: the host driver's pushes parked before go (push_flow, below) *)
let after_go : (t -> unit) ref = ref (fun _ -> ())

let go t =
  let slot () = match t.slot with Some r -> Bits.to_int (Cs.Reg.to_bits r) | None -> 0 in
  let run what = if not (run_until_idle t) then failwith ("e2e: " ^ what ^ " did not finish") in
  let poll_done tid =
    let fin = ref false and tries = ref 0 in
    while not !fin do
      submit t (H.status_ops ~tid) (fun res -> match res with [ b ] -> let _, d, f, _ = H.status_of b in fin := d || f | _ -> ());
      run (Printf.sprintf "thread %d's run alone" tid);
      incr tries;
      if !tries > 100 then failwith (Printf.sprintf "e2e: thread %d's run alone did not end" tid)
    done
  in
  (* the calls made before cycle 0 wait behind the load and the boot *)
  let pre = List.of_seq (Queue.to_seq t.jobs) in
  Queue.clear t.jobs;
  (* the first starts (Bhost section 2) *)
  let started = List.rev t.pre_started in
  let ready = H.ready t.img ~started in
  (* Bhost's bring-up: the chip's ID first (Bhost 9), the load, the boot,
     the calls, the first starts; go: the RTL's cycle 0 is [ready] after
     the cycle the table applies (found at the edge it changes; without
     the probe, the next slot-0 cycle after the commit) *)
  List.iter
    (function
      | H.Check_id -> submit t H.id_ops (fun res -> H.check_id t.img (List.concat res)); run "the ID read"
      | H.Ops ops -> submit t ops (fun _ -> ()); run "a bring-up step"
      | H.Poll_done tid -> poll_done tid
      | H.Idle n -> for _ = 1 to n do ignore (cycle t) done
      | H.Calls -> List.iter (fun j -> Queue.add j t.jobs) pre; run "the calls before go"
      | H.Go ops ->
          t.arm <- (if t.table <> None then Some ready else None);
          submit t ops (fun _ -> ());
          run "go")
    (H.bringup t.img ~started);
  let n = ref 0 in
  while t.arm <> None && !n < 32 do
    ignore (cycle t);
    incr n
  done;
  if t.zero = None then (
    t.arm <- None;
    let n = ref 0 in
    while slot () <> 0 && !n < 16 do
      ignore (cycle t);
      incr n
    done;
    t.go_at <- t.cycle;
    t.ready <- ready;
    t.zero <- Some (t.cycle + ready));
  !after_go t;
  (* the hold: the bench's cycle-0 levels until the board is ready *)
  while now t < 0 do
    ignore (cycle t)
  done;
  (* the cycle-0 rule (docs/arch.md section 5): cycle 0 is the cycle the
     board's first item is written to its port (the port bus in W), as the
     reference's first Put is at its cycle 0 (its first level on the pad
     at Core.Window.start's lower end). Seen by the hold: cycle 0 moves
     back there, the trace so far is restamped and the closed-loop
     reference catches up the cycles between (the bench's cycle-0 levels);
     not seen (a board whose threads first wait), or the reference is the
     old interpreter (its own costs: [first_item_zero] false): the ready
     cycle. *)
  match (t.first_wr, t.zero) with
  | Some w, Some z when t.first_item_zero && w < z ->
      let d = z - w in
      t.zero <- Some w;
      t.trace.rev <-
        List.map
          (function
            | Trace.Pin x -> Trace.Pin { x with t = x.t + d }
            | Fault x -> Fault { x with t = x.t + d }
            | Host x when x.t >= 0 -> Host { x with t = x.t + d }
            | e -> e)
          t.trace.rev;
      for k = 0 to d - 1 do
        t.on_cycle k t.levels
      done
  | _ -> ()

(* each started thread: (instance, its declared ready, the cycle after go
   its first item was in X, if it was) *)
let ready_report t =
  List.filter_map
    (fun (tid, tr) ->
      match List.find_opt (fun (th : H.thread) -> th.tid = tid) t.img.threads with
      | None -> None
      | Some th -> Some (th.inst, Option.map (fun (f : H.first) -> f.ready) (List.assoc_opt tr th.firsts), List.assoc_opt tid t.seen))
    (List.rev t.pre_started)

(* ---------------- Host calls (queued) ---------------- *)

let host_ev t op inst name value =
  Trace.add t.trace (Host { t = now t; op; inst; name; value });
  t.on_host op inst name (Some value)

(* r4-e2e-start: a start or a param write after go waits, as a host does,
   until the thread is not running (the bench made the call with the
   reference's instance idle: Interp.start and write are idle only); the
   status read again first in the queue, at most [idle_polls] times *)
let idle_polls = 200

let when_idle t tid frames k =
  if not (started t) then submit t frames k
  else
    let rec poll n =
      (H.status_ops ~tid, fun res ->
        let running = match res with [ b ] -> let r, _, _, _ = H.status_of b in r | _ -> false in
        if running && n < idle_polls then (let fr, k' = poll (n + 1) in submit_front t fr k') else submit_front t frames k)
    in
    let fr, k' = poll 0 in
    submit t fr k'


let thread t inst = match H.thread t.img inst with Some th -> th | None -> failwith ("e2e: no thread for " ^ inst)

let start t inst tr =
  let th = thread t inst in
  match List.assoc_opt tr th.entries with
  | None -> failwith ("e2e: no entry " ^ tr)
  | Some pc ->
      if not (started t) then t.pre_started <- (th.tid, tr) :: List.remove_assoc th.tid t.pre_started;
      when_idle t th.tid (H.start_ops ~tid:th.tid ~pc) (fun _ -> host_ev t "start" inst tr "-")

let stop t inst =
  let th = thread t inst in
  submit t (H.stop_ops ~tid:th.tid) (fun _ -> host_ev t "stop" inst "-" "-")

let reg t inst name =
  let th = thread t inst in
  match List.find_opt (fun (r : H.reg) -> r.r_name = name) th.regs with Some r -> (th, r) | None -> failwith ("e2e: no reg " ^ name)

let write t inst name v =
  let th, r = reg t inst name in
  let ops = List.concat (List.map2 (fun off w -> if off >= 0 then [ H.Write (H.data_base + (2 * H.word_addr th off), H.le16 w) ] else []) r.r_offs (H.split r.r_width v)) in
  when_idle t th.tid ops (fun _ -> host_ev t "write" inst name (Printf.sprintf "%x" v))

(* a read: the value from the words it has in the page (a word in a
   register or never stored reads 0) *)
let read t inst name =
  let th, r = reg t inst name in
  let ops = List.filter_map (fun off -> if off >= 0 then Some (H.Read (H.data_base + (2 * H.word_addr th off), 2)) else None) r.r_offs in
  submit t ops (fun res ->
      let ws = ref (List.map (fun b -> List.hd (H.words16 b)) res) in
      let words = List.map (fun off -> if off >= 0 then (match !ws with w :: rest -> ws := rest; w | [] -> 0) else 0) r.r_offs in
      let v = H.join words land if r.r_width >= 62 then -1 else (1 lsl r.r_width) - 1 in
      (* r5-w7c: wider than an int, in full (the top word masked) *)
      let wide () =
        let n = List.length words in
        let s = String.concat "" (List.rev (List.mapi (fun k w -> Printf.sprintf "%04x" (if k = n - 1 && r.r_width mod 16 <> 0 then w land ((1 lsl (r.r_width mod 16)) - 1) else w)) words)) in
        let rec strip s = if String.length s > 1 && s.[0] = '0' then strip (String.sub s 1 (String.length s - 1)) else s in
        strip s
      in
      host_ev t "read" inst name (if r.r_width > 62 then wide () else Printf.sprintf "%x" v))

let fifo t inst name =
  let th = thread t inst in
  match List.find_opt (fun (f : H.fifo) -> f.f_name = name) th.fifos with Some f -> f | None -> failwith ("e2e: no fifo " ^ name)

(* packed FIFOs: the host keeps half a ring word *)
let half : (string, int) Hashtbl.t = Hashtbl.create 4

(* r4-oracles: the host's half words are per chip (a bench of two chips
   with the same instance and FIFO names shared them) *)
let uid t = t.uid

let key_of t inst name = Printf.sprintf "%d:%s.%s" (uid t) inst name
(* /r4-oracles *)

let push t inst name v =
  let f = fifo t inst name in
  let key = key_of t inst name in
  if f.f_packed then (
    match Hashtbl.find_opt half key with
    | Some lo ->
        Hashtbl.remove half key;
        submit t [ H.Write (H.window f.f_ch, [ lo; v land 255 ]) ] (fun _ -> host_ev t "push" inst name (Printf.sprintf "%x" lo); host_ev t "push" inst name (Printf.sprintf "%x" v))
    | None -> Hashtbl.replace half key (v land 255))
  else submit t (H.push_ops f v) (fun _ -> host_ev t "push" inst name (Printf.sprintf "%x" v))

(* r5-w7c: a value wider than an int (Core.Host: its 16-bit words, low
   first), shown as [shown] *)
let write_words t inst name ~shown ws =
  let th, r = reg t inst name in
  let ws = List.init (List.length r.r_offs) (fun k -> Option.value ~default:0 (List.nth_opt ws k)) in
  let ops = List.concat (List.map2 (fun off w -> if off >= 0 then [ H.Write (H.data_base + (2 * H.word_addr th off), H.le16 w) ] else []) r.r_offs ws) in
  when_idle t th.tid ops (fun _ -> host_ev t "write" inst name shown)

let push_words t inst name ~shown ws =
  let f = fifo t inst name in
  let ws = List.init (H.words_of_width f.f_width) (fun k -> Option.value ~default:0 (List.nth_opt ws k)) in
  submit t [ H.Write (H.window f.f_ch, List.concat_map H.le16 ws) ] (fun _ -> host_ev t "push" inst name shown)

(* W7f: the host driver's words (Host_bytes): a ring's room read
   (count), then as many words as fit in one frame, again behind the
   host's other calls until all are in. Before go (the calls before the
   first cycle run until the host is idle) the rest is parked until go. *)
let flows : (string, int Queue.t * bool ref) Hashtbl.t = Hashtbl.create 4
let parked : (string, t * string * string) Hashtbl.t = Hashtbl.create 4

let rec flow t inst name =
  let f = fifo t inst name in
  let key = key_of t inst name in
  let q, active = Hashtbl.find flows key in
  submit t (H.count_ops f) (fun res ->
      let count = match res with [ b ] -> List.hd (H.words16 b) | _ -> 0 in
      let n = min (Queue.length q) (max 0 ((f.f_depth * H.words_of_width f.f_width) - count)) in
      let ws = List.init n (fun _ -> Queue.take q) in
      if ws <> [] then submit_front t [ H.Write (H.window f.f_ch, List.concat_map H.le16 ws) ] (fun _ -> List.iter (fun w -> host_ev t "push" inst name (Printf.sprintf "%x" w)) ws);
      if Queue.is_empty q then active := false else if started t then flow t inst name else Hashtbl.replace parked key (t, inst, name))

let push_flow t inst name w =
  let key = key_of t inst name in
  let q, active = match Hashtbl.find_opt flows key with Some x -> x | None -> let x = (Queue.create (), ref false) in Hashtbl.replace flows key x; x in
  Queue.add (w land 0xFFFF) q;
  if not !active then (active := true; flow t inst name)

let () =
  after_go :=
    fun t ->
      let mine = Hashtbl.fold (fun key (t', inst, name) acc -> if t' == t then (key, inst, name) :: acc else acc) parked [] in
      List.iter (fun (key, inst, name) -> Hashtbl.remove parked key; flow t inst name) mine

(* a packed FIFO's lone last byte goes as a word of its own *)
let flush_pushes t =
  let mine = Printf.sprintf "%d:" (uid t) in
  let keys = Hashtbl.fold (fun key lo acc -> if String.starts_with ~prefix:mine key then (key, lo) :: acc else acc) half [] in
  List.iter
    (fun (key, lo) ->
      Hashtbl.remove half key;
      match String.split_on_char '.' (String.sub key (String.length mine) (String.length key - String.length mine)) with
      | [ inst; name ] ->
          let f = fifo t inst name in
          submit t [ H.Write (H.window f.f_ch, [ lo; 0 ]) ] (fun _ -> host_ev t "push" inst name (Printf.sprintf "%x" lo))
      | _ -> ())
    keys

let pending_pop : (string, int list) Hashtbl.t = Hashtbl.create 4

(* a pop: the count, then the window if a whole value is there.
   r4-oracles: whether a packed word's high byte is waiting is decided
   when the pop's turn comes in the host's queue, not when it is asked
   (two pops asked before the first's word was read both read a word,
   and the first word's high byte was lost) *)
(* r4-e2e: if no whole value is there, the count again (first in the queue) while the RTL's cycle is
   before [until] (the reference's pop cycle plus the comparator's slack:
   e2e/interp.ml pop_slack); past it the pop gives nothing *)
let pop t ?(until = min_int) inst name =
  let f = fifo t inst name in
  let key = key_of t inst name in
  submit t [] (fun _ ->
  match Hashtbl.find_opt pending_pop key with
  | Some (v :: rest) ->
      (* the high byte of a packed word read earlier *)
      Hashtbl.replace pending_pop key rest; host_ev t "pop" inst name (Printf.sprintf "%x" v)
  | _ ->
      let rec count_job () =
        (H.count_ops f, fun res ->
          let count = match res with [ b ] -> List.hd (H.words16 b) | _ -> 0 in
          let need = if f.f_packed then 1 else H.words_of_width f.f_width in
          if count < need && now t < until then (let fr, k = count_job () in submit_front t fr k)
          else if count < need then t.on_host "pop" inst name None
          else if count >= need then
            submit_front t (H.pop_ops { f with f_width = (if f.f_packed then 16 else f.f_width) }) (fun res ->
                let ws = match res with [ b ] -> H.words16 b | _ -> [] in
                if f.f_packed then (
                  match ws with
                  | [ w ] ->
                      Hashtbl.replace pending_pop key [ w lsr 8 ];
                      host_ev t "pop" inst name (Printf.sprintf "%x" (w land 255))
                  | _ -> ())
                else if f.f_width > 62 then
                  (* wider than an int (H.join would wrap): the words' hex, high first, as interp.ml's [hex] prints the reference's *)
                  let s = String.concat "" (List.rev_map (Printf.sprintf "%04x") ws) in
                  let rec strip i = if i < String.length s - 1 && s.[i] = '0' then strip (i + 1) else i in
                  host_ev t "pop" inst name (String.sub s (strip 0) (String.length s - strip 0))
                else host_ev t "pop" inst name (Printf.sprintf "%x" (H.join ws land if f.f_width >= 62 then -1 else (1 lsl f.f_width) - 1))))
      in
      let fr, k = count_job () in
      submit_front t fr k)

let show_status (running, done_, failed, code) = if failed then Printf.sprintf "failed %d" code else if running then "busy" else if done_ then "done" else "idle"

let status t inst ?(stopped = false) () =
  let th = thread t inst in
  submit t (H.status_ops ~tid:th.tid) (fun res ->
      let s = match res with [ b ] -> show_status (H.status_of b) | _ -> "?" in
      let s = if s = "idle" && stopped then "stopped" else s in
      host_ev t "status" inst "-" s)

(* lx-data: the host waits (status polls, first in its queue) until the
   instance is not running: a read after the reference's transaction
   ended reads what the RTL's left, however much slower it ran *)
let wait_done t inst =
  let th = thread t inst in
  let rec k res =
    match res with
    | [ b ] ->
        let running, _, _, _ = H.status_of b in
        if running then submit_front t (H.status_ops ~tid:th.tid) k
    | _ -> ()
  in
  submit t (H.status_ops ~tid:th.tid) k
(* /lx-data *)

(* ---------------- ISA conformance probe ---------------- *)

(* Does the chip run ISA A (hw/src/bisa.ml)? A one-thread image: LDI r0,
   #0x5A5; ST r0, [page + 3]; DONE, encoded by Bisa; after it the data
   word must be 0x5A5 and the thread done. *)
let probe prog =
  let img =
    {
      H.board = "isa-probe";
      prog;
      data = [ (16, Array.make 16 0) ];
      slot_table = [| 0; -1; -1; -1; -1; -1; -1; -1 |];
      threads = [ { tid = 0; inst = "probe"; process = "probe"; page = 1; t_slots = 1; entries = [ ("run", 0) ]; firsts = []; regs = [ { r_name = "w"; r_kind = Result; r_width = 16; r_offs = [ 3 ] } ]; fifos = []; ports = [] } ];
      chans = [];
      polys = [];
      conds = [];
      cknets = [];
      pindrv = [];
      pinmux = [];
      chip_id = H.chip_id;
      bank = [];
      boot = None;
      gaps = [];
    }
  in
  let t = create img in
  start t "probe" "run";
  go t;
  for _ = 1 to 200 do
    ignore (cycle t)
  done;
  read t "probe" "w";
  status t "probe" ();
  ignore (run_until_idle t);
  let got op = List.find_map (function Trace.Host h when h.op = op -> Some h.value | _ -> None) (Trace.events t.trace) in
  (Option.value ~default:"?" (got "read"), Option.value ~default:"?" (got "status"))

let isa_probe () =
  let module B = Js_asic.Bisa in
  let module A = Js_asic.Bdecode.Asm in
  (* the harness itself: the same program in bdecode's own encoding must pass *)
  let own = Array.of_list (A.assemble A.[ ldi 0 0x5A5; st 0 3; done_ ]) in
  let harness = match probe own with "5a5", "done" -> "host protocol ok (load, start, go, read, status: bdecode-encoded probe passes)" | r, s -> Printf.sprintf "HOST PROTOCOL BROKEN (bdecode-encoded probe: word %s, thread %s)" r s in
  match probe (Array.map B.encode_a [| B.Ldi { rd = 0; imm = 0x5A5 }; St { rd = 0; off = 3 }; Done |]) with
  | "5a5", "done" -> Ok ("the chip runs ISA A (Bisa LDI/ST/DONE probe passes); " ^ harness)
  | r, s -> Error (Printf.sprintf "the chip does not run ISA A: Bisa's LDI r0,#0x5A5; ST r0,[page+3]; DONE left the word %s and the thread %s (the decoder is bdecode.ml's own encoding); %s" r s harness)
