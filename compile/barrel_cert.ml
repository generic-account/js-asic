(* The translation-validation certificate of a barrel ISA A program
   (jsc -target barrel-a -cert DIR; checked by verif/tv). Per instance, a
   text file DIR/<board>.<instance>.cert:

     cert 1
     instance <board> <instance> <process>
     w <addr> <hex>                       the program, ISA A words
     entry <transaction index> <addr>     where each transaction starts
     home <var id> <word> r <reg>         where a var word lives at every
     home <var id> <word> p <offset>        block boundary (all of them)
     persist <mask>                       registers that outlive a transaction
     port <p> <line key>                  port p carries this line
     tick <p> <u>                         port p's count is u cycles (pulse
                                          segments, AT)
     chan <index> <channel id>            CHK/POP/PUSH channel numbers
     pin <chip pin> <pin id>              DRV/RDP/pin-low chip ports
     cent <k> <a> <b> <lut> <held> <thr> <ts>
                                          condition entry k (pseudo-port
                                          24 + k, sources 120 + k, fired):
                                          sources P<pin id> F<flag> E<k> Z,
                                          LUT, held, thr (-1: run-time), tick
     flag <k> <var id>                    soft flag k mirrors this 1-bit var
     poly <index> <width> <poly>          CRC table entries
     table <offset> <word> ...            an LDX table (offset from
                                          Barrel_layout.table_base)
     state <t> <m> <s> <addr>             block correspondence: state s of
                                          the m-th machine (pre-order) of
                                          transaction t starts at addr
     handler <t> <m> <i> <addr>           its ~on entry i's handler
     loop <t> <k> <addr> <tested>         a loop head: the passes of the k-th
                                          node (pre-order, Target.iter_node)
                                          of transaction t (a stream, a
                                          skip) start at addr; tested 1: past
                                          the zero test of its count (a node
                                          held twice: its j-th line is its
                                          j-th pre-order place)
     bitrun <t> <k> <len> <step>          the loop at node k is a run of len
                                          branch items on bits j0, j0+step,
                                          ... of one word (its first is
                                          node k: Barrel_lower.bit_loop)
     shunt <top> <found> <port> <w> <wire>
                                          a software hunt's loop at top, on
                                          to found when the last w bits read
                                          are wire (newest at bit 0)
     late <addr>                          an IN of the receive split: it
                                          reads bits received before the
                                          OUTs just before it
     prerun <addr> <i> ...                the image's first start of the
                                          entry at addr: these ops of its
                                          setup segment run first
                                          (Barrel_image.setup_segment)
     seg <addr> <n>                       ... out of a segment of n ops
     end

   Only data the lowering already has; the checker trusts none of it
   beyond using it as the claimed correspondence (a wrong home or state
   address makes the proof fail, not pass). *)
open Protodsl
module L = Barrel_lower
module C = Barrel_code

let enabled = ref false

type info = {
  homes : ((int * int) * L.home) list;
  ports : (string * int) list;
  chans : int list;
  pins : (int * int) list; (* pin id, chip pin *)
  conds : Cond_net.entry list;
  flags : int list;
  polys : (int * int) list;
  ticks : (int * int) list; (* port, cycles a count *)
  machines : (Ir.node * (int * int) list * int list) list; (* node, state labels, handler labels *)
  loops : (int * Ir.node * bool) list; (* head label, item, tested *)
  bitruns : (Ir.node * int * int) list; (* first branch, len, step *)
  shunts : (int * int * int * int * int) list; (* top, found labels, port, width, wire pattern *)
}

let pending : (L.st * (Ir.node * (int * int) list * int list) list ref) list ref = ref []
let pending_loops : (L.st * (int * Ir.node * bool) list ref) list ref = ref []
let pending_runs : (L.st * (Ir.node * int * int) list ref) list ref = ref []
let pending_shunts : (L.st * (int * int * int * int * int) list ref) list ref = ref []
let infos : (C.ins list * info) list ref = ref []

let () =
  (L.on_machine :=
     fun st n labels handlers ->
       if !enabled then
         match List.assq_opt st !pending with
         | Some l -> l := (n, labels, handlers) :: !l
         | None -> pending := (st, ref [ (n, labels, handlers) ]) :: !pending);
  (L.on_loop :=
     fun st l n tested ->
       if !enabled then
         match List.assq_opt st !pending_loops with
         | Some r -> r := (l, n, tested) :: !r
         | None -> pending_loops := (st, ref [ (l, n, tested) ]) :: !pending_loops);
  (L.on_bitrun :=
     fun st n len step ->
       if !enabled then
         match List.assq_opt st !pending_runs with
         | Some r -> r := (n, len, step) :: !r
         | None -> pending_runs := (st, ref [ (n, len, step) ]) :: !pending_runs);
  (L.on_shunt :=
     fun st top found port w wire ->
       if !enabled then
         match List.assq_opt st !pending_shunts with
         | Some r -> r := (top, found, port, w, wire) :: !r
         | None -> pending_shunts := (st, ref [ (top, found, port, w, wire) ]) :: !pending_shunts);
  L.on_lowered :=
    fun st r ->
      if !enabled then (
        let ms = match List.assq_opt st !pending with Some l -> List.rev !l | None -> [] in
        pending := List.filter (fun (s, _) -> s != st) !pending;
        let loops = match List.assq_opt st !pending_loops with Some l -> List.rev !l | None -> [] in
        pending_loops := List.filter (fun (s, _) -> s != st) !pending_loops;
        let bitruns = match List.assq_opt st !pending_runs with Some l -> List.rev !l | None -> [] in
        pending_runs := List.filter (fun (s, _) -> s != st) !pending_runs;
        let shunts = match List.assq_opt st !pending_shunts with Some l -> List.rev !l | None -> [] in
        pending_shunts := List.filter (fun (s, _) -> s != st) !pending_shunts;
        let info =
          { homes = Hashtbl.fold (fun k h acc -> (k, h) :: acc) st.L.homes [] |> List.sort compare; ports = st.L.ports; chans = st.L.chans;
            pins = Hashtbl.fold (fun id n acc -> (id, n) :: acc) st.L.pins [] |> List.sort compare; conds = st.L.cn.es; flags = st.L.cn.flags; polys = st.L.polys;
            ticks = List.map (fun (_, port) -> (port, L.port_tick st port)) st.L.ports |> List.sort_uniq compare; machines = ms; loops; bitruns; shunts }
        in
        infos := (r.unopt, info) :: !infos)

(* the machines of a transaction, pre-order (Target.iter_node) *)
let machines_of (t : Ir.transaction) =
  let out = ref [] in
  List.iter (Target.iter_node (fun n -> match n with Ir.Machine _ -> out := n :: !out | _ -> ())) t.body;
  List.rev !out

let index_q x l =
  let rec go i = function [] -> None | y :: r -> if y == x then Some i else go (i + 1) r in
  go 0 l

(* the [k]-th (from 0) index of [x] in [l] *)
let index_qk k x l =
  let rec go i k = function [] -> None | y :: r -> if y == x then if k = 0 then Some i else go (i + 1) (k - 1) r else go (i + 1) k r in
  go 0 k l

(* The timing relation at the cuts (verif/cert, docs/studies/certify.md),
   for an instance with one port (the prototype's scope):
     slots <k>                    the thread's slots
     tcfg <p> <mode>              at the states, port p has this mode word
                                  and a / b = its line's read point / the
                                  bit time less it (IR terms)
     tmode <addr> <p> <kind> <K>  a mode of the cut at addr: port p's
                                  queue and the IR's grid: entry (the
                                  transaction's start), idle (fresh grid),
                                  busy (a send queued: the grid's next
                                  change = the queue's end), armf / armc
                                  (a repeating RX word hunting from x:
                                  the IR's grid fresh / its last read
                                  x - 1); K >= 0: the thread's last op at
                                  most K cycles after x (-1: no bound)
   K: every op of the program once at the issue gap, after an IN's data
   (sync): the loop from the IN to the cut, with room. The validator
   checks all of it. *)
let timing oc (i : Barrel.inst) (ops : Js_asic.Bisa.op array) (info : info) entries states =
  let module Bi = Js_asic.Bisa in
  let module R = Protodsl.Barrel_model in
  let p fmt = Printf.fprintf oc fmt in
  match info.ports with
  | [ (_, port) ] ->
      let k = Option.value ~default:1 i.slots_a in
      p "slots %d\n" k;
      Array.iter (function Bi.Pcfg { p = q; reg = 0; b = I m; _ } when q = port -> p "tcfg %d %d\n" port m | _ -> ()) ops;
      let armed = Array.exists (function Bi.Out { p = q; f; _ } -> q = port && f.rep && f.keep && not f.tx | _ -> false) ops in
      let bound = (Array.length ops * R.issue_gap k) + R.sync + R.slot_gap k in
      List.iter (fun a -> p "tmode %d %d entry -1\n" a port) entries;
      List.iter
        (fun a -> if armed then (p "tmode %d %d armf %d\n" a port bound; p "tmode %d %d armc %d\n" a port bound) else (p "tmode %d %d idle -1\n" a port; p "tmode %d %d busy -1\n" a port))
        states
  | _ -> ()

let write ~dir (inst : Ir.instance) (i : Barrel.inst) =
  match i.lowered with
  | None -> ()
  | Some r -> (
      match List.assq_opt r.unopt !infos with
      | None -> failwith ("Barrel_cert: no record of the lowering of " ^ i.name)
      | Some info ->
          let la = C.layout_a r.code in
          let file = Filename.concat dir (Printf.sprintf "%s.%s.cert" i.board i.name) in
          let oc = open_out file in
          let p fmt = Printf.fprintf oc fmt in
          p "cert 1\ninstance %s %s %s\n" i.board i.name i.process;
          Array.iteri (fun a o -> p "w %d %08x\n" a (Js_asic.Bisa.encode_a o)) la.a_ops;
          let txs = inst.process.transactions in
          List.iteri
            (fun ti (t : Ir.transaction) ->
              match List.assoc_opt t.t_name r.entries with Some l -> p "entry %d %d\n" ti (C.resolve la.a_label l) | None -> ())
            txs;
          List.iter (fun ((id, k), h) -> match h with L.Hreg reg -> p "home %d %d r %d\n" id k reg | Hpage off -> p "home %d %d p %d\n" id k off) info.homes;
          p "persist %d\n" r.persist;
          List.iter (fun (k, port) -> p "port %d %s\n" port k) info.ports;
          List.iter (fun (port, u) -> p "tick %d %d\n" port u) info.ticks;
          List.iteri (fun ix c -> p "chan %d %d\n" ix c) info.chans;
          List.iter (fun (id, n) -> p "pin %d %d\n" n id) info.pins;
          let src : Cond_net.src -> string = function Pin q -> Printf.sprintf "P%d" q.pin_id | Flag v -> Printf.sprintf "F%d" v | Ent e -> Printf.sprintf "E%d" e | Zero -> "Z" in
          List.iteri
            (fun k (e : Cond_net.entry) ->
              p "cent %d %s %s %d %d %d %d\n" k (src e.a) (src e.b) e.lut (if e.mode = Held then 1 else 0) (match e.thr with Static n -> n | Runtime _ -> -1) e.tick)
            info.conds;
          List.iteri (fun k v -> p "flag %d %d\n" k v) info.flags;
          List.iteri (fun ix (w, poly) -> p "poly %d %d %d\n" ix w poly) info.polys;
          List.iter (fun (off, ws) -> p "table %d %s\n" off (String.concat " " (List.map string_of_int ws))) r.layout.tables;
          (* the receive split's late reads: INs of bits already received
             before the OUTs just before them (Barrel_lower.split_flush) *)
          let late = ref [] in
          let rec walk = function
            | L.Ev { kind = L.Ev_late; pre; _ } -> (match List.rev pre with (Js_asic.Bisa.In _ as o) :: _ -> late := o :: !late | _ -> ())
            | L.Ev _ -> ()
            | L.Loop { body; _ } -> List.iter walk body
          in
          List.iter (fun (x : L.xfer) -> List.iter walk x.x_trace) r.xfers;
          Array.iteri
            (fun a o -> if List.exists (fun l -> l == o || List.exists (fun (n, o0) -> n == o && o0 == l) r.origin) !late then p "late %d\n" a)
            la.a_ops;
          (* the block correspondence: labels that survived to the final code *)
          let addr l = Hashtbl.find_opt la.a_label l in
          List.iteri
            (fun ti (t : Ir.transaction) ->
              let ms = machines_of t in
              List.iter
                (fun (n, labels, handlers) ->
                  match index_q n ms with
                  | None -> ()
                  | Some mi ->
                      List.iter (fun (s, l) -> match addr l with Some a -> p "state %d %d %d %d\n" ti mi s a | None -> ()) labels;
                      List.iteri (fun hi l -> match addr l with Some a -> p "handler %d %d %d %d\n" ti mi hi a | None -> ()) handlers)
                info.machines)
            txs;
          (* loop heads: by the item's pre-order index in each transaction holding it *)
          List.iteri
            (fun ti (t : Ir.transaction) ->
              let nodes = ref [] in
              List.iter (Target.iter_node (fun n -> nodes := n :: !nodes)) t.body;
              let nodes = List.rev !nodes in
              (* a node the program holds twice (one OCaml value in both
                 arms of a branch: modbus's char items under 8N2 and 8E1)
                 has a loop per copy: the j-th loop the lowering reports
                 for it is its j-th place in pre-order (both lower arms in
                 order; a wrong pairing only refutes) *)
              let seen = ref [] in
              List.iter
                (fun (l, n, tested) ->
                  let j = List.length (List.filter (fun m -> m == n) !seen) in
                  seen := n :: !seen;
                  let k = match index_qk j n nodes with Some k -> Some k | None -> index_q n nodes in
                  match (k, addr l) with Some k, Some a -> p "loop %d %d %d %d\n" ti k a (if tested then 1 else 0) | _ -> ())
                info.loops;
              List.iter (fun (n, len, step) -> match index_q n nodes with Some k -> p "bitrun %d %d %d %d\n" ti k len step | None -> ()) info.bitruns)
            txs;
          List.iter (fun (top, found, port, w, wire) -> match addr top with Some a -> p "shunt %d %d %d %d %d\n" a (Option.value ~default:(-1) (addr found)) port w wire | None -> ()) info.shunts;
          List.iter
            (fun a ->
              let seg, pre = Barrel_image.setup_segment la.a_ops a in
              if pre <> [] then p "prerun %d %s\nseg %d %d\n" a (String.concat " " (List.map string_of_int pre)) a (Array.length seg))
            (List.sort_uniq compare (List.map (fun (_, l) -> C.resolve la.a_label l) r.entries));
          timing oc i la.a_ops info (List.sort_uniq compare (List.map (fun (_, l) -> C.resolve la.a_label l) r.entries))
            (List.sort_uniq compare (List.concat_map (fun (_, labels, _) -> List.filter_map (fun (_, l) -> addr l) labels) info.machines));
          p "end\n";
          close_out oc)
