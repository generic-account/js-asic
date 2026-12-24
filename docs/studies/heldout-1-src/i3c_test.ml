(* I3C bench: the controller against a behavioural I3C target (written
   here from the spec): ENTDAA, private write (T = odd parity), private
   read (T = more data; controller ends with Sr), and an IBI. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uo = Proto.uo and uio = Proto.uio

type slot = R | Pp of bool | Od of bool | Pp_rel of bool (* drive, release at the rise (T = 1) *)

type model = {
  mutable q : slot list;
  mutable cur : slot option;
  mutable got : bool list; (* bits read in this phase, newest first *)
  mutable k : (bool list -> unit) option; (* when the queue is done *)
  mutable drive : bool option; (* Some false = low, Some true = high (pp) *)
  mutable da : int option;
  mutable daa_armed : bool;
  mutable writes : int list;
  mutable parity_bad : int;
  mutable reads : int list; (* bytes to send *)
  mutable ibi : int option; (* mandatory byte to send in an IBI *)
  mutable ibi_phase : bool;
  mutable idle_for : int;
}

let pid = 0x0123_4567_89AB and bcr = 0x06 and dcr = 0x44

let m =
  { q = []; cur = None; got = []; k = None; drive = None; da = None; daa_armed = false; writes = []; parity_bad = 0; reads = [ 0x11; 0x22; 0x33; 0x44 ]; ibi = None;
    ibi_phase = false; idle_for = 0 }

let bits_of v n = List.init n (fun i -> (v lsr (n - 1 - i)) land 1 = 1)
let int_of l = List.fold_left (fun a b -> (a lsl 1) lor if b then 1 else 0) 0 l
let parity v = let rec go v p = if v = 0 then p else go (v lsr 1) (p lxor (v land 1)) in go v 0

let now = ref 0
let dbg = Sys.getenv_opt "DBG" <> None
let phase q k = m.q <- q; m.got <- []; m.k <- Some k

let rec after_header bits =
  let a = int_of (List.filteri (fun i _ -> i < 7) bits) and rw = List.length bits = 8 && List.nth bits 7 in
  let mine = m.da = Some a in
  if m.ibi_phase then (* our IBI address went out; the controller ACKs *)
    phase [ R ] (fun ack ->
        if not (List.hd ack) then
          match m.ibi with
          | Some b -> m.ibi <- None; phase (List.map (fun x -> Pp x) (bits_of b 8) @ [ Pp false ]) (fun _ -> m.ibi_phase <- false)
          | None -> ())
  else if a = 0x7E && not rw then phase [ Od false ] (fun _ -> ccc ())
  else if a = 0x7E && rw && m.daa_armed && m.da = None then
    phase [ Od false ] (fun _ ->
        phase (List.map (fun b -> Od b) (bits_of ((pid lsl 16) lor (bcr lsl 8) lor dcr) 64) @ List.init 8 (fun _ -> R)) (fun d ->
            let v = int_of d in
            let a = v lsr 1 in
            if parity a lxor 1 = v land 1 then (m.da <- Some a; phase [ Od false ] (fun _ -> ()))))
  else if mine && not rw then phase [ Od false ] (fun _ -> write_bytes ())
  else if mine && rw then phase [ Od false ] (fun _ -> read_bytes ())
  else ()

and ccc () = phase (List.init 9 (fun _ -> R)) (fun b -> if int_of (List.filteri (fun i _ -> i < 8) b) = 0x07 then m.daa_armed <- true)

and write_bytes () =
  phase (List.init 9 (fun _ -> R)) (fun b ->
      let v = int_of (List.filteri (fun i _ -> i < 8) b) and t = List.nth b 8 in
      if (parity v lxor 1 = 1) <> t then m.parity_bad <- m.parity_bad + 1;
      m.writes <- m.writes @ [ v ];
      write_bytes ())

and read_bytes () =
  match m.reads with
  | [] -> ()
  | b :: rest ->
      if dbg then Printf.printf "  read byte %x at %d\n" b !now;
      m.reads <- rest;
      let more = rest <> [] in
      phase (List.map (fun x -> Pp x) (bits_of b 8) @ [ (if more then Pp_rel true else Pp false) ]) (fun _ -> if more then read_bytes ())

let start_seen () = if dbg then print_endline "  start"; m.cur <- None; m.drive <- None; phase (List.init 8 (fun _ -> R)) after_header

let () = ignore after_header

let model bn ~scl ~sda =
  let prev_scl = ref true and prev_sda = ref true and pp_sda = ref true and scl_d = ref true in
  fun _cyc ->
    now := _cyc;
    (* both as they were last cycle (SCL's net is resolved before SDA's) *)
    let s = !scl_d and d = Option.value bn.last.(sda) ~default:true in
    scl_d := Option.value bn.last.(scl) ~default:true;
    (* START / Sr: SDA falls with SCL high; STOP: rises with SCL high *)
    if s && !prev_scl && !pp_sda && not d && not m.ibi_phase then start_seen ()
    else if s && !prev_scl && (not !pp_sda) && d then (if dbg then Printf.printf "  stop %d\n" _cyc; m.q <- []; m.cur <- None; m.k <- None; m.drive <- None)
    else if s && not !prev_scl then (
      (* rise: read *)
      (match m.cur with Some R -> m.got <- d :: m.got | Some (Pp_rel _) -> m.drive <- None | _ -> ()))
    else if (not s) && !prev_scl then (
      (* fall: the next slot *)
      if false then Printf.printf "  fall %d: q %d got %d\n" _cyc (List.length m.q) (List.length m.got);
      (match (m.q, m.k) with
      | [], Some k -> m.k <- None; k (List.rev m.got)
      | _ -> ());
      match m.q with
      | x :: rest ->
          m.q <- rest;
          m.cur <- Some x;
          m.drive <- (match x with R -> None | Pp b | Pp_rel b -> Some b | Od b -> if b then None else Some false);
          if rest = [] then ()
      | [] -> m.cur <- None; m.drive <- None);
    (* an IBI: pull SDA low on a bus idle for a while *)
    m.idle_for <- (if s && d then m.idle_for + 1 else 0);
    if m.ibi <> None && (not m.ibi_phase) && m.idle_for > 200 && m.q = [] then (
      m.ibi_phase <- true;
      m.drive <- Some false;
      (match m.da with Some a -> phase (List.map (fun b -> Od b) (bits_of ((a lsl 1) lor 1) 8)) after_header | None -> ()));
    (* the queue was set up at the last fall: drain its done-check at the next fall *)
    pp_sda := !prev_sda;
    prev_scl := s;
    prev_sda := d;
    match m.drive with None -> None | Some v -> Some { I.value = v; enable = true }

let () =
  print_endline "i3c: controller vs behavioural target";
  let bn = bench [ Proto.ir I3c.i3c_board ] [ ("scl", [ (0, uo 0) ]); ("sda", [ (0, uio 0); (0, uio 1) ]) ] in
  let c = chip bn 0 in
  drive bn "sda" (model bn ~scl:(net bn "scl") ~sda:(net bn "sda"));
  let cmd op a n = ignore (I.push c "i3c_controller" "cmds" (bits 18 ((op lsl 16) lor (a lsl 8) lor n))) in
  cmd 2 0x08 4 (* ENTDAA from 0x08 *);
  cmd 0 0x08 3 (* write 3 bytes *);
  List.iter (fun v -> ignore (I.push c "i3c_controller" "wdata" (bits 8 v))) [ 0xA5; 0x01; 0xFF ];
  cmd 1 0x08 2 (* read 2 of 4: ends with Sr *);
  I.start c "i3c_controller" "serve";
  run bn 20000;
  if Sys.getenv_opt "DBG" <> None then (
    let lo = int_of_string (Sys.getenv "DBG") in
    print_endline ("scl " ^ show_edges (List.filter (fun (c, _) -> c >= lo && c < lo + 300) (edges bn "scl")));
    print_endline ("sda " ^ show_edges (List.filter (fun (c, _) -> c >= lo && c < lo + 300) (edges bn "sda"))));
  m.ibi <- Some 0x5C;
  run bn 20000;
  cmd 1 0x08 5 (* read 5: the target ends after its last 2 *);
  run bn 20000;
  check_eq "dynamic address" (function None -> "none" | Some a -> show_hex a) (Some 0x08) m.da;
  check_eq "daa record" show_hexes [ pid; (bcr lsl 8) lor dcr ]
    (match drain c "i3c_controller" "daa" with [ v ] -> [ v lsr 16; v land 0xFFFF ] | l -> l);
  check_eq "writes" show_hexes [ 0xA5; 0x01; 0xFF ] m.writes;
  check_eq "T parity errors" show_int 0 m.parity_bad;
  check_eq "reads" show_hexes [ 0x11; 0x22; 0x33; 0x44 ] (drain c "i3c_controller" "rdata");
  check_eq "ibi" show_hexes [ (((0x08 lsl 1) lor 1) lsl 8) lor 0x5C ] (drain c "i3c_controller" "ibis");
  check_eq "status" show_hexes [ (4 lsl 13) lor 0x09; 0x03; 0x02; (3 lsl 13) lor 0x02 ] (drain c "i3c_controller" "status");
  exit (if !failures = 0 then 0 else 1)
