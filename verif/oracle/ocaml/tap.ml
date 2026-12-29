(* Oracle traces: after a test (a board test or a randomised case), every
   bench it built is written as JSON: each net's level at cycle 0 and its
   edges, plus the host's operations ([Interp_tap]) and any notes the case
   adds. Format (docs/verification-oracles.md, "trace format"):

   { "format": "js-asic-oracle-trace/1", "test", "case", "period_ps",
     "status", "harness_failures", "notes": {k: v},
     "benches": [ { "cycles", "chips": [global id],
                    "nets": [ { "name", "pins": [[bench chip, "uo0"]], "init", "edges": [[cycle, 0|1]] } ] } ],
     "host": [ { "chip", "at", "op", "inst", "port", "value": "0x.." } ] }

   Chips stepped outside any bench (Interp.step driven by the test itself,
   e.g. the USB host model) are added as one more bench with "lone": true,
   from Interp_tap's per-pin wire log: nets ui0..uio7 of each such chip.

   On the RTL (../rtltap: "mode": "rtl"), each bench has "rtl": per chip,
   whether it ran on the RTL; the host's pops, reads and final statuses
   are the RTL's (Interp.rtl_host, at the RTL's cycles; "status" values
   are names); and the benches run on after the test until the RTL's
   hosts are idle and the nets quiet ([settle]), since the RTL starts its
   transfers some hundred cycles after the interpreter (its host's SPI).

   Kept small so it can be switched to the shared trace format later. *)
module I = Interp

let notes : (string * string) list ref = ref []
let note k v = notes := (k, v) :: !notes
let notef k fmt = Printf.ksprintf (note k) fmt

let reset () =
  I.reset ();
  Harness.benches := [];
  notes := []

let str s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter
    (function
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | c when Char.code c < 0x20 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
      | c -> Buffer.add_char b c)
    s;
  Buffer.add_char b '"';
  Buffer.contents b

let pin_name i = if i < 8 then Printf.sprintf "ui%d" i else if i < 16 then Printf.sprintf "uo%d" (i - 8) else Printf.sprintf "uio%d" (i - 16)
let b01 v = if v then "1" else "0"
let list f l = "[" ^ String.concat "," (List.map f l) ^ "]"

let bench_json (b : Harness.bench) =
  let nets =
    Array.to_list
      (Array.mapi
         (fun i (name, ends) ->
           let edges = List.rev b.edges.(i) in
           let init = match (edges, b.last.(i)) with (_, v) :: _, _ -> not v | [], Some v -> v | [], None -> true in
           Printf.sprintf "{\"name\":%s,\"pins\":%s,\"init\":%s,\"edges\":%s}" (str name)
             (list (fun (c, p) -> Printf.sprintf "[%d,%s]" c (str (pin_name p))) ends)
             (b01 init)
             (list (fun (c, v) -> Printf.sprintf "[%d,%s]" c (b01 v)) edges))
         b.nets)
  in
  Printf.sprintf "{\"cycles\":%d,\"chips\":%s,\"rtl\":%s,\"nets\":%s}" b.now
    (list (fun c -> string_of_int (I.id c)) (Array.to_list b.chips))
    (list (fun c -> if I.has_rtl c then "true" else "false") (Array.to_list b.chips))
    (list Fun.id nets)

(* A chip stepped outside every bench: its 24 pins as nets named ui0.. *)
let lone_json (t, (r : I.pins_rec)) =
  let nets =
    List.init I.pins (fun i ->
        Printf.sprintf "{\"name\":%s,\"pins\":[[0,%s]],\"init\":%s,\"edges\":%s}" (str (pin_name i)) (str (pin_name i)) (b01 r.first.(i))
          (list (fun (c, v) -> Printf.sprintf "[%d,%s]" c (b01 v)) (List.rev r.edges.(i))))
  in
  Printf.sprintf "{\"cycles\":%d,\"chips\":[%d],\"rtl\":[%b],\"lone\":true,\"nets\":%s}" r.steps (I.id t) (I.has_rtl t) (list Fun.id nets)

let lone_chips () =
  let in_bench t = List.exists (fun (b : Harness.bench) -> Array.exists (fun c -> c == t) b.chips) !Harness.benches in
  List.filter (fun (t, _) -> not (in_bench t)) (List.rev !I.pin_log)

let host_json (h : I.host_op) =
  Printf.sprintf "{\"chip\":%d,\"at\":%d,\"op\":%s,\"inst\":%s,\"port\":%s,\"value\":%s}" h.chip h.at (str h.op) (str h.inst)
    (str h.port) (str h.value)

(* the host's operations: on the RTL, a chip's results are its RTL's *)
let host_ops () =
  let by_id = List.map (fun (t, i) -> (i, t)) !I.chips in
  let on_rtl c = match List.assoc_opt c by_id with Some t -> I.has_rtl t | None -> false in
  List.filter (fun (h : I.host_op) -> not (on_rtl h.chip && List.mem h.op [ "pop"; "read" ])) (List.rev !I.log) @ I.rtl_host ()

let dump ~file ~test ~case ~status ~failures =
  let host = host_ops () in
  let notes = I.chip_notes () @ List.rev !notes in
  let oc = open_out file in
  Printf.fprintf oc
    "{\"format\":\"js-asic-oracle-trace/1\",\"mode\":%s,\"test\":%s,\"case\":%d,\"period_ps\":16667,\"status\":%s,\"harness_failures\":%d,\n\"notes\":{%s},\n\"benches\":%s,\n\"host\":%s}\n"
    (str I.mode) (str test) case (str status) failures
    (String.concat "," (List.map (fun (k, v) -> str k ^ ":" ^ str v) notes))
    (list Fun.id (List.map bench_json (List.rev !Harness.benches) @ List.map lone_json (lone_chips ())))
    (list host_json host);
  close_out oc

(* On the RTL: run each bench on until its RTL hosts are idle, then until
   no net has changed for [quiet] cycles (at most [cap] more). *)
let settle () =
  List.iter
    (fun (b : Harness.bench) ->
      if Array.exists I.has_rtl b.chips then begin
        let start = b.now in
        let cap = 50_000 + (b.now / 2) in
        let quiet = max 5_000 (b.now / 8) in
        let last () = Array.fold_left (fun m e -> match e with (c, _) :: _ -> max m c | [] -> m) 0 b.edges in
        while Array.exists I.rtl_busy b.chips && b.now - start < cap do
          Harness.step b
        done;
        while b.now - last () < quiet && b.now - start < cap do
          Harness.step b
        done
      end)
    !Harness.benches

(* Run [f] as test [test] (case [case]) and write its trace to [dir]. The
   harness's check output is kept on stdout; an exception becomes the
   status. *)
let run ~dir ~test ?(case = 0) f =
  reset ();
  let before = !Harness.failures in
  let status = try f (); "ok" with ex -> "exception: " ^ Printexc.to_string ex in
  let status = if I.mode = "rtl" then (try settle (); status with ex -> status ^ "; settle: " ^ Printexc.to_string ex) else status in
  let failures = !Harness.failures - before in
  let file = Filename.concat dir (if case = 0 then test ^ ".json" else Printf.sprintf "%s.%04d.json" test case) in
  dump ~file ~test ~case ~status ~failures;
  reset ();
  (status, failures)
