(* The ISA interpreter's runs (barrel_check.ml) in the trace format
   (dsl/trace/trace.ml): untimed (stamped with their order), one Host event
   "isa" per effect the run logs outside the thread (OUT, PUSH, PCFG,
   PSTART, PABORT, SETT, ADDT, DRV, SFLG, WAIT, ON, OFF, a firing, FAIL,
   DONE), name = the op, value = its operands. It has no pins (it models
   no port timing), so it is compared with other ISA-level traces (the
   lowered against the emitted program, as barrel_check.compare does),
   not with the interpreter's. *)
module Trace = Jstrace.Trace

let of_log ~inst (log : string) =
  let tr = Trace.create ~timed:false () in
  List.iteri
    (fun k e ->
      if e <> "" then
        let i = ref 0 in
        while !i < String.length e && (match e.[!i] with 'a' .. 'z' -> true | _ -> false) do
          incr i
        done;
        let name = String.sub e 0 !i and value = String.sub e !i (String.length e - !i) in
        Trace.add tr (Host { t = k; op = "isa"; inst; name; value = (if value = "" then "-" else value) }))
    (String.split_on_char ';' log);
  tr

(* a run (Barrel_check.run) from [entry] with [seed], as a trace *)
let run ~crc_wide ~persist (la : Barrel_code.laid_a) ~inst entry seed =
  let why, log, _ = Barrel_check.run ~crc_wide ~persist la entry seed in
  let tr = of_log ~inst log in
  Trace.add tr (Host { t = List.length (Trace.events tr); op = "isa"; inst; name = "end"; value = String.map (fun c -> if c = ' ' then '_' else c) why });
  tr
