(* A smoke test of Core_interp on a hand-written core process: a UART
   transmitter (20 cycles a bit) fed by a host channel, and a receiver
   (start_on Fall) on a loopback wire; the bytes come back. *)
open Jscore
open Core
module CI = Core_interp
module B = Hardcaml.Bits

let reg ?(w = 16) ?(kind = `Var) id name = { r_name = name; r_id = id; r_width = w; r_kind = kind }
let tx = { p_name = "tx"; p_id = 0 } and rx = { p_name = "rx"; p_id = 1 }
let cin = { c_name = "cin"; c_id = 0; to_host = false; depth = 4 }
let cout = { c_name = "cout"; c_id = 1; to_host = true; depth = 4 }
let r0 = reg 0 "r0" and r1 = reg 1 "r1"

let coder ?start_on idle =
  { timing = Rate { a = K 10; b = K 10 }; code = Linecoder.nrz; od = false; idle; msb = false; start_on; resync = None; hunt = false; read_from = None; until = None; lanes = [] }

let word ?(drive = false) ?(read = false) v n = Word { v; n = K n; drive; read; check = `No; rep = false; last = true; raw = false }

let proc =
  {
    pr_name = "core_uart";
    regs = [ r0; r1 ];
    chans = [ cin; cout ];
    pins = [ (tx, `Out); (rx, `In) ];
    conds = [];
    tables = [];
    transactions =
      [
        {
          tr_name = "tx";
          blocks =
            [
              { name = "init"; body = [ Config (tx, coder High) ] };
              { name = "loop"; body = [ Pop (cin, r0); Set (r0, Op (Or, Op (Shl, R r0, K 1), K 0x200)); Put (tx, word ~drive:true (R r0) 10, None); Goto "loop" ] };
            ];
        };
        {
          tr_name = "rx";
          blocks =
            [
              { name = "init"; body = [ Config (rx, coder ~start_on:Fall Released) ] };
              { name = "loop"; body = [ Put (rx, word ~read:true (K 0) 10, None); Get (rx, r1, 10); Push (cout, Ext (R r1, 1, 8)); Goto "loop" ] };
            ];
        };
      ];
  }

let () =
  let ir_pin name id = { Protodsl.Ir.pin_name = name; pin_id = id; kind = Protodsl.Ir.Output; min_gap = None } in
  let prog =
    {
      Protodsl.Ir.prog_name = "smoke";
      instances = [ { i_name = "u"; process = { p_name = "core_uart"; transactions = [] }; pins = [ (ir_pin "tx" 0, Uo 0); (ir_pin "rx" 1, Ui 0) ] } ];
      copies = [];
    }
  in
  CI.register proc;
  let ci = CI.create prog in
  (* two instances' transactions: one thread an instance, so run tx and rx in two placements *)
  ignore ci;
  let prog2 = { prog with instances = [ { (List.hd prog.instances) with i_name = "t" }; { (List.hd prog.instances) with i_name = "r"; pins = [ (ir_pin "tx" 0, Uo 1); (ir_pin "rx" 1, Ui 0) ] } ] } in
  let c = CI.create prog2 in
  CI.start c "t" "tx";
  CI.start c "r" "rx";
  let bytes = [ 0x55; 0xA3; 0x00; 0xFF ] in
  List.iter (fun b -> ignore (CI.push c "t" "cin" (B.of_int ~width:16 b))) bytes;
  let got = ref [] in
  let edges = ref 0 and last = ref true in
  for _ = 1 to 1200 do
    let o = CI.outputs c in
    let w = Array.map (fun (x : CI.out) -> CI.resolve [ x ]) o in
    w.(0) <- w.(8);
    (* ui0 = uo0 *)
    if w.(8) <> !last then (incr edges; last := w.(8));
    ignore (CI.step c w);
    match CI.pop c "r" "cout" with Some v -> got := B.to_int v :: !got | None -> ()
  done;
  let got = List.rev !got in
  Printf.printf "core_interp smoke: sent %s, got %s (%d tx edges) %s\n" (String.concat " " (List.map (Printf.sprintf "%02x") bytes))
    (String.concat " " (List.map (Printf.sprintf "%02x") got)) !edges (if got = bytes then "PASS" else "FAIL");
  if got <> bytes then exit 1
