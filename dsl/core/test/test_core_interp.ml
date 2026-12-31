(* A smoke test of Core_interp on a hand-written core process: a UART
   transmitter (20 cycles a bit) fed by a host channel, and a receiver
   (start_on Fall) on a loopback wire; the bytes come back. *)
open Jscore
open Core
module CI = Core_interp
module B = Hardcaml.Bits

(* the instances' core version: the process of that name *)
let lookup1 (p : process) (ii : Protodsl.Ir.instance) = if ii.process.p_name = p.pr_name then Some p else None

let reg ?(w = 16) ?(kind = `Var) id name = { r_name = name; r_id = id; r_width = w; r_kind = kind }
let tx = { p_name = "tx"; p_id = 0 } and rx = { p_name = "rx"; p_id = 1 }
let cin = { c_name = "cin"; c_id = 0; to_host = false; depth = 4 }
let cout = { c_name = "cout"; c_id = 1; to_host = true; depth = 4 }
let r0 = reg 0 "r0" and r1 = reg 1 "r1"

let coder ?start_on idle =
  { timing = Rate { a = K 10; b = K 10; alt = None }; code = Linecoder.nrz; od = false; idle; msb = false; start_on; resync = None; hunt = false; read_from = None; until = None; lanes = []; follow = None }

let word ?(drive = false) ?(read = false) v n = Word { v; n = K n; drive; read; check = `No; rep = false; last = true; raw = false; alt = false }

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
  let lookup = lookup1 proc in
  let ci = CI.create ~lookup prog in
  (* two instances' transactions: one thread an instance, so run tx and rx in two placements *)
  ignore ci;
  (* t's rx on ui 1: a pin is one port user's (Core.Wiring.shared_port), and t's process has rx's port too *)
  let prog2 = { prog with instances = [ { (List.hd prog.instances) with i_name = "t"; pins = [ (ir_pin "tx" 0, Uo 0); (ir_pin "rx" 1, Ui 1) ] }; { (List.hd prog.instances) with i_name = "r"; pins = [ (ir_pin "tx" 0, Uo 1); (ir_pin "rx" 1, Ui 0) ] } ] } in
  let c = CI.create ~lookup prog2 in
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

(* the coder: a word sent under a code is its cells (Linecoder.encode),
   one cell a bit time (a + b = 10 cycles); then received back on a
   loopback under the same code (a = 5: mid cell) *)
let coded name (code : Linecoder.t) =
  let c0 = { (coder Low) with code; timing = Rate { a = K 5; b = K 5; alt = None } } in
  let p =
    {
      proc with
      pr_name = "core_coded";
      transactions =
        [
          { tr_name = "tx"; blocks = [ { name = "a"; body = [ Config (tx, c0); Put (tx, word ~drive:true (K 0xA5) 8, None); Put (tx, Seg { level = `Low; len = K 0 }, None); End None ] } ] };
          { tr_name = "rx"; blocks = [ { name = "a"; body = [ Config (rx, c0); Put (rx, word ~read:true (K 0) 8, None); Get (rx, r1, 8); Push (cout, R r1); End None ] } ] };
        ];
    }
  in
  let lookup = lookup1 p in
  let ir_pin name id = { Protodsl.Ir.pin_name = name; pin_id = id; kind = Protodsl.Ir.Output; min_gap = None } in
  let i n pins = { Protodsl.Ir.i_name = n; process = { p_name = "core_coded"; transactions = [] }; pins } in
  let prog = { Protodsl.Ir.prog_name = "coded"; instances = [ i "t" [ (ir_pin "tx" 0, Uo 0); (ir_pin "rx" 1, Ui 1) ]; i "r" [ (ir_pin "tx" 0, Uo 1); (ir_pin "rx" 1, Ui 0) ] ]; copies = [] } in
  let c = CI.create ~lookup prog in
  let lv = Array.make 400 false in
  for k = 0 to 399 do
    if k = 20 then (CI.start c "t" "tx"; CI.start c "r" "rx");
    let o = CI.outputs c in
    let w = Array.map (fun (x : CI.out) -> CI.resolve [ x ]) o in
    w.(0) <- w.(8);
    lv.(k) <- w.(8);
    ignore (CI.step c w)
  done;
  (* the first change after the start; cells every 10 cycles from the E_change *)
  let first = ref 0 in
  (try for k = 21 to 399 do if lv.(k) <> lv.(k - 1) && !first = 0 then (first := k; raise Exit) done with Exit -> ());
  let bits = List.init 8 (fun j -> (0xA5 lsr j) land 1 = 1) in
  let cells, _ = Linecoder.encode code bits in
  let want = Linecoder.levels cells in
  (* the item's E_change is at the start + 2 (pad + 1): cells from there *)
  let st = 21 + 2 + 1 in
  ignore !first;
  let got = List.mapi (fun j _ -> lv.(st + (10 * j) + 1)) want in
  let ok_tx = got = want in
  let back = CI.pop c "r" "cout" in
  let ok_rx = back = Some (B.of_int ~width:16 0xA5) in
  Printf.printf "coder %s: tx cells %s, rx %s %s\n" name (if ok_tx then "ok" else "DIFFER") (match back with Some v -> Printf.sprintf "%02x" (B.to_int v) | None -> "none")
    (if ok_tx && ok_rx then "PASS" else "FAIL");
  if not (ok_tx && ok_rx) then (
    Printf.printf "  want %s\n  got  %s\n" (String.concat "" (List.map (fun b -> if b then "1" else "0") want)) (String.concat "" (List.map (fun b -> if b then "1" else "0") got));
    exit 1)

let () = coded "nrz" Linecoder.nrz; coded "nrzi" Linecoder.nrzi; coded "manchester" Linecoder.manchester

(* until + the gated rule: a repeating 4-bit read word on pin d ends when
   entry 0 (pin en, plain) is high; a segment queued behind it (put while
   it runs) starts only at that end, 2 cycles after the ending read *)
let () =
  let d = { p_name = "d"; p_id = 0 } and en = { p_name = "en"; p_id = 1 } in
  let c = { k = 0; a = Spin en; b = None; lut = 0xAAAA; mode = Plain } in
  let cd = { (coder Released) with timing = Rate { a = K 2; b = K 2; alt = None }; until = Some c } in
  let rd = Word { v = K 0; n = K 4; drive = false; read = true; check = `No; rep = true; last = false; raw = false; alt = false } in
  let p =
    { proc with pr_name = "core_until"; pins = [ (d, `Io); (en, `In) ]; conds = [ c ];
      transactions = [ { tr_name = "go"; blocks = [ { name = "a"; body = [ Config (d, cd); Put (d, rd, None); Put (d, Seg { level = `High; len = K 0 }, None);
        Get (d, r1, 4); Push (cout, R r1); Get (d, r1, 4); Push (cout, R r1); Wait ([ (Taken d, None) ], None); End None ] } ] } ] }
  in
  let lookup = lookup1 p in
  let ir_pin name id = { Protodsl.Ir.pin_name = name; pin_id = id; kind = Protodsl.Ir.Inout; min_gap = None } in
  let prog = { Protodsl.Ir.prog_name = "until"; instances = [ { i_name = "u"; process = { p_name = "core_until"; transactions = [] }; pins = [ (ir_pin "d" 0, Uio 0); (ir_pin "en" 1, Ui 0) ] } ]; copies = [] } in
  let ci = CI.create ~lookup prog in
  CI.start ci "u" "go";
  let drive_at = ref (-1) and en_at = 100 in
  for k = 0 to 200 do
    let o = CI.outputs ci in
    if o.(16).enable && !drive_at < 0 then drive_at := k;
    let w = Array.map (fun (x : CI.out) -> CI.resolve [ x ]) o in
    w.(0) <- k >= en_at;
    w.(16) <- (if o.(16).enable then o.(16).value else k / 4 mod 2 = 0);
    ignore (CI.step ci w)
  done;
  let rs = List.filter_map (fun _ -> CI.pop ci "u" "cout") [ 1; 2; 3 ] in
  (* en on the pad at 100: pin_s 102, the entry's level 103, the ending read
     the first read from 103, the segment's E_change 2 later, the pad 1 later *)
  Printf.printf "until: %d results (%s), the segment drives from %d (en at %d) %s\n" (List.length rs)
    (String.concat " " (List.map (fun v -> Printf.sprintf "%x" (B.to_int v)) rs)) !drive_at en_at
    (if List.length rs = 2 && !drive_at > en_at + 3 && !drive_at <= en_at + 3 + 4 + 3 then "PASS" else "FAIL")
  ;
  (* the count of a word ended by until (core.ml): the last result's bits
     after the k-th are 1 0 0 ..., k in 1..3 for a 4-bit word *)
  match rs with
  | [ _; last ] ->
      let v = B.to_int last in
      let low = if v = 0 then -1 else (let rec go j = if (v lsr j) land 1 = 1 then j else go (j + 1) in go 0) in
      let k = 3 - low in
      Printf.printf "until count: %x, k = %d %s\n" v k (if low >= 0 && k >= 1 && k <= 3 then "PASS" else "FAIL");
      if not (low >= 0 && k >= 1 && k <= 3) then exit 1
  | _ -> exit 1

(* F8: a port holds 2 items and 1 result, uncoupled: a Put while a result
   is unread does not wait for the Get (coupled, this program would never
   end: its Get comes after that Put) *)
let () =
  let d = { p_name = "d"; p_id = 0 } in
  let cd = { (coder Released) with timing = Rate { a = K 2; b = K 2; alt = None } } in
  let rd = word ~read:true (K 0) 4 in
  let p =
    { proc with pr_name = "core_f8"; pins = [ (d, `In) ];
      transactions = [ { tr_name = "go"; blocks = [ { name = "a"; body = [ Config (d, cd); Put (d, rd, None); Wait ([ (Result d, None) ], None); Put (d, rd, None);
        Get (d, r1, 4); Push (cout, R r1); Get (d, r1, 4); Push (cout, R r1); End None ] } ] } ] }
  in
  let lookup = lookup1 p in
  let ir_pin name id = { Protodsl.Ir.pin_name = name; pin_id = id; kind = Protodsl.Ir.Input; min_gap = None } in
  let prog = { Protodsl.Ir.prog_name = "f8"; instances = [ { i_name = "u"; process = { p_name = "core_f8"; transactions = [] }; pins = [ (ir_pin "d" 0, Ui 0) ] } ]; copies = [] } in
  let ci = CI.create ~lookup prog in
  CI.start ci "u" "go";
  for k = 0 to 200 do
    let w = Array.map (fun (x : CI.out) -> CI.resolve [ x ]) (CI.outputs ci) in
    w.(0) <- k / 4 mod 2 = 0;
    ignore (CI.step ci w)
  done;
  let rs = List.filter_map (fun _ -> CI.pop ci "u" "cout") [ 1; 2; 3 ] in
  let ok = List.length rs = 2 && CI.status ci "u" = CI.Done in
  Printf.printf "f8: %d results, %s %s\n" (List.length rs) (if CI.status ci "u" = CI.Done then "done" else "not done") (if ok then "PASS" else "FAIL");
  if not ok then exit 1

(* lanes: a 16-bit word on 4 pins (4 cells of 4 bits, the top nibble
   first), read back on 4 other pins in lockstep *)
let () =
  let pn k = { p_name = Printf.sprintf "t%d" k; p_id = k } and qn k = { p_name = Printf.sprintf "r%d" k; p_id = 4 + k } in
  let lanes f = { (coder Low) with msb = true; timing = Rate { a = K 5; b = K 5; alt = None }; lanes = List.init 3 (fun k -> f (k + 1)) } in
  let p =
    { proc with pr_name = "core_lanes"; pins = List.init 4 (fun k -> (pn k, `Out)) @ List.init 4 (fun k -> (qn k, `In));
      transactions =
        [ { tr_name = "tx"; blocks = [ { name = "a"; body = [ Config (pn 0, lanes pn); Put (pn 0, word ~drive:true (K 0xA5C3) 16, None); Put (pn 0, Seg { level = `Low; len = K 0 }, None); End None ] } ] };
          { tr_name = "rx"; blocks = [ { name = "a"; body = [ Config (qn 0, { (lanes qn) with idle = Released }); Put (qn 0, word ~read:true (K 0) 16, None); Get (qn 0, r1, 16); Push (cout, R r1); End None ] } ] } ] }
  in
  let lookup = lookup1 p in
  let ip name id kind = { Protodsl.Ir.pin_name = name; pin_id = id; kind; min_gap = None } in
  let pins = List.init 4 (fun k -> (ip (Printf.sprintf "t%d" k) k Protodsl.Ir.Output, Protodsl.Ir.Uo k)) @ List.init 4 (fun k -> (ip (Printf.sprintf "r%d" k) (4 + k) Protodsl.Ir.Input, Protodsl.Ir.Ui k)) in
  let prog = { Protodsl.Ir.prog_name = "lanes"; instances = [ { i_name = "t"; process = { p_name = "core_lanes"; transactions = [] }; pins = List.map (fun (p, ph) -> (p, match ph with Protodsl.Ir.Ui k -> Protodsl.Ir.Ui (4 + k) | x -> x)) pins (* its rx lanes elsewhere: one port user a pin *) }; { i_name = "r"; process = { p_name = "core_lanes"; transactions = [] }; pins = List.map (fun (p, ph) -> (p, match ph with Protodsl.Ir.Uo k -> Protodsl.Ir.Uo (4 + k) | x -> x)) pins } ]; copies = [] } in
  let ci = CI.create ~lookup prog in
  for k = 0 to 200 do
    if k = 20 then (CI.start ci "t" "tx"; CI.start ci "r" "rx");
    let w = Array.map (fun (x : CI.out) -> CI.resolve [ x ]) (CI.outputs ci) in
    for j = 0 to 3 do w.(j) <- w.(8 + j) done;
    ignore (CI.step ci w)
  done;
  let back = CI.pop ci "r" "cout" in
  let ok = back = Some (B.of_int ~width:16 0xA5C3) in
  Printf.printf "lanes: sent a5c3, got %s %s\n" (match back with Some v -> Printf.sprintf "%04x" (B.to_int v) | None -> "none") (if ok then "PASS" else "FAIL");
  if not ok then exit 1

(* the host driver's byte packing (Host_bytes, owner decision c): the host
   pushes frames of packed bytes (odd and even lengths), the thread
   unpacks them (Lib.unpack_bytes) onto the UART line; the receiver above
   gets the bytes back *)
let () =
  let count = reg 2 "count" and wd = reg 3 "word" and byte = reg ~w:8 4 "byte" in
  let send = [ Set (r0, Op (Or, Op (Shl, R byte, K 1), K 0x200)); Put (tx, word ~drive:true (R r0) 10, None) ] in
  let p =
    { proc with pr_name = "core_packed"; regs = [ r0; r1; count; wd; byte ];
      transactions =
        { tr_name = "tx"; blocks = { name = "init"; body = [ Config (tx, coder High) ] } :: Lib.unpack_bytes ~name:"u" cin ~count ~word:wd ~byte send }
        :: List.tl proc.transactions }
  in
  let lookup = lookup1 p in
  let ir_pin name id = { Protodsl.Ir.pin_name = name; pin_id = id; kind = Protodsl.Ir.Output; min_gap = None } in
  let i n pins = { Protodsl.Ir.i_name = n; process = { p_name = "core_packed"; transactions = [] }; pins } in
  let prog = { Protodsl.Ir.prog_name = "packed"; instances = [ i "t" [ (ir_pin "tx" 0, Uo 0); (ir_pin "rx" 1, Ui 1) ]; i "r" [ (ir_pin "tx" 0, Uo 1); (ir_pin "rx" 1, Ui 0) ] ]; copies = [] } in
  let c = CI.create ~lookup prog in
  CI.start c "t" "tx";
  CI.start c "r" "rx";
  let frames = [ [ 0x48; 0x69; 0x21 ]; [ 0x00; 0xFF ] ] in
  let words = List.concat_map Jscore.Host_bytes.pack frames in
  let q = Queue.of_seq (List.to_seq words) in
  let got = ref [] in
  for _ = 1 to 1500 do
    (match Queue.peek_opt q with Some w when CI.push c "t" "cin" (B.of_int ~width:16 w) -> ignore (Queue.take q) | _ -> ());
    let w = Array.map (fun (x : CI.out) -> CI.resolve [ x ]) (CI.outputs c) in
    w.(0) <- w.(8);
    ignore (CI.step c w);
    match CI.pop c "r" "cout" with Some v -> got := B.to_int v :: !got | None -> ()
  done;
  let got = List.rev !got and want = List.concat frames in
  let back, left = Jscore.Host_bytes.unpack words in
  let ok = got = want && back = want && left = [] in
  Printf.printf "host bytes: %d words for %d bytes, got %s %s\n" (List.length words) (List.length want) (String.concat " " (List.map (Printf.sprintf "%02x") got)) (if ok then "PASS" else "FAIL");
  if not ok then exit 1

(* a wide Crc (C11): CRC-32 (lsb, the reflected register) over
   "123456789" through Core_eval (the barrel's op) is the check value
   0xCBF43926; a byte a step, and two bytes a step (n = 16) *)
let () =
  let module E = Jscore.Core_eval.Make (Hardcaml.Bits) in
  let spec = { width = 32; poly = 0x04C11DB7; lsb = true } in
  let k v = B.of_int ~width:16 (v land 0xFFFF) in
  let run step data =
    let lo, hi =
      List.fold_left (fun (lo, hi) (v, n) -> E.crc spec ~state:lo ~state1:(Some hi) (k v) n) (k 0xFFFF, k 0xFFFF) (step data)
    in
    (((B.to_int hi lsl 16) lor B.to_int lo) lxor 0xFFFFFFFF)
  in
  let data = List.init 9 (fun i -> Char.code "123456789".[i]) in
  let rec pairs = function a :: b :: t -> (a lor (b lsl 8), 16) :: pairs t | [ a ] -> [ (a, 8) ] | [] -> [] in
  let a = run (List.map (fun b -> (b, 8))) data and b = run pairs data in
  let ok = a = 0xCBF43926 && b = 0xCBF43926 in
  Printf.printf "wide crc: crc32 %08x, 16-bit steps %08x %s\n" a b (if ok then "PASS" else "FAIL");
  if not ok then exit 1
