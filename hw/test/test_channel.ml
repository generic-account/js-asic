open! Base
open Hardcaml
module Channel = Js_asic.Channel

type step =
  ?clear:bool -> ?addr:int -> ?write:int -> ?push:int -> ?pop:bool -> ?take:bool
  -> ?commit:bool -> ?rewind:bool -> unit -> unit

module Test (Config : Channel.Config) = struct
  module F = Channel.Make (Config)
  module Sim = Cyclesim.With_interface (F.I) (F.O)

  let create () =
    let sim = Sim.create F.create in
    let i = Cyclesim.inputs sim in
    let o = Cyclesim.outputs sim in
    let step ?(clear = false) ?(addr = 0) ?write ?push ?(pop = false)
        ?(take = false) ?(commit = false) ?(rewind = false) () =
      i.clear := Bits.of_bool clear;
      i.bus.addr := Bits.of_int ~width:16 (Config.base + addr);
      i.bus.write := Bits.of_bool (Option.is_some write);
      i.bus.wdata := Bits.of_int ~width:8 (Option.value write ~default:0);
      i.bus.read := Bits.of_bool pop;
      i.push := Bits.of_bool (Option.is_some push);
      i.data_in := Bits.of_int ~width:F.entry_width (Option.value push ~default:0);
      i.take := Bits.of_bool take;
      i.commit := Bits.of_bool commit;
      i.rewind := Bits.of_bool rewind;
      Cyclesim.cycle sim
    in
    step ~clear:true ();
    step, o
  ;;
end

module Config = struct
  let entries = 256
  let width = 8
  let depth = 512
  let base = 0x300
  let direction = Channel.From_host
end

module Tx = Test (Config)
module Rx = Test (struct include Config let direction = Channel.To_host end)
module Tx36 = Test (struct include Config let width = 36 let depth = 85 end)
module Rx24 = Test (struct include Config let width = 24 let depth = 100 let direction = Channel.To_host end)

let n r = Bits.to_int !r

(* The host's strobes are >= 32 cycles apart. *)
let idle (step : step) k = for _ = 1 to k do step () done
let host_write (step : step) write = step ~write (); idle step 31

let%expect_test "abort, immediate replay, commit a prefix, append while reading" =
  let step, o = Tx.create () in
  let show () = Stdio.printf "%d/%d %02x %b\n" (n o.available) (n o.level) (n o.data_out) (n o.ready = 1) in
  List.iter [ 17; 34; 51 ] ~f:(host_write step);
  show ();
  step ~take:true ();
  show ();
  step ~take:true ();
  show ();
  step ~rewind:true ();
  show ();
  step ~take:true ~write:68 ();
  show ();
  step ~take:true ~commit:true ();
  show ();
  step ~rewind:true ();
  show ();
  step ~take:true ();
  show ();
  step ~take:true ();
  step ~commit:true ();
  show ();
  [%expect {|
    3/3 11 true
    2/3 22 true
    1/3 33 true
    3/3 11 true
    3/4 22 true
    2/2 33 true
    2/2 33 true
    1/2 44 true
    0/0 00 false
    |}]
;;

let%expect_test "Modbus: two ready pops (take + commit) back to back" =
  let step, o = Tx.create () in
  List.iter [ 0x07; 0x03; 0x99 ] ~f:(host_write step);
  let pop () =
    let b = n o.data_out in
    step ~take:true ~commit:true ();
    b
  in
  let a = pop () in
  let f = pop () in
  Stdio.printf "address %02x function %02x, then %02x ready %d\n" a f (n o.data_out) (n o.ready);
  [%expect {| address 07 function 03, then 99 ready 1 |}]
;;

let%expect_test "a byte written while the engine fetches waits in the queue, read from there" =
  let step, o = Tx.create () in
  List.iter [ 0x0a; 0x0b ] ~f:(host_write step);
  step ~take:true ~write:0x0c ();
  step ~take:true ();
  Stdio.printf "%02x ready %d\n" (n o.data_out) (n o.ready);
  step ~take:true ~commit:true ();
  step ();
  Stdio.printf "level %d ready %d\n" (n o.level) (n o.ready);
  [%expect {|
    0c ready 1
    level 0 ready 0
    |}]
;;

let%expect_test "36-bit words (3 entries, 5 bytes): atomic, ready k cycles after a take" =
  let step, o = Tx36.create () in
  let write_word w = List.iter (List.init 5 ~f:(fun b -> (w lsr (8 * b)) land 0xff)) ~f:(host_write step) in
  step ~write:0x44 ();
  Stdio.printf "after 1 byte: level %d room %d\n" (n o.level) (n o.room);
  idle step 31;
  List.iter [ 0x33; 0x22; 0x11 ] ~f:(host_write step);
  Stdio.printf "after 4 bytes: level %d\n" (n o.level);
  step ~write:0x9 ();
  Stdio.printf "after 5: level %d ready %d data %x\n" (n o.level) (n o.ready) (n o.data_out);
  idle step 31;
  write_word 0x876543210;
  write_word 0xabcdef012;
  let ready_after () =
    let t = ref 0 in
    while n o.ready = 0 do step (); Int.incr t done;
    !t
  in
  step ~take:true ();
  let t = ready_after () in
  Stdio.printf "take; ready %d cycles later: %x\n" (t + 1) (n o.data_out);
  step ~take:true ~commit:true ();
  let t = ready_after () in
  Stdio.printf "pop; ready %d cycles later: %x (available %d)\n" (t + 1) (n o.data_out) (n o.available);
  step ~take:true ();
  Stdio.printf "take: ready %d available %d\n" (n o.ready) (n o.available);
  step ~rewind:true ();
  Stdio.printf "rewind: ready %d %x\n" (n o.ready) (n o.data_out);
  [%expect {|
    after 1 byte: level 0 room 84
    after 4 bytes: level 0
    after 5: level 1 ready 1 data 911223344
    take; ready 3 cycles later: 876543210
    pop; ready 3 cycles later: abcdef012 (available 1)
    take: ready 0 available 0
    rewind: ready 1 abcdef012
    |}]
;;

let%expect_test "24-bit words To_host: the engine pushes an entry every cycle, the host reads bytes" =
  let step, o = Rx24.create () in
  (* 8 words of 2 entries: 16 busy cycles running *)
  for w = 0 to 7 do
    step ~push:(0x1000 * w + 0x111) ();
    step ~push:(0xa0 + w) ()
  done;
  step ();
  Stdio.printf "level %d room %d\n" (n o.level) (n o.room);
  let read () =
    step ~pop:true ();
    let b = n o.bus.rdata in
    idle step 31;
    b
  in
  for _ = 1 to 3 do
    for _ = 1 to 3 do Stdio.printf "%02x " (read ()) done;
    Stdio.printf "\n"
  done;
  Stdio.printf "level %d\n" (n o.level);
  [%expect {|
    level 8 room 92
    11 01 a0
    11 11 a1
    11 21 a2
    level 5
    |}]
;;

let%expect_test "breaking the contract: the engine busy every cycle while the host reads loses an entry" =
  let step, o = Rx.create () in
  for k = 0 to 63 do
    step ~push:k ~pop:(k % 8 = 7) ()
  done;
  step ~addr:5 ();
  Stdio.printf "status %d\n" (n o.bus.rdata);
  [%expect {| status 1 |}]
;;

(* Random runs that keep the contract, against a word model. *)
module Random_run (Config : Channel.Config) = struct
  include Test (Config)

  let k = F.k
  let bytes = F.bytes
  let width = Config.width

  (* the contract's engine side: [c] busy cycles left of the last take,
     [run] busy cycles running *)
  let run ~seed ~cycles =
    let step, o = create () in
    let rand = Random.State.make [| seed |] in
    let words = Queue.create () (* visible words, oldest first *) in
    let taken = ref 0 and errors = ref 0 and moved = ref 0 and misuse = ref 0 in
    let since_host = ref 32 and c = ref 0 and run = ref 0 in
    let partial = ref [] and pos = ref 0 and lost = ref false in
    let hb = ref 0 and preview = ref None in
    let tx = Poly.(Config.direction = Channel.From_host) in
    (* words as Bits: pieces of [w] bits, low first *)
    let value w ps = Bits.sel_bottom (Bits.concat_lsb (List.map ps ~f:(Bits.of_int ~width:w))) width in
    let byte_of v = Bits.(to_int (select (uresize v (8 * bytes)) ((8 * !hb) + 7) (8 * !hb))) in
    let check t what b =
      if not b
      then (
        if !errors < 3 then Stdio.printf "  cycle %d: %s\n" t what;
        Int.incr errors)
    in
    for t = 1 to cycles do
      let check = check t in
      let level = Queue.length words in
      let opened = !pos > 0 && not !lost in
      check "level" (n o.level = level);
      check "room" (n o.room = Config.depth - level - Bool.to_int opened);
      (match !preview with
       | Some b -> check (Printf.sprintf "rdata %x, not %x" (n o.bus.rdata) b) (n o.bus.rdata = b)
       | None -> ());
      if tx
      then (
        check "available" (n o.available = level - !taken);
        if n o.ready = 1 then check "data_out" (Bits.equal !(o.data_out) (Queue.get words !taken));
        if !c = 0 && level > !taken then check "ready" (n o.ready = 1));
      let host = !since_host >= 32 && Random.State.int rand 4 = 0 in
      (* engine *)
      let take, push =
        if tx
        then (
          let ok = !c = 0 && !run + k <= 16 in
          ok && Random.State.int rand 3 > 0, None)
        else (
          (* a word's first entry: mostly only with room (else misuse) *)
          let ok = !run < 16 && (!pos > 0 || n o.room > 0 || Random.State.int rand 50 = 0) in
          false, if ok && Random.State.int rand 3 > 0 then Some (Random.State.int rand 0x10000) else None)
      in
      let commit = tx && Random.State.int rand 5 = 0 in
      let rewind = tx && Random.State.int rand 9 = 0 in
      let byte = Random.State.int rand 256 in
      (* the model *)
      let level = Queue.length words in
      let completed = ref None in
      let write_piece piece last_piece =
        if !pos = 0 then (lost := Config.depth - level = 0; partial := []; if !lost then Int.incr misuse);
        if not !lost then partial := !partial @ [ piece ];
        if !pos = last_piece then (if not !lost then completed := Some !partial; pos := 0) else Int.incr pos
      in
      if tx && host then write_piece byte (bytes - 1);
      Option.iter push ~f:(fun e -> write_piece (e land ((1 lsl F.entry_width) - 1)) (k - 1));
      let took = take && !taken < level in
      if tx
      then (
        let after = !taken + Bool.to_int took in
        if rewind then taken := 0
        else if commit then (for _ = 1 to after do ignore (Queue.dequeue_exn words : Bits.t) done; moved := !moved + after; taken := 0)
        else taken := after);
      (* the host reads (To_host): the byte shows as rdata 1 cycle later *)
      let pop = (not tx) && host in
      if not tx
      then (
        preview := Some (if level > 0 then byte_of (Queue.peek_exn words) else 0);
        if pop && level > 0
        then if !hb = bytes - 1 then (ignore (Queue.dequeue_exn words : Bits.t); Int.incr moved; hb := 0) else Int.incr hb);
      Option.iter !completed ~f:(fun w -> Queue.enqueue words (value (if tx then 8 else F.entry_width) w));
      (* the contract's counters *)
      if host then since_host := 0 else Int.incr since_host;
      let busy = take || Option.is_some push || !c > 0 in
      if take then c := k - 1 else if !c > 0 then Int.decr c;
      run := if busy then !run + 1 else 0;
      step ~take ~commit ~rewind ?push ?write:(if tx && host then Some byte else None) ~pop ()
    done;
    Stdio.printf "%s width %3d depth %4d: %d words moved, %d misuse, %d mismatches\n"
      (if tx then "From_host" else "To_host  ") width Config.depth !moved !misuse !errors
  ;;
end

let%expect_test "random runs keeping the contract match a word model" =
  let module A = Random_run (struct include Config let entries = 4 let depth = 8 end) in
  A.run ~seed:1 ~cycles:40000;
  let module A = Random_run (struct include Config let entries = 4 let depth = 6 let direction = Channel.To_host end) in
  A.run ~seed:2 ~cycles:40000;
  let module A = Random_run (struct include Config let entries = 8 let width = 16 let depth = 8 end) in
  A.run ~seed:3 ~cycles:40000;
  let module A = Random_run (struct include Config let entries = 8 let width = 16 let depth = 7 let direction = Channel.To_host end) in
  A.run ~seed:4 ~cycles:40000;
  let module A = Random_run (struct include Config let entries = 8 let width = 24 let depth = 4 end) in
  A.run ~seed:5 ~cycles:40000;
  let module A = Random_run (struct include Config let entries = 8 let width = 28 let depth = 3 let direction = Channel.To_host end) in
  A.run ~seed:6 ~cycles:40000;
  let module A = Random_run (struct include Config let entries = 16 let width = 36 let depth = 5 end) in
  A.run ~seed:7 ~cycles:40000;
  let module A = Random_run (struct include Config let entries = 16 let width = 36 let depth = 5 let direction = Channel.To_host end) in
  A.run ~seed:8 ~cycles:40000;
  let module A = Random_run (struct include Config let entries = 16 let width = 99 let depth = 2 end) in
  A.run ~seed:9 ~cycles:40000;
  let module A = Random_run (struct include Config let entries = 16 let width = 99 let depth = 2 let direction = Channel.To_host end) in
  A.run ~seed:10 ~cycles:40000;
  [%expect {|
    From_host width   8 depth    8: 1119 words moved, 0 misuse, 0 mismatches
    To_host   width   8 depth    6: 1114 words moved, 503 misuse, 0 mismatches
    From_host width  16 depth    8: 555 words moved, 0 misuse, 0 mismatches
    To_host   width  16 depth    7: 555 words moved, 538 misuse, 0 mismatches
    From_host width  24 depth    4: 370 words moved, 0 misuse, 0 mismatches
    To_host   width  28 depth    3: 276 words moved, 509 misuse, 0 mismatches
    From_host width  36 depth    5: 223 words moved, 0 misuse, 0 mismatches
    To_host   width  36 depth    5: 222 words moved, 450 misuse, 0 mismatches
    From_host width  99 depth    2: 85 words moved, 0 misuse, 0 mismatches
    To_host   width  99 depth    2: 85 words moved, 438 misuse, 0 mismatches
    |}]
;;
