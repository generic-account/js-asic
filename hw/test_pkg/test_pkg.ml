(* The barrel chip of the current package (CHIP_PKG, hw/pkg/pkg.ml) end
   to end in Cyclesim, over the SPI pins as a host drives them (with
   Bhost.host_gap after each byte): the package's thread count, the pin
   mux (or the fixed pin plan), the data SRAM (1P: the host's arbiter)
   under thread traffic, cycle-exact threads, and the channels. The
   expectations are the same for every package. *)
open! Base
open Hardcaml
module Chip = Js_asic.Bchip
module Sim = Cyclesim.With_interface (Chip.I) (Chip.O)
module Spi = Js_asic.Host_spi_model
module H = Js_asic.Bhost
module A = Js_asic.Bdecode.Asm
module B = Js_asic.Bisa
module Pkg = Chip_pkg.Pkg

let pkg = Pkg.current

type t =
  { sim : Sim.t
  ; i : Bits.t ref Chip.I.t
  ; o : Bits.t ref Chip.O.t
  ; mutable cycles : int
  ; mutable host_ui : int
  ; mutable ext_ui : int (* ui[4:0] *)
  ; mutable ext_uio : int (* uio_in *)
  ; mutable probe : unit -> unit
  ; d1 : (string -> bool) option (* 1P: the arbiter's named nodes (bchip.ml) *)
  ; mutable hit_due : int (* cycles left in which the host's SRAM read must hit *)
  ; rm : Js_asic.Reset_model.t (* the async reset, modelled *)
  }

let value x = Bits.to_int !x

(* The 1P contract at the chip (data1p.ml; the image's free slot entry,
   Bhost.host_gap), checked in every cycle of every test: no host word
   write while one is pending and not going now (it would replace it),
   and the host's SRAM read buffer holds its word (hit) in the cycles its
   SPI bit 7 is sampled (the host's, then the chip's synchronised rise).
   Read before the clock edge: this cycle's values. *)
exception Contract of string

let check_1p t =
  match t.d1 with
  | None -> ()
  | Some v ->
    if v "d1_h_wr" && v "d1_pend" && not (v "d1_service")
    then raise (Contract "1P: a host write replaces the pending one");
    if t.hit_due > 0
    then (
      t.hit_due <- t.hit_due - 1;
      if v "d1_sram_rd" && not (v "d1_hit")
      then raise (Contract "1P: the host's SRAM read misses at its sample"))
;;

let cycle t =
  t.i.uio_in := Bits.of_int ~width:8 t.ext_uio;
  t.i.ui_in := Bits.of_int ~width:8 (t.host_ui lor (t.ext_ui land 0x1f));
  Js_asic.Reset_model.cycle ~before_edge:(fun () -> check_1p t) t.rm t.sim ~rst_n:(value t.i.rst_n = 1);
  t.probe ();
  t.cycles <- t.cycles + 1
;;

(* a reset pulse on rst_n (Reset_model.pulse, through [cycle]: the pads
   as the test drives them); in reset every uio is released and uo is low *)
let reset t =
  let step v =
    t.i.rst_n := if v then Bits.vdd else Bits.gnd;
    let r = Js_asic.Reset_model.in_reset t.rm ~rst_n:v in
    cycle t;
    if r && (value t.o.uio_oe <> 0 || value t.o.uo_out <> 0)
    then failwith (Printf.sprintf "in reset: uio_oe %02x uo %02x (want 0 0)" (value t.o.uio_oe) (value t.o.uo_out))
  in
  step true;
  step false;
  step false;
  for _ = 1 to Js_asic.Reset_model.release_edges + Js_asic.Reset_model.free_after do
    step true
  done
;;

let create () =
  let sim = Sim.create ~config:Cyclesim.Config.trace_all Chip.create in
  let t =
    { sim
    ; i = Cyclesim.inputs sim
    ; o = Cyclesim.outputs ~clock_edge:Before sim
    ; cycles = 0
    ; host_ui = 0x80
    ; ext_ui = 0
    ; ext_uio = 0
    ; probe = (fun () -> ())
    ; d1 =
        (match Cyclesim.lookup_node_by_name sim "d1_hit" with
         | None -> None
         | Some _ ->
           Some
             (fun n ->
               let b =
                 match Cyclesim.lookup_node_by_name sim n with
                 | Some x -> Cyclesim.Node.to_bits x
                 | None -> Cyclesim.Reg.to_bits (Option.value_exn (Cyclesim.lookup_reg_by_name sim n))
               in
               Bits.to_int b = 1))
    ; hit_due = 0
    ; rm = Js_asic.Reset_model.create ()
    }
  in
  t.i.ui_in := Bits.of_int ~width:8 0x80;
  reset t;
  t.cycles <- 0;
  t
;;

let run t n =
  for _ = 1 to n do
    cycle t
  done
;;

let pins t ~cs ~sclk ~mosi =
  let b x k = if x then 1 lsl k else 0 in
  t.host_ui <- b (not cs) 7 lor b sclk 5 lor b mosi 6
;;

(* one SPI frame (Host_spi_model.wave: with Bhost.host_gap after each
   byte); the bytes read back *)
let transfer t bits =
  let byte = ref 0 in
  let n = ref 0 in
  let got = ref [] in
  Array.iter (Spi.wave bits) ~f:(fun (cs, sclk, mosi, sample) ->
    pins t ~cs ~sclk ~mosi;
    (* a read frame's data byte (after command, address, dummy): bit 7 is
       the preview, sampled now and at the chip's rise 2 cycles on *)
    if sample && List.hd_exn bits && !n >= 32 && !n % 8 = 0 then t.hit_due <- 3;
    cycle t;
    if sample
    then (
      byte := ((!byte lsl 1) lor (value t.o.uo_out lsr 7)) land 255;
      if !n >= 32 && !n % 8 = 7 then got := !byte :: !got;
      Int.incr n));
  List.rev !got
;;

let write t addr bytes = ignore (transfer t (Spi.write addr bytes) : int list)
let read t addr n = transfer t (Spi.read addr n)
let le16 x = [ x land 255; (x lsr 8) land 255 ]
let le32 x = le16 (x land 0xffff) @ le16 (x lsr 16)

let words16 bytes =
  let rec go = function
    | lo :: hi :: rest -> (lo lor (hi lsl 8)) :: go rest
    | _ -> []
  in
  go bytes
;;

let load t ~org items = write t (4 * org) (List.concat_map (A.assemble ~org items) ~f:le32)

let slots t entries =
  let nib e = if e < 0 then 0 else 8 lor e in
  let rec pairs = function
    | a :: b :: rest -> (nib a lor (nib b lsl 4)) :: pairs rest
    | _ -> []
  in
  write t H.slots_addr (pairs entries);
  write t H.commit_addr [ 1 ];
  run t 16
;;

let start t tid pc = write t (H.thread_addr tid) [ pc land 255; pc lsr 8 ]
let page t tid p = write t (H.page_addr tid) [ p ]
let status t tid = List.hd_exn (read t (H.thread_addr tid) 1)
let mem t w n = words16 (read t (H.data_base + (2 * w)) (2 * n))
let mem_write t w ws = write t (H.data_base + (2 * w)) (List.concat_map ws ~f:le16)
let chan t ch ~base ~size = write t (H.chan_addr ch) (le16 base @ le16 size)
let count t ch = List.hd_exn (words16 (read t (H.count_addr ch) 2))
let push t ch ws = write t (H.window ch) (List.concat_map ws ~f:le16)
let pop t ch n = words16 (read t (H.window ch) (2 * n))
let check what b = if not b then failwith ("test_pkg: " ^ what)

(* the pin of port p: with the mux, the host sets it (Bhost "pinmux":
   port p's input select, the pin's output select) *)
let map_port t ~port ~pin =
  if pkg.mux
  then (
    write t (H.mux_in_addr port) [ pin ];
    if pin < Pkg.drive_pins then write t (H.mux_out_addr pin) [ port + 1 ])
;;

(* the port the code names for [pin]: itself without the mux, else [p] *)
let port_for ~pin ~p = if pkg.mux then p else pin

(* Bhost 9: the read-only chip ID, the package and the interface
   versions, read over SPI as the host does before a load; a write does
   not change it (Bhost.check_id: compile/test/test_barrel) *)
let%expect_test "package: the chip ID" =
  let t = create () in
  let id () = read t H.id_addr (List.length H.chip_id) in
  check "ID = Bhost.chip_id" (List.equal Int.equal (id ()) H.chip_id);
  check "ID byte 0 = the package" (List.hd_exn (id ()) = Chip_pkg.Pkg.id pkg);
  write t H.id_addr [ 0xAA; 0xAA ];
  check "ID read-only" (List.equal Int.equal (id ()) H.chip_id);
  check "the byte after the ID reads 0" (List.hd_exn (read t (H.id_addr + List.length H.chip_id) 1) = 0);
  Stdio.printf "ok\n";
  [%expect {| ok |}]
;;

let%expect_test "package: threads beyond the package never run" =
  let t = create () in
  load t ~org:0 A.[ ldi 0 0x55; st 0 0; done_ ];
  for tid = 0 to 7 do
    page t tid (tid + 1);
    start t tid 0
  done;
  slots t (List.init 8 ~f:Fn.id);
  run t 64;
  slots t (List.init 8 ~f:(fun _ -> -1));
  let mask = (1 lsl pkg.threads) - 1 in
  let done_v = List.hd_exn (read t H.done_addr 1)
  and run_v = List.hd_exn (read t H.running_addr 1) in
  check "done vector" (done_v = mask);
  check "running vector" (run_v = 0);
  for tid = 0 to 7 do
    let s = status t tid in
    let w = List.hd_exn (mem t (16 * (tid + 1)) 1) in
    if tid < pkg.threads
    then check "a package thread ran" (s = 2 && w = 0x55)
    else check "no thread beyond the package" (s = 0 && w = 0)
  done;
  Stdio.printf "ok\n";
  [%expect {| ok |}]
;;

let%expect_test "package: ports on pins (the pin mux, or port p on pin p)" =
  let t = create () in
  (* reset: every port pin released *)
  run t 4;
  check "reset: uio released" (value t.o.uio_oe = 0);
  (* port 1 drives uio 5 high, then the same port uo 3; port 2 reads ui 2
     (RDP) and uio 6 (RDP) *)
  let pa = port_for ~pin:5 ~p:1 in
  map_port t ~port:1 ~pin:5;
  load t ~org:0 A.[ drv pa 1; done_ ];
  start t 0 0;
  slots t [ 0; -1; -1; -1; -1; -1; -1; -1 ];
  run t 32;
  check "uio 5 driven high" ((value t.o.uio_oe lsr 5) land 1 = 1 && (value t.o.uio_out lsr 5) land 1 = 1);
  check "no other uio driven" (value t.o.uio_oe land lnot (1 lsl 5) = 0);
  if pkg.mux
  then (
    (* move port 1 to uo 3: uio 5 released, uo 3 follows the port *)
    write t (H.mux_out_addr 5) [ 0 ];
    map_port t ~port:1 ~pin:11;
    run t 8;
    check "uio 5 released" ((value t.o.uio_oe lsr 5) land 1 = 0);
    check "uo 3 high" ((value t.o.uo_out lsr 3) land 1 = 1);
    check "readback in" (List.hd_exn (read t (H.mux_in_addr 1) 1) = 11);
    check "readback out" (List.hd_exn (read t (H.mux_out_addr 11) 1) = 2));
  let pb_ui = port_for ~pin:17 ~p:2 in
  let pb_uio = port_for ~pin:6 ~p:3 in
  map_port t ~port:2 ~pin:17;
  map_port t ~port:3 ~pin:6;
  if pkg.mux then write t (H.mux_out_addr 6) [ 0 ] (* port 3 only reads uio 6 *);
  load t ~org:0x10 A.[ rdp 0 pb_ui; rdp 1 pb_uio; st 0 0; st 1 1; done_ ];
  let rdp ~ui ~uio =
    t.ext_ui <- ui;
    t.ext_uio <- uio;
    run t 8;
    start t 0 0x10;
    run t 64;
    mem t 0 2
  in
  check "RDP ui2 low, uio6 high" (Poly.( = ) (rdp ~ui:0 ~uio:(1 lsl 6)) [ 0; 1 ]);
  check "RDP ui2 high, uio6 low" (Poly.( = ) (rdp ~ui:(1 lsl 2) ~uio:0) [ 1; 0 ]);
  Stdio.printf "ok\n";
  [%expect {| ok |}]
;;

(* two threads in a tight LD / ST loop over 7 slot entries (the 8th free:
   the image builder's rule for 1P packages), counting passes *)
let traffic ~host =
  let t = create () in
  let loop =
    A.[ label "l"; ld 1 0; addi 1 1 1; st 1 0; ld 2 1; st 2 2; b "l" ]
  in
  load t ~org:0 loop;
  page t 0 1;
  page t 1 2;
  start t 0 0;
  start t 1 0;
  slots t [ 0; 1; 0; 1; 0; 1; 0; -1 ];
  let c0 = t.cycles in
  let got = ref [] in
  if host
  then (
    let ws = List.init 24 ~f:(fun k -> (0x1234 * (k + 1)) land 0xffff) in
    mem_write t 0x200 ws;
    got := mem t 0x200 24;
    check "host words under traffic" (Poly.( = ) !got ws));
  run t (12000 - (t.cycles - c0));
  slots t (List.init 8 ~f:(fun _ -> -1));
  run t 32;
  mem t 16 1 @ mem t 32 1
;;

let%expect_test "package: the host's data SRAM access never delays a thread" =
  let quiet = traffic ~host:false
  and busy = traffic ~host:true in
  check "threads ran" (List.for_all quiet ~f:(fun c -> c > 100));
  check "same passes with and without the host" (Poly.( = ) quiet busy);
  Stdio.printf "ok\n";
  [%expect {| ok |}]
;;

let%expect_test "package: channels host to thread and back, the host reads a word a thread writes" =
  let t = create () in
  chan t 2 ~base:0x100 ~size:5;
  chan t 3 ~base:0x200 ~size:7;
  load t ~org:0x40 A.[ label "loop"; pop 0 2; addi 0 0 0x101; push 3 0; st 0 0; b "loop" ];
  page t 5 0x30;
  (* thread 5 when the package has it, else thread 0 *)
  let tid = if pkg.threads > 5 then 5 else 0 in
  if tid <> 5 then page t tid 0x30;
  slots t [ -1; -1; -1; tid; -1; -1; -1; -1 ];
  start t tid 0x40;
  let sent = List.init 12 ~f:(fun k -> (k * 0x1111) land 0xffff) in
  let got = ref [] in
  List.iter (List.chunks_of sent ~length:4) ~f:(fun ws ->
    push t 2 ws;
    run t 200;
    let n = count t 3 in
    got := !got @ pop t 3 n);
  check "ring round trip" (Poly.( = ) !got (List.map sent ~f:(fun x -> (x + 0x101) land 0xffff)));
  (* the thread's last word, as the host reads it (the buffer saw the ST) *)
  check "last word" (Poly.( = ) (mem t 0x300 1) [ (0xbbbb + 0x101) land 0xffff ]);
  Stdio.printf "ok\n";
  [%expect {| ok |}]
;;

(* ---- F2 line / R6' odr ---- *)
(* The package's port features: with the pin mux, port 1 (uio) has the
   line coding (stuff, nrzi, lend, pair) and every od port the registered
   oe (odr); without it (default: today's chip) no port has either. *)
let%expect_test "package tokens: line coding on port 1, odr on the od ports (mux packages); none without the mux" =
  let bad = ref [] in
  for p = 0 to Chip.ports - 1 do
    let f = Chip.port_feat p in
    let line = f.stuff || f.nrzi || f.lend || f.pair in
    let want_line = pkg.mux && p = 1 in
    if Bool.(line <> want_line) || (line && not (f.stuff && f.nrzi && f.lend && f.pair)) then bad := Printf.sprintf "port %d line" p :: !bad;
    if Bool.(f.odr <> (pkg.mux && f.od)) then bad := Printf.sprintf "port %d odr" p :: !bad
  done;
  Stdio.print_endline (if List.is_empty !bad then "ok" else String.concat ~sep:", " (List.rev !bad));
  [%expect {| ok |}]
;;
(* ---- end F2 / R6' ---- *)

(* The 1P checks (check_1p) catch a broken contract: threads blocked on
   an empty channel's POP hold the SRAM port (t_req) in every slot they
   have; four of them round the table fill every cycle. With a free slot
   table entry (the image builder's rule) the host's words go and its
   reads hit; with none, the second host word would replace the first
   (1P). The 2P chip has no arbiter: both keep. *)
let%expect_test "package: the 1P contract checks: a free slot entry keeps it, none breaks it" =
  let go ~free =
    let t = create () in
    chan t 1 ~base:0x100 ~size:4;
    load t ~org:0 A.[ label "l"; pop 1 1; b "l" ];
    for tid = 0 to 3 do
      page t tid (1 + tid);
      start t tid 0
    done;
    slots t (List.init 8 ~f:(fun k -> if free && k = 7 then -1 else k % 4));
    let ws = [ 0x1111; 0x2222; 0x3333 ] in
    match
      mem_write t 0x200 ws;
      mem t 0x200 3
    with
    | got -> if Poly.( = ) got ws then "kept" else "wrong data"
    | exception Contract m -> "caught: " ^ m
  in
  let free = go ~free:true
  and none = go ~free:false in
  let one_port = Poly.( = ) pkg.data_sram Pkg.One_port in
  check ("free entry: " ^ free) (String.equal free "kept");
  check
    ("no free entry: " ^ none)
    (if one_port && not (Pkg.has pkg "yield")
     then String.equal none "caught: 1P: a host write replaces the pending one"
     else
       (* r4-t1-host: with yield the blocked POPs leave the port: kept *)
       String.equal none "kept");
  Stdio.printf "ok\n";
  [%expect {| ok |}]
;;

(* r4-t1-host (F3 yield, R5 hsnap) *)

(* yield (1P with the token): all 8 slot entries taken, the host still
   gets the port in the cycles a blocked thread request leaves (thread 2
   POPs an empty channel: blocked, so it yields), and in the free cycles
   of a thread whose memory ops run at most 7 in a row (the image
   builder's [free_cycle]). The threads' passes are the same with and
   without the host (never delayed) *)
let yield_traffic ~host ~table =
  let t = create () in
  let loop = A.[ label "l"; ld 1 0; addi 1 1 1; st 1 0; ld 2 1; st 2 2; b "l" ] in
  (* 7 STs in a row (no bubble: ST reads its register early), a count, a branch *)
  let run7 = A.[ label "r"; st 1 0; st 1 1; st 1 2; st 1 3; st 1 4; st 1 5; st 1 6; addi 1 1 1; b "r" ] in
  load t ~org:0 loop;
  load t ~org:0x20 run7;
  load t ~org:0x40 A.[ label "w"; pop 0 4; b "w" ];
  chan t 4 ~base:0x380 ~size:4;
  page t 0 1;
  page t 1 2;
  page t 2 3;
  (match table with
   | `Blocked ->
     start t 0 0;
     start t 1 0;
     start t 2 0x40;
     slots t [ 0; 1; 0; 1; 0; 1; 0; 2 ]
   | `Run7 ->
     start t 0 0x20;
     slots t (List.init 8 ~f:(fun _ -> 0)));
  let c0 = t.cycles in
  if host
  then (
    let ws = List.init 24 ~f:(fun k -> (0x1357 * (k + 3)) land 0xffff) in
    mem_write t 0x200 ws;
    check "host words, every entry taken" (Poly.( = ) (mem t 0x200 24) ws);
    let w1 = [ 0xBEEF; 0x1234 ] in
    chan t 6 ~base:0x300 ~size:8;
    push t 6 w1;
    check "host push / count / pop, every entry taken" (count t 6 = 2 && Poly.( = ) (pop t 6 2) w1));
  run t (14000 - (t.cycles - c0));
  slots t (List.init 8 ~f:(fun _ -> -1));
  run t 32;
  mem t 16 1 @ mem t 32 1
;;

let%expect_test "package: yield, the host's data SRAM cycles with no slot entry empty" =
  if Pkg.has pkg "yield"
  then
    List.iter [ `Blocked; `Run7 ] ~f:(fun table ->
      let quiet = yield_traffic ~host:false ~table
      and busy = yield_traffic ~host:true ~table in
      check "threads ran" (List.hd_exn quiet > 100);
      check "same passes with and without the host" (Poly.( = ) quiet busy));
  Stdio.printf "ok\n";
  [%expect {| ok |}]
;;

(* hsnap: a thread counts a byte k and stores k * 0x0101 each pass, so
   the word's two bytes are always equal; the host's 2-byte reads of it (low byte, then
   high) see equal bytes: the high byte is the one of the low byte's
   cycle. Without the token most of them tear (B-hsnap; not
   checked) *)
let%expect_test "package: hsnap, a 16-bit host read is untorn" =
  let t = create () in
  load t ~org:0 A.[ ldi 1 0; label "l"; addi 1 1 1; andi 1 1 0xff; shli 3 1 8; alu B.OR 3 3 1; st 3 0; b "l" ];
  page t 0 1;
  start t 0 0;
  slots t [ 0; -1; -1; -1; -1; -1; -1; -1 ];
  let torn = ref 0 in
  for _ = 1 to 40 do
    match read t (H.data_base + (2 * 16)) 2 with
    | [ lo; hi ] -> if lo <> hi then Int.incr torn
    | _ -> failwith "test_pkg: read"
  done;
  if Pkg.has pkg "hsnap" then check "no torn read" (!torn = 0);
  Stdio.printf "ok\n";
  [%expect {| ok |}]
;;

(* /r4-t1-host *)

(* Bisa 6's channel tokens (package C), each checked when the package has
   it (else "ok" with nothing run): the take cursor (MARK, REWIND, COMMIT
   on channel 0), byte rings (the bytes bit), room thresholds (channel 2's
   flag, Bisa.src_thr 0) *)
let thread_on t =
  let tid = if pkg.threads > 5 then 5 else 0 in
  page t tid 0x30;
  slots t [ -1; -1; -1; tid; -1; -1; -1; -1 ];
  start t tid 0x40;
  tid
;;

let%expect_test "package: the take cursor: MARK, POPs, REWIND, POPs again, COMMIT" =
  if Pkg.has pkg "cursor"
  then (
    let t = create () in
    chan t 0 ~base:0x100 ~size:8;
    let ws = [ 0x1111; 0x2222; 0x3333; 0x4444; 0x5555 ] in
    push t 0 ws;
    load
      t
      ~org:0x40
      A.
        [ chk ~sub:B.Mark 0
        ; pop 0 0
        ; pop 1 0
        ; pop 2 0
        ; chk ~sub:B.Rewind 0
        ; pop 3 0
        ; pop 4 0
        ; chk 0 (* Z: empty in the take *)
        ; chk ~sub:B.Commit 0
        ; st 0 0
        ; st 1 1
        ; st 2 2
        ; st 3 3
        ; st 4 4
        ; done_
        ]
    ;
    let _tid = thread_on t in
    run t 300;
    check "popped, rewound, popped" (Poly.( = ) (mem t 0x300 5) [ 0x1111; 0x2222; 0x3333; 0x1111; 0x2222 ]);
    check "committed two" (count t 0 = 3);
    check "the rest" (Poly.( = ) (pop t 0 3) [ 0x3333; 0x4444; 0x5555 ]);
    check "empty" (count t 0 = 0);
    (* a take of a full ring: all popped, then REWIND gives it all back *)
    let t = create () in
    chan t 0 ~base:0x100 ~size:3;
    push t 0 [ 1; 2; 3 ];
    load
      t
      ~org:0x40
      A.[ chk ~sub:B.Mark 0; pop 0 0; pop 1 0; pop 2 0; pop ~nowait:true 3 0; chk ~sub:B.Rewind 0; pop 4 0; st 4 0; done_ ];
    let _tid = thread_on t in
    run t 300;
    check "full ring rewound" (Poly.( = ) (mem t 0x300 1) [ 1 ]);
    check "all back, one popped after" (count t 0 = 2));
  Stdio.printf "ok\n";
  [%expect {| ok |}]
;;

let%expect_test "package: byte rings: a byte an entry, host words unchanged, wrap" =
  if Pkg.has pkg "bytes"
  then (
    let t = create () in
    chan t 2 ~base:0x100 ~size:(2 lor 0x8000);
    chan t 3 ~base:0x200 ~size:(2 lor 0x8000);
    load t ~org:0x40 A.[ label "loop"; pop 0 2; addi 0 0 0x101; push 3 0; b "loop" ];
    push t 2 [ 0x11; 0x22; 0x33; 0x44 ];
    check "four bytes in two words" (count t 2 = 4 && Poly.( = ) (mem t 0x100 2) [ 0x2211; 0x4433 ]);
    let _tid = thread_on t in
    let sent = List.init 13 ~f:(fun k -> (k * 0x13) + 0x40) in
    let got = ref [] in
    run t 200;
    got := pop t 3 (count t 3);
    List.iter (List.chunks_of sent ~length:3) ~f:(fun ws ->
      push t 2 ws;
      run t 200;
      got := !got @ pop t 3 (count t 3));
    check
      "bytes round trip"
      (Poly.( = ) !got (List.map ([ 0x11; 0x22; 0x33; 0x44 ] @ sent) ~f:(fun x -> (x + 1) land 0xff))));
  Stdio.printf "ok\n";
  [%expect {| ok |}]
;;

let%expect_test "package: room thresholds: channel 2's flag is count < thr" =
  if Pkg.has pkg "thresh"
  then (
    let t = create () in
    chan t 2 ~base:0x100 ~size:8;
    write t Js_asic.Hostmap.chan_thr_base (le16 3);
    load t ~org:0x40 A.[ label "loop"; evt 0 (B.src_thr 0); st 0 0; b "loop" ];
    let _tid = thread_on t in
    let flag () =
      run t 50;
      List.hd_exn (mem t 0x300 1)
    in
    let f0 = flag () in
    push t 2 [ 1; 2 ];
    let f2 = flag () in
    push t 2 [ 3 ];
    let f3 = flag () in
    ignore (pop t 2 1 : int list);
    let f2' = flag () in
    check (Printf.sprintf "flags %d %d %d %d" f0 f2 f3 f2') (f0 = 1 && f2 = 1 && f3 = 0 && f2' = 1));
  Stdio.printf "ok\n";
  [%expect {| ok |}]
;;
