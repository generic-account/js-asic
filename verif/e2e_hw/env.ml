(* The chip miter's environment (verif/e2e_hw/README.md): the memory
   models that replace the SRAM macros, the boot replay, free and symbolic
   inputs, and the property lists. A scenario (scen.ml) builds one circuit
   [e2e] from these, the real chip (Bchip.create, simulation build) and its
   monitors / adversaries.

   Boot: the circuit has replay inputs b_rst_n, b_ui, b_uio and b_end. The
   generator records every input of a Cyclesim run of the same chip through
   the e2e harness's own setup (e2e/rtl.ml: load, boot program, params,
   pushes, first starts, go, up to the board's cycle 0) and writes it as a
   Yosys witness (replay.yw, b_end high in the last cycle); fold.ys replays
   it with [sim -r -w] so the end state becomes the initial state. After
   it [done_r] is 1 (its next state is done_r | b_end), the harness ties
   the b_* inputs, and every free input is live. *)
open! Base
open Hardcaml
open Signal
module Bc = Js_asic.Bchip

type ctx =
  { clock : Signal.t
  ; boot : Signal.t (* high while the replayed setup runs *)
  ; mutable asserts : (string * Signal.t) list
  ; mutable assumes : (string * Signal.t) list
  ; mutable covers : (string * Signal.t) list
  ; mutable inputs : (string * int * [ `Seq | `Const ]) list
  ; mutable strip : string list (* registers whose folded init is dropped (symbolic) *)
  }

(* [mutant]: the scenario's expected values corrupted (one bit): the
   assertions must fail (teeth). *)
let mutant = ref false
let mutate x = if !mutant then x ^: one (width x) else x

let new_ctx () =
  let clock = input "clock" 1 in
  let b_end = input "b_end" 1 in
  let done_r = wire 1 in
  done_r <== (reg (Reg_spec.create ~clock ()) (done_r |: b_end) -- "done_r");
  { clock; boot = ~:done_r; asserts = []; assumes = []; covers = []; inputs = []; strip = [] }
;;

let spec ctx = Reg_spec.create ~clock:ctx.clock ()

(* the environment's registers: cleared while booting *)
let espec ctx = Reg_spec.create ~clock:ctx.clock ~clear:ctx.boot ()
let assert_ ctx name s = ctx.asserts <- (name, ctx.boot |: s) :: ctx.asserts
let assume ctx name s = ctx.assumes <- (name, ctx.boot |: s) :: ctx.assumes
let cover ctx name s = ctx.covers <- (name, ~:(ctx.boot) &: s) :: ctx.covers

(* a free input (any value each cycle), 0 while booting *)
let free ctx name w =
  ctx.inputs <- ("i_" ^ name, w, `Seq) :: ctx.inputs;
  mux2 ctx.boot (zero w) (input ("i_" ^ name) w)
;;

(* a symbolic constant (anyconst) *)
let sym ctx name w =
  ctx.inputs <- ("c_" ^ name, w, `Const) :: ctx.inputs;
  mux2 ctx.boot (zero w) (input ("c_" ^ name) w)
;;

let counter ctx ~w inc = reg_fb (espec ctx) ~width:w ~f:(fun x -> mux2 inc (x +:. 1) x)

(* cycles since the end of the setup, saturating *)
let cycles ctx =
  reg_fb (espec ctx) ~width:12 ~f:(fun x -> mux2 (x ==:. 4095) x (x +:. 1)) -- "post_boot_cycle"
;;

(* ------------------------------------------------------------------ *)
(* Memory models (Bchip.mem_models) *)

(* The program SRAM as a ROM of [image]: registered read that holds when
   not read (the macro's and the Ram model's). Host writes (the load) are
   ignored; after the setup none may happen. *)
let prog_rom ?ctx image ~clock (a : Bc.port) =
  Option.iter ctx ~f:(fun ctx -> assert_ ctx "prog_not_written" ~:(a.wen));
  let n = Int.max 2 (Array.length image) in
  let bits = Int.ceil_log2 n in
  let aw = width a.addr in
  let words =
    List.init (1 lsl bits) ~f:(fun k ->
      of_int ~width:32 (if k < Array.length image then image.(k) else 0))
  in
  let in_rom = if bits >= aw then vdd else select a.addr (aw - 1) bits ==:. 0 in
  let v = mux2 in_rom (mux (sel_bottom a.addr bits) words) (zero 32) in
  reg (Reg_spec.create ~clock ()) ~enable:a.ren v -- "prog_dout"
;;

(* The data SRAM (2 ports). The words in [tracked] are registers (exact,
   read before write, registered read that holds when not read: the Ram
   model's). A read of any other word gives a free value; port A (the
   threads) is asserted never to read one after the setup, so the threads
   see exact memory. Asserted too: the two ports never write one word in
   one cycle. A same-cycle read of the word the other port writes gives
   the old word (read before write), as Bchip's Ram model. *)
type mem_obs =
  { mutable a : Bc.port option
  ; mutable b : Bc.port option
  ; mutable cells : (int * Signal.t) list
  }

let data_model ctx ~tracked ~sym_init obs ~clock (a : Bc.port) (b : Bc.port) =
  let spec = Reg_spec.create ~clock () in
  let cells =
    List.map tracked ~f:(fun adr ->
      let w = wire 16 in
      let wa = a.wen &: (a.addr ==:. adr)
      and wb = b.wen &: (b.addr ==:. adr) in
      let nm = Printf.sprintf "mem_w%d" adr in
      w <== (reg spec (mux2 wb b.din (mux2 wa a.din w)) -- nm);
      if sym_init adr then ctx.strip <- nm :: ctx.strip;
      adr, w)
  in
  let hit (p : Bc.port) = List.fold tracked ~init:gnd ~f:(fun acc adr -> acc |: (p.addr ==:. adr)) in
  let ja = free ctx "junk_a" 16
  and jb = free ctx "junk_b" 16 in
  let read (p : Bc.port) junk =
    let v = List.fold cells ~init:junk ~f:(fun acc (adr, w) -> mux2 (p.addr ==:. adr) w acc) in
    reg spec ~enable:p.ren v
  in
  assert_ ctx "mem_a_reads_tracked" ~:(a.ren &: ~:(hit a));
  ignore (a.addr -- "obs_mem_a_addr" : Signal.t);
  ignore (a.ren -- "obs_mem_a_acc" : Signal.t);
  assert_ ctx "mem_no_dual_write" ~:(a.wen &: b.wen &: (a.addr ==: b.addr));
  obs.a <- Some a;
  obs.b <- Some b;
  obs.cells <- cells;
  read a ja, read b jb
;;

let cell (obs : mem_obs) adr = List.Assoc.find_exn obs.cells adr ~equal:Int.equal

(* ------------------------------------------------------------------ *)
(* The circuit and its harness *)

type built =
  { circuit : Circuit.t
  ; ctx : ctx
  ; regs : (string * string list) list (* every register: its Verilog name fr_<uid>, its own names *)
  }

let output_props ctx =
  let o kind l = List.rev_map l ~f:(fun (n, s) -> output (kind ^ "_" ^ n) s) in
  o "a" ctx.asserts @ o "u" ctx.assumes @ o "k" ctx.covers
;;

(* every register gets the unique name fr_<uid> (its names kept in
   [regs]), so the Cyclesim fold (gen.ml) and the Verilog agree on it *)
let finish ctx =
  let outs = output_props ctx in
  let regs = ref [] in
  Signal_graph.iter (Signal_graph.create outs) ~f:(fun s ->
    if Signal.Type.is_reg s
    then (
      let n = "fr_" ^ Int.to_string (Signal.Type.Uid.to_int (Signal.uid s)) in
      regs := (n, Signal.names s) :: !regs;
      Signal.set_names s [ n ]));
  { circuit = Circuit.create_exn ~name:"e2e" outs; ctx; regs = List.rev !regs }
;;

(* the Verilog names of the registers to leave symbolic *)
let strip_regs (b : built) =
  List.filter_map b.regs ~f:(fun (n, own) ->
    if List.exists own ~f:(List.mem b.ctx.strip ~equal:String.equal) then Some n else None)
;;

let present (b : built) = List.concat_map (Circuit.inputs b.circuit) ~f:Signal.names

let live_inputs (b : built) =
  let p = present b in
  List.filter (List.rev b.ctx.inputs) ~f:(fun (n, _, _) -> List.mem p n ~equal:String.equal)
;;

(* The proof top: the folded e2e with its replay inputs tied, free inputs
   anyseq, symbolic ones anyconst, the assumes and asserts. *)
let harness ~name (b : built) =
  let ctx = b.ctx in
  let p = present b in
  let ins = live_inputs b in
  let decl (n, w, k) =
    let range = if w = 1 then "" else Printf.sprintf "[%d:0] " (w - 1) in
    match k with
    | `Seq -> Printf.sprintf "  (* anyseq *) reg %s%s;" range n
    | `Const -> Printf.sprintf "  (* anyconst *) reg %s%s;" range n
  in
  let props = List.rev_map ctx.asserts ~f:(fun (n, _) -> "a_" ^ n)
  and asm = List.rev_map ctx.assumes ~f:(fun (n, _) -> "u_" ^ n)
  and cov = List.rev_map ctx.covers ~f:(fun (n, _) -> "k_" ^ n) in
  let ties =
    List.filter_map
      [ "b_end", "1'b1"; "b_rst_n", "1'b1"; "b_ui", "8'h80"; "b_uio", "8'h00" ]
      ~f:(fun (n, v) -> if List.mem p n ~equal:String.equal then Some (Printf.sprintf "    .%s(%s)" n v) else None)
  in
  let wires = List.map (props @ asm @ cov) ~f:(fun n -> Printf.sprintf "  wire %s;" n) in
  let conns =
    ("    .clock(clock)" :: ties)
    @ List.map ins ~f:(fun (n, _, _) -> Printf.sprintf "    .%s(%s)" n n)
    @ List.map (props @ asm @ cov) ~f:(fun n -> Printf.sprintf "    .%s(%s)" n n)
  in
  String.concat
    ~sep:"\n"
    (List.concat
       [ [ "// Generated by verif/e2e_hw/gen.ml: do not edit."
         ; Printf.sprintf "// Chip miter %s." name
         ; "module harness (input wire clock);"
         ]
       ; List.map ins ~f:decl
       ; wires
       ; [ "  e2e dut ("; String.concat ~sep:",\n" conns; "  );"; "  always @* begin" ]
       ; List.map asm ~f:(fun n -> Printf.sprintf "    assume (%s);" n)
       ; List.map props ~f:(fun n -> Printf.sprintf "    chk_%s: assert (%s);" n n)
       ; List.map cov ~f:(fun n -> Printf.sprintf "    cov_%s: cover (%s);" n n)
       ; [ "  end"; "endmodule"; "" ]
       ])
;;

(* The replay witness: one step per recorded cycle (rst_n, ui, uio), b_end
   high in the last, and a final step (yosys sim clocks n - 1 edges for n
   steps). Signal order: b_rst_n, b_ui, b_uio, b_end; in a step's bit
   string the first signal is rightmost, each MSB first. *)
let witness (rec_ : (int * int * int) list) =
  let bin w v = String.init w ~f:(fun k -> if (v lsr (w - 1 - k)) land 1 = 1 then '1' else '0') in
  let n = List.length rec_ in
  let step k (r, ui, uio) =
    Printf.sprintf "{\"bits\": \"%s%s%s%s\"}" (bin 1 (if k = n - 1 then 1 else 0)) (bin 8 uio) (bin 8 ui) (bin 1 r)
  in
  let steps = List.mapi rec_ ~f:step @ [ step n (1, 0x80, 0) ] in
  let sg n w = Printf.sprintf "{\"path\": [\"\\\\%s\"], \"offset\": 0, \"width\": %d, \"init_only\": false}" n w in
  Printf.sprintf
    "{\"format\": \"Yosys Witness Trace\", \"clocks\": [{\"path\": [\"\\\\clock\"], \"edge\": \"posedge\", \"offset\": 0}], \"signals\": [%s], \"steps\": [\n%s\n]}\n"
    (String.concat ~sep:", " [ sg "b_rst_n" 1; sg "b_ui" 8; sg "b_uio" 8; sg "b_end" 1 ])
    (String.concat ~sep:",\n" steps)
;;

(* ------------------------------------------------------------------ *)
(* The host after the setup: one SPI write frame (hw/src/host_spi_model.ml,
   e2e/rtl.ml's waveform: cs low 2 cycles, each bit 2 cycles with sclk low
   then 2 high, cs low 2 more, then high), to [addr], its data bytes
   [data] (signals: symbolic), starting at any cycle the free input
   [<name>_go] picks (the host's timing). Returns (cs_n, sclk, mosi,
   started, finished). *)
let host_write ctx ~name ~addr (data : Signal.t list) =
  let s = espec ctx in
  let hdr = Js_asic.Host_spi_model.write addr [] in
  let bits = List.map hdr ~f:(fun b -> if b then vdd else gnd) @ List.concat_map data ~f:(fun d -> List.rev (bits_lsb d)) in
  let nb = List.length bits in
  (* per cycle: (cs, sclk, bit index or -1) *)
  let wave =
    List.init 2 ~f:(fun _ -> true, false, -1)
    @ List.concat (List.init nb ~f:(fun k -> [ true, false, k; true, false, k; true, true, k; true, true, k ]))
    @ List.init 2 ~f:(fun _ -> true, false, -1)
    @ List.init 3 ~f:(fun _ -> false, false, -1)
  in
  let n = List.length wave in
  let w = Int.ceil_log2 (n + 2) in
  let go = free ctx (name ^ "_go") 1 in
  let idx = wire w in
  (* idx 0: waiting; 1..n: in the frame; n + 1: done *)
  let started = (idx ==:. 0) &: go in
  idx <== reg s (mux2 started (one w) (mux2 ((idx ==:. 0) |: (idx ==:. n + 1)) idx (idx +:. 1)));
  let at f = List.mapi wave ~f:(fun k x -> idx ==:. k + 1, f x) in
  let any l = List.fold l ~init:gnd ~f:(fun acc (c, b) -> if b then acc |: c else acc) in
  let cs = any (at (fun (c, _, _) -> c))
  and sclk = any (at (fun (_, k, _) -> k)) in
  let mosi =
    List.foldi wave ~init:gnd ~f:(fun k acc (_, _, b) -> if b < 0 then acc else acc |: ((idx ==:. k + 1) &: List.nth_exn bits b))
  in
  ~:cs, sclk, mosi, started, idx ==:. n
;;
