(* Throwaway measurement prototype: a barrel (round-robin multithreaded)
   core plus timed serializing pin ports, for area / timing on IHP CMOS5L.

   Core: N threads (power of 2, >= 4), one issue per cycle, thread
   [cycle mod N] issues. Four stages:
     S0 fetch     pc[tid] -> program SRAM (1P, registered output)
     S1 decode    instruction word, RF read (2 ports, async mux)
     S2 execute   ALU / CRC / port read / branch + wait condition
     S3 writeback RF write (1 port), flags, pc[tid] <- next pc, port writes
   With N >= 4 a thread's next instruction fetches after its previous one
   wrote pc, RF and flags: no forwarding, no interlocks.

   Instruction word (32 bits):
     [31:28] op  [27:24] rd/cond  [23:20] rs1  [19:16] rs2/fn  [15:0] imm
   ops:
     0 ALU   rd = alu(imm[15:12], rs1, rs2)     flags (Z C N) set
     1 ALUI  rd = alu(rs2 field, rs1, imm)      (fn 9 = mov: load immediate)
     2 BR    if cond(rd field, flags) pc = imm[8:0]
             cond 0 always, 1 Z, 2 NZ, 3 C, 4 NC, 5 N, 6 NN, else never
     3 PWR   port[imm[2:0]].reg[imm[5:4]] = rs1   (0 data, 1 T, 2 period, 3 cfg)
     4 PRD   rd = imm[5:4]=0 ? port[imm[2:0]].data (clears in-ready)
                             : ready bits of all ports
     5 WAIT  imm[15]=0: until port[imm[2:0]] ready
             imm[15]=1: until time - rs1 >= 0 (signed)
             not satisfied: pc stays, the slot is a bubble
     6 TIME  rd = time base
     7 CRC   fn (rs2 field): 0 step 8 bits of rs1[7:0]; 1/2 poly lo/hi = rs1;
             3/4 state lo/hi = rs1; 5/6 rd = state lo/hi.
             One CRC unit, shared by the threads; reflected (LSB first),
             so any width up to 32 needs no width setting.
   ALU fn: 0 add, 1 sub, 2 and, 3 or, 4 xor, 5 shl, 6 shr, 7 sar,
           8 cmp (sub, no write), 9 mov b.

   Port (timed serializer), registers: data (16-bit shift register),
   T (next event time), period, cfg:
     cfg[0] enable  [1] input  [2] Manchester  [3] external clock pin
     cfg[7:4] bits per word - 1
   Event: time == T (then T += period), or a rising edge of the external
   clock pin (synchronised). Output: each event puts the next bit on the
   pin (Manchester: two events per bit, ~b then b). Input: each event
   (Manchester: the second half) samples the pin into the top of the shift
   register. ready: output - shift register empty (write the next word);
   input - a word complete (cleared by PRD).

   Storage of the RF: Flops (enabled flops) or Latches (dlhrq per bit, one
   lgcp clock gate per word, write data flopped once: hw/src/storage.ml).
   Only Flops and Sim simulate. *)
open! Base
open Hardcaml
open Signal

type storage =
  | Flops
  | Latches

type target =
  | Sim
  | Silicon

let target = ref Sim
let lib = ref "sg13cmos5l"

let cell name inputs out =
  Map.find_exn (Instantiation.create () ~name:(!lib ^ "_" ^ name) ~inputs ~outputs:[ out, 1 ]) out
;;

let reg_r ~clock ~reset ?(init = 0) ?enable d =
  reg (Reg_spec.override (Reg_spec.create ~clock ~reset ()) ~reset_to:(of_int ~width:(width d) init)) ?enable d
;;

(* [reset_all]: every flop / latch, RF included, gets the reset (else the
   unreset ones each tie RESET_B high: a tie cell per flop after PnR) *)
let reset_all = ref false

let reg_n ~clock ?reset ?enable d =
  match reset with
  | Some reset when !reset_all -> reg_r ~clock ~reset ?enable d
  | _ -> reg (Reg_spec.create ~clock ()) ?enable d
;;

type port_o =
  { data : t
  ; ready : t
  ; pin_out : t
  ; pin_oe : t
  }

type core_o =
  { time : t
  ; pw_en : t
  ; pw_port : t
  ; pw_sel : t
  ; pw_data : t
  ; pr_clr : t
  ; pr_port : t
  ; issue_tid : t
  ; wb_en : t
  ; wb_tid : t
  ; wb_rd : t
  ; wb_data : t
  }

(* -------------------------------------------------------------------- *)

module Port = struct
  let create ~clock ~reset ~time ~we ~sel ~wdata ~rd_clr ~pin_in ~clk_in =
    let r ?init ?enable d = reg_r ~clock ~reset ?init ?enable d in
    let wr k = we &: (sel ==:. k) in
    let cfg = r ~enable:(wr 3) (select wdata 7 0) in
    let enable = bit cfg 0
    and dir_in = bit cfg 1
    and manch = bit cfg 2
    and extclk = bit cfg 3 in
    let count_of c = uresize (select c 7 4) 5 +:. 1 in
    let count = count_of cfg in
    let period = r ~enable:(wr 2) wdata in
    let sync x = r (r x) in
    let pin_s = sync pin_in in
    let clk_s = sync clk_in in
    let rise = clk_s &: ~:(r clk_s) in
    let t = wire 16 in
    let event = enable &: mux2 extclk rise (time ==: t) in
    t <== r (mux2 (wr 1) wdata (mux2 (event &: ~:extclk) (t +: period) t));
    let bitcnt = wire 5
    and half = wire 1
    and sr = wire 16
    and full = wire 1
    and pin = wire 1 in
    let busy = dir_in |: (bitcnt <>:. 0) in
    let active = event &: busy in
    let take = active &: (~:manch |: half) in
    let last = bitcnt ==:. 1 in
    bitcnt
    <== r
          (mux2
             (wr 3)
             (mux2 (bit wdata 1) (count_of wdata) (zero 5))
             (mux2 (wr 0) count (mux2 take (mux2 (last &: dir_in) count (bitcnt -:. 1)) bitcnt)));
    half <== r (mux2 (wr 3) gnd (mux2 (active &: manch) ~:half half));
    sr <== r (mux2 (wr 0) wdata (mux2 take ((pin_s &: dir_in) @: select sr 15 1) sr));
    full <== r (mux2 (take &: dir_in &: last) vdd (mux2 (rd_clr |: wr 3) gnd full));
    pin <== r (mux2 (active &: ~:dir_in) (lsb sr ^: (manch &: ~:half)) pin);
    { data = sr; ready = mux2 dir_in full (bitcnt ==:. 0); pin_out = pin; pin_oe = enable &: ~:dir_in }
  ;;
end

(* -------------------------------------------------------------------- *)

let op_alu = 0
let op_alui = 1
let op_br = 2
let op_pwr = 3
let op_prd = 4
let op_wait = 5
let op_time = 6
let op_crc = 7

let alu fn a b =
  let a17 = uresize a 17
  and b17 = uresize b 17 in
  let sum = a17 +: b17
  and diff = a17 -: b17 in
  let sh = select b 3 0 in
  let lo x = select x 15 0 in
  let res =
    mux
      fn
      [ lo sum
      ; lo diff
      ; a &: b
      ; a |: b
      ; a ^: b
      ; log_shift sll a sh
      ; log_shift srl a sh
      ; log_shift sra a sh
      ; lo diff
      ; b
      ]
  in
  let carry = mux2 (fn ==:. 0) (msb sum) (msb diff) in
  (* flags: bit0 Z, bit1 C, bit2 N *)
  res, msb res @: carry @: (res ==:. 0)
;;

(* 8 steps of a reflected CRC; poly reflected, right-aligned *)
let crc_step crc poly byte =
  let c = ref (crc ^: uresize byte 32) in
  for _ = 1 to 8 do
    let s = srl !c 1 in
    c := mux2 (lsb !c) (s ^: poly) s
  done;
  !c
;;

let regfile ~storage ~clock ~reset ~words ~we ~waddr ~wdata ~raddrs =
  let data = match storage with Flops -> wdata | Latches -> reg_n ~clock ~reset wdata in
  let reset_b = if !reset_all then ~:reset else vdd in
  let ws =
    List.init words ~f:(fun i ->
      let en = we &: (waddr ==:. i) in
      match storage with
      | Flops -> reg_n ~clock ~reset ~enable:en data -- Printf.sprintf "rf%d" i
      | Latches ->
        let g = cell "lgcp_1" [ "CLK", clock; "GATE", en ] "GCLK" in
        concat_lsb (List.map (bits_lsb data) ~f:(fun d -> cell "dlhrq_1" [ "D", d; "GATE", g; "RESET_B", reset_b ] "Q")))
  in
  List.map raddrs ~f:(fun a -> mux a ws)
;;

(* 512 x 32 program SRAM, registered read *)
let progmem ~clock ~addr ~we ~wdata =
  match !target with
  | Sim ->
    ram_rbw
      512
      ~write_port:{ Write_port.write_clock = clock; write_address = addr; write_data = wdata; write_enable = we }
      ~read_port:{ Read_port.read_clock = clock; read_address = addr; read_enable = vdd }
  | Silicon ->
    Instantiation.create
      ()
      ~name:"RM_IHPSG13_1P_512x32_c2_bm_bist"
      ~instance:"prog_sram"
      ~inputs:
        [ "A_CLK", clock
        ; "A_MEN", vdd
        ; "A_WEN", we
        ; "A_REN", ~:we
        ; "A_ADDR", addr
        ; "A_DIN", wdata
        ; "A_DLY", vdd
        ; "A_BM", ones 32
        ; "A_BIST_CLK", gnd
        ; "A_BIST_EN", gnd
        ; "A_BIST_MEN", gnd
        ; "A_BIST_WEN", gnd
        ; "A_BIST_REN", gnd
        ; "A_BIST_ADDR", zero 9
        ; "A_BIST_DIN", zero 32
        ; "A_BIST_BM", zero 32
        ]
      ~outputs:[ "A_DOUT", 32 ]
    |> fun m -> Map.find_exn m "A_DOUT"
;;

module Core = struct
  let create ~threads ~storage ~clock ~reset ~run ~prog_we ~prog_addr ~prog_data ~port_data ~port_ready =
    let tb = Int.ceil_log2 threads in
    assert (threads = 1 lsl tb && threads >= 4);
    let r ?init ?enable d = reg_r ~clock ~reset ?init ?enable d in
    let p ?(n = "") d =
      let q = reg_n ~clock ~reset d in
      if String.is_empty n then q else q -- n
    in
    let time = reg_fb (Reg_spec.create ~clock ~reset ()) ~width:16 ~f:(fun x -> x +:. 1) -- "tbase_r" in
    (* S3 feedback *)
    let v3 = wire 1
    and tid3 = wire tb
    and npc3 = wire 9
    and wb3 = wire 1
    and rd3 = wire 4
    and res3 = wire 16
    and fwe3 = wire 1
    and fl3 = wire 3 in
    let mine i = v3 &: (tid3 ==:. i) in
    let pcs = List.init threads ~f:(fun i -> r ~init:i ~enable:(mine i) npc3 -- Printf.sprintf "pc%d" i) in
    let flags = List.init threads ~f:(fun i -> r ~enable:(mine i &: fwe3) fl3 -- Printf.sprintf "flags%d" i) in
    (* S0 *)
    let go = run &: ~:prog_we in
    let tid0 = reg_fb (Reg_spec.create ~clock ~reset ()) ~enable:go ~width:tb ~f:(fun x -> x +:. 1) -- "tid0" in
    let pc0 = mux tid0 pcs in
    let instr = progmem ~clock ~addr:(mux2 prog_we prog_addr pc0) ~we:prog_we ~wdata:prog_data in
    (* S1 *)
    let v1 = r go
    and tid1 = p ~n:"tid1" tid0
    and pc1 = p ~n:"pc1" pc0 in
    let f hi lo = select instr hi lo in
    let a1, b1 =
      match
        regfile
          ~storage
          ~clock
          ~reset
          ~words:(threads * 16)
          ~we:(v3 &: wb3)
          ~waddr:(tid3 @: rd3)
          ~wdata:res3
          ~raddrs:[ tid1 @: f 23 20; tid1 @: f 19 16 ]
      with
      | [ a; b ] -> a, b
      | _ -> assert false
    in
    (* S2 *)
    let v2 = r v1
    and tid2 = p ~n:"tid2" tid1
    and pc2 = p ~n:"pc2" pc1
    and op = p ~n:"op2" (f 31 28)
    and rd = p ~n:"rd2" (f 27 24)
    and fn2 = p ~n:"fn2" (f 19 16)
    and imm = p ~n:"imm2" (f 15 0)
    and a = p ~n:"a2" a1
    and b = p ~n:"b2" b1 in
    let is k = op ==:. k in
    let fl = mux tid2 flags in
    let fn = mux2 (is op_alu) (select imm 15 12) fn2 in
    let res_alu, fl_alu = alu fn a (mux2 (is op_alui) imm b) in
    let psel = select imm 2 0
    and rsel = select imm 5 4 in
    let pdata = mux psel port_data
    and preadys = concat_lsb port_ready in
    let pready = mux psel port_ready in
    (* CRC unit *)
    let crc_op k = v2 &: is op_crc &: (fn2 ==:. k) in
    let poly_lo = r ~enable:(crc_op 1) a -- "poly_lo"
    and poly_hi = r ~enable:(crc_op 2) a -- "poly_hi" in
    let crc = wire 32 in
    let stepped = crc_step crc (poly_hi @: poly_lo) (select a 7 0) in
    crc
    <== r
          (mux2
             (crc_op 0)
             stepped
             (mux2 (crc_op 3) (select crc 31 16 @: a) (mux2 (crc_op 4) (a @: select crc 15 0) crc))
        -- "crc");
    let res =
      mux
        op
        [ res_alu
        ; res_alu
        ; zero 16
        ; zero 16
        ; mux2 (rsel ==:. 0) pdata (uresize preadys 16)
        ; zero 16
        ; time
        ; mux2 (fn2 ==:. 5) (select crc 15 0) (select crc 31 16)
        ]
    in
    let z = bit fl 0
    and c = bit fl 1
    and n = bit fl 2 in
    let taken = mux rd [ vdd; z; ~:z; c; ~:c; n; ~:n; gnd ] in
    let tdiff = time -: a in
    let pass = mux2 (msb imm) ~:(msb tdiff) pready in
    let npc =
      mux2
        (is op_br &: taken)
        (select imm 8 0)
        (mux2 (is op_wait &: ~:pass) pc2 (pc2 +:. 1))
    in
    let is_aluop = is op_alu |: is op_alui in
    let wb = (is_aluop &: (fn <>:. 8)) |: is op_prd |: is op_time |: (is op_crc &: (fn2 >=:. 5)) in
    (* S3 *)
    v3 <== r v2;
    tid3 <== p ~n:"tid3" tid2;
    npc3 <== p ~n:"npc3" npc;
    wb3 <== p ~n:"wb3" wb;
    rd3 <== p ~n:"rd3" rd;
    res3 <== p ~n:"res3" res;
    fwe3 <== p ~n:"fwe3" is_aluop;
    fl3 <== p ~n:"fl3" fl_alu;
    let pw_en = r (v2 &: is op_pwr)
    and pr_clr = r (v2 &: is op_prd &: (rsel ==:. 0))
    and pw_port = p psel
    and pw_sel = p rsel
    and pw_data = p a in
    { time
    ; pw_en
    ; pw_port
    ; pw_sel
    ; pw_data
    ; pr_clr
    ; pr_port = pw_port
    ; issue_tid = tid0
    ; wb_en = v3 &: wb3
    ; wb_tid = tid3
    ; wb_rd = rd3
    ; wb_data = res3
    }
  ;;
end

(* -------------------------------------------------------------------- *)
(* Circuits *)

let core_inputs () =
  let clock = input "clock" 1
  and reset = input "reset" 1
  and run = input "run" 1
  and prog_we = input "prog_we" 1
  and prog_addr = input "prog_addr" 9
  and prog_data = input "prog_data" 32 in
  clock, reset, run, prog_we, prog_addr, prog_data
;;

let core_outputs (o : core_o) =
  [ output "pw_en" o.pw_en
  ; output "pw_port" o.pw_port
  ; output "pw_sel" o.pw_sel
  ; output "pw_data" o.pw_data
  ; output "pr_clr" o.pr_clr
  ; output "tbase" o.time
  ]
;;

let debug_outputs (o : core_o) =
  [ output "issue_tid" o.issue_tid
  ; output "wb_en" o.wb_en
  ; output "wb_tid" o.wb_tid
  ; output "wb_rd" o.wb_rd
  ; output "wb_data" o.wb_data
  ]
;;

(* the core alone; port data / ready are inputs *)
let core_circuit ~threads ~storage ~name =
  let clock, reset, run, prog_we, prog_addr, prog_data = core_inputs () in
  let port_data = List.init 8 ~f:(fun i -> input (Printf.sprintf "port_data%d" i) 16) in
  let port_ready = List.init 8 ~f:(fun i -> input (Printf.sprintf "port_ready%d" i) 1) in
  let o = Core.create ~threads ~storage ~clock ~reset ~run ~prog_we ~prog_addr ~prog_data ~port_data ~port_ready in
  Circuit.create_exn ~name (core_outputs o)
;;

let port_circuit ~name =
  let clock = input "clock" 1
  and reset = input "reset" 1 in
  let o =
    Port.create
      ~clock
      ~reset
      ~time:(input "tbase" 16)
      ~we:(input "we" 1)
      ~sel:(input "sel" 2)
      ~wdata:(input "wdata" 16)
      ~rd_clr:(input "rd_clr" 1)
      ~pin_in:(input "pin_in" 1)
      ~clk_in:(input "clk_in" 1)
  in
  Circuit.create_exn
    ~name
    [ output "data" o.data; output "ready" o.ready; output "pin_out" o.pin_out; output "pin_oe" o.pin_oe ]
;;

(* blocks alone, for the breakdown (inputs and outputs registered) *)
let block_circuit ~name f =
  let clock = input "clock" 1
  and reset = input "reset" 1 in
  let i n w = reg_n ~clock (input n w) in
  Circuit.create_exn ~name (List.map (f ~clock ~reset i) ~f:(fun (n, s) -> output n (reg_n ~clock s)))
;;

let rf_circuit ~threads ~storage ~name =
  let ab = Int.ceil_log2 threads + 4 in
  block_circuit ~name (fun ~clock ~reset i ->
    regfile
      ~storage
      ~clock
      ~reset
      ~words:(threads * 16)
      ~we:(i "we" 1)
      ~waddr:(i "waddr" ab)
      ~wdata:(i "wdata" 16)
      ~raddrs:[ i "ra" ab; i "rb" ab ]
    |> List.mapi ~f:(fun k s -> Printf.sprintf "q%d" k, s))
;;

let alu_circuit ~name =
  block_circuit ~name (fun ~clock:_ ~reset:_ i ->
    let res, fl = alu (i "fn" 4) (i "a" 16) (i "b" 16) in
    [ "res", res; "fl", fl ])
;;

let crc_circuit ~name =
  block_circuit ~name (fun ~clock:_ ~reset:_ i ->
    [ "crc_out", crc_step (i "crc" 32) (i "poly" 32) (i "byte" 8) ])
;;

(* core + 8 ports *)
let top_circuit ?(debug = false) ~threads ~storage ~name () =
  let clock, reset, run, prog_we, prog_addr, prog_data = core_inputs () in
  let pin_in = input "pin_in" 8
  and clk_in = input "clk_in" 8 in
  let port_data = List.init 8 ~f:(fun _ -> wire 16)
  and port_ready = List.init 8 ~f:(fun _ -> wire 1) in
  let o = Core.create ~threads ~storage ~clock ~reset ~run ~prog_we ~prog_addr ~prog_data ~port_data ~port_ready in
  let ports =
    List.init 8 ~f:(fun i ->
      let mine = o.pw_port ==:. i in
      Port.create
        ~clock
        ~reset
        ~time:o.time
        ~we:(o.pw_en &: mine)
        ~sel:o.pw_sel
        ~wdata:o.pw_data
        ~rd_clr:(o.pr_clr &: (o.pr_port ==:. i))
        ~pin_in:(bit pin_in i)
        ~clk_in:(bit clk_in i))
  in
  List.iteri ports ~f:(fun i (q : port_o) ->
    List.nth_exn port_data i <== q.data;
    List.nth_exn port_ready i <== q.ready);
  let outs =
    [ output "pin_out" (concat_lsb (List.map ports ~f:(fun q -> q.pin_out)))
    ; output "pin_oe" (concat_lsb (List.map ports ~f:(fun q -> q.pin_oe)))
    ]
  in
  Circuit.create_exn ~name (if debug then outs @ debug_outputs o else outs)
;;

(* -------------------------------------------------------------------- *)
(* Assembler (for tests) *)

module Asm = struct
  let enc op rd rs1 rs2 imm =
    (op lsl 28) lor ((rd land 15) lsl 24) lor ((rs1 land 15) lsl 20) lor ((rs2 land 15) lsl 16) lor (imm land 0xffff)
  ;;

  let alu fn rd rs1 rs2 = enc op_alu rd rs1 rs2 (fn lsl 12)
  let alui fn rd rs1 imm = enc op_alui rd rs1 fn imm
  let li rd imm = alui 9 rd 0 imm
  let addi rd rs imm = alui 0 rd rs imm
  let br ?(cond = 0) target = enc op_br cond 0 0 target
  let pwr ~port ~reg rs = enc op_pwr 0 rs 0 ((reg lsl 4) lor port)
  let prd ~port ~reg rd = enc op_prd rd 0 0 ((reg lsl 4) lor port)
  let wait_port port = enc op_wait 0 0 0 port
  let wait_time rs = enc op_wait 0 rs 0 0x8000
  let time rd = enc op_time rd 0 0 0
  let crc fn ?(rd = 0) rs = enc op_crc rd rs fn 0
end
