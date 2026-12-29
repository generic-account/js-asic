(* The barrel engine: 8 threads on one 4-stage pipeline, issued by an
   8-entry slot table (docs/studies/barrel-study.md §1). Grown from the
   measurement prototype (proto/barrel/barrel.ml): same stages, latch RF,
   CRC split across X/W; now with ISA A revision 2 (hw/src/bisa.ml, the
   spec of record; decoded in bdecode.ml), the slot table, per-thread
   contexts, waits, ~on vectors, timers, the data SRAM, channels and ports.

   The memories, channels and ports are outside (bchip.ml): this module
   drives their request signals and takes their outputs.

   Stages (cycle t is F of an instruction):
     F  slot -> entry -> thread; issue if the entry is valid, the thread
        runs and is eligible. The thread's armed ~on entries are
        checked: one that fires replaces the PC with its vector (and is
        disarmed). Program SRAM read at the PC.
     D  SRAM word -> Bdecode.decode; RF reads: the pair port (32 bits, the
        pair of Ctl.pa) and the B port (Ctl.rb).
     X  ALU, branch, waits, blocking checks, CRC steps 1-4; the context
        writes (PC, flags, T, LR, ~on, running) land at the end of X; data
        SRAM and channel requests leave at the end of X.
     W  CRC steps 5-8; LD / POP data from the SRAM; the RF write; the port
        command (tport.ml's bus: the "at T" delay and OUT/OUTC msb's bit
        reversal computed here; OUTC's word straight from the SRAM), and
        the replay of an item the port refused (txr fell after X; a
        refused OUTC keeps its popped word in a one-entry stash).

   Slot table and hazards. The table maps cycle (mod 8) to a thread or to
   nothing; a thread may own any number of entries, 0 to 8. Who issues
   when: the issue policy below and docs/barrel-rtl.md.

   The table is written by the host into a staging copy (4 bytes, 2
   entries each, entry = valid 3 | thread 2:0); a commit copies it to a
   pending copy, which becomes the active table at the next round start
   (the cycle whose slot is 0), all 8 entries at once.

   Program SRAM writes from the host are staged (byte 3 of a word
   commits) and go to the SRAM in the first cycle with no issue. A word
   committed while the previous one is still pending replaces it.

   Host registers (reg bus):
     0x0000-0x1FFF  program words, 4 bytes each, little endian (write only;
                    word address mod 2^prog_abits)
     0x3000-0x3003  staged slot table (byte k: entries 2k (bits 3:0), 2k+1)
     0x3004         write: commit; read: bit 0 commit pending
     0x3005         read: bit 0 a program word pending
     0x3008/9/A     read: running / done / failed, one bit per thread
     0x3010 + 4t    write: PC low byte (staging, shared)   read: {failed, done, running}
     0x3011 + 4t    write: start thread t at PC {wdata[3:0], low}   read: FAIL code
                    (255: the thread hit an undefined opcode, Bisa.fail_undef)
     0x3012 + 4t    write: stop thread t                    read: PC low
     0x3013 + 4t    read: PC high
     0x3040 + t     data page of thread t (6 bits: LD/ST base = page * 16)
     0x3050 + 4k+j  CRC poly table entry k, byte j (little endian)
   Start sets running, clears done / failed / the ~on entries.

   Timing guards (docs/studies/council-1.md H3, H4): T reached (event
   source 88) is sticky per thread: the 16-bit compare ~msb(time - T) sets
   it, and it holds until the thread writes T again (SETT, ADDT); a T
   less than 2^15 cycles ahead is seen exactly. AT checks its delay's
   range and the port's idle state in W and marks a broken promise with
   the port's sticky flag late (tport.ml section 2). An undefined opcode
   is FAIL #255 (bdecode.ml).

   Every flop and latch takes [reset] (asynchronous). On silicon
   (Sram.target = Silicon) the RF, the context fields written only by X
   (flags, T, LR, ~on sources and vectors) and the host tables (pages, CRC
   polys) are latch words ([bank] / [word] below): an sg13cmos5l_dlhrq_1
   per bit with RESET_B = ~reset, one clock gate per word made of an
   sg13cmos5l_dllrq_1 (low-transparent latch on the enable, reset) and an
   and2 (lgcp_1 is on the PDK's synth / PnR exclude lists), write data
   flopped once per bank; the protocol is storage.ml's. Simulation builds
   enabled flops, the same behaviour. *)
open! Base
open Hardcaml
open Signal
module Ctl = Bdecode.Ctl

(* The issue policy (docs/barrel-rtl.md, "Slots and hazards"; variant C
   of round 3, the only one since round 4): a thread issues in any of its
   slots; D rejects an instruction that reads a register word an older one
   of its thread still in X has to write as a late result (LD/LDX/POP: the
   data SRAM; CRC: steps 5-8 in W), or that is a port user right behind a
   port op (in X); the rejected fetch is retried at once, in F of the same
   cycle if the thread owns it, else in its next slot. Forwarding: W to D
   (any result) and W to X (X results). A control instruction (branch,
   CALL, RET, WAIT, ON, OFF, SETT, ADDT, DONE, FAIL) and an ~on vector
   entry hold the thread's next fetch until they have left X (3 cycles:
   taken or not, so that timing is a function of the code alone). *)

(* What a decoded instruction is, for the issue rule; masks are over the
   thread's 8 register words (bit k: rk). The timing models (compile/
   barrel_time.ml's [facts], dsl/src/barrel_model.ml's [separation]) take
   the same facts from the ISA's ops. *)
module Hz = struct
  let words r = binary_to_onehot r
  let pair r = concat_msb (List.concat_map (bits_msb (binary_to_onehot (select r 2 1))) ~f:(fun x -> [ x; x ]))
  let en e m = mux2 e m (zero 8)

  (* register words read: the A operand (pa's word; a wide CRC the whole
     pair) and the B operand (rb's word), as Bisa.effects has them (the
     decoder's [rd_a] / [rd_b]): no false RAW on a field that holds no
     register (PCFGI's reg, OUTC / INC's channel) *)
  let reads (d : Signal.t Ctl.t) =
    let wide = d.crc &: d.crc_wide in
    en (d.rd_a &: ~:wide) (words d.pa) |: en d.rd_b (words d.rb) |: en wide (pair d.pa)
  ;;

  (* register words written (in W): rd, or a wide CRC's pair *)
  let writes (d : Signal.t Ctl.t) =
    let wide = d.crc &: d.crc_wide in
    en (d.wr |: (d.crc &: ~:(d.crc_wide))) (words d.rd) |: en wide (pair d.pa)
  ;;

  (* the result is made in W (data SRAM, CRC steps 5-8): no W-to-X path *)
  let late (d : Signal.t Ctl.t) = (d.wsrc ==:. Bdecode.Wsrc.mem) |: d.crc

  (* changes port or channel state (seen from the cycle after W) *)
  let port_op (d : Signal.t Ctl.t) =
    let x = (d.p_op <>:. Bdecode.Pop.none) |: (d.ch_op ==:. Bdecode.Chop.push) |: (d.ch_op ==:. Bdecode.Chop.pop) in
    (* the cursor token: CHK's MARK / COMMIT / REWIND (imm 1:0) move a
       channel's cursor or head *)
    if Bchan.cursor then x |: ((d.ch_op ==:. Bdecode.Chop.chk) &: (select d.imm 1 0 <>:. 0)) else x
  ;;

  (* reads port or channel state in X *)
  let port_user (d : Signal.t Ctl.t) =
    (d.p_op <>:. Bdecode.Pop.none)
    |: (d.ch_op <>:. Bdecode.Chop.none)
    |: d.wait
    (* EVT (an event source), RDP (a pin) *)
    |: ((d.alu ==:. Bdecode.Alu.bit) &: (d.bsrc <>:. Bdecode.Bsrc.cc))
  ;;

  (* holds the thread's next fetch until it has left X *)
  let control (d : Signal.t Ctl.t) =
    d.br |: d.call |: d.ret |: d.wait |: d.on |: d.off |: d.sett |: d.addt |: d.done_ |: d.fail
  ;;

  (* D's verdict on its instruction [d] (sources [src]) given the same
     thread's older instruction in X (decoded [x], [in_x]); W's results
     are forwarded *)
  let reject ~src ~(x : Signal.t Ctl.t) ~in_x (d : Signal.t Ctl.t) =
    let hit m = (src &: m) <>:. 0 in
    let xw = en in_x (writes x) in
    let raw = hit xw &: late x in
    raw |: (in_x &: port_op x &: port_user d)
  ;;

  (* C's forwarding of W's register write into a pair read [pair] (of
     [pa]'s pair) and a word read [b] (of [rb]) of thread [tid] *)
  let forward ~w_lo ~w_hi ~w_pair ~w_data ~tid ~pa ~rb pair b =
    let half high addr old =
      let we, data = if high then w_hi, select w_data 31 16 else w_lo, select w_data 15 0 in
      mux2 (we &: (w_pair ==: (tid @: select addr 2 1))) data old
    in
    let lo = half false pa (select pair 15 0)
    and hi = half true pa (select pair 31 16) in
    hi @: lo, mux2 (lsb rb) (half true rb b) (half false rb b)
  ;;
end

(* the chip package (hw/pkg/pkg.ml, CHIP_PKG): threads, ports and ~on
   entries; the chip (package C) 4, 6 and 2, the study package default 8,
   20 and 4. With fewer than 8
   threads a slot entry naming a thread >= [threads] never issues (thread
   ids stay 3 bits, the slot table 8 entries) and the host's registers of
   such a thread read 0 and write nothing. *)
let pkg = Chip_pkg.Pkg.current
let threads = pkg.threads
let tbits = 3
let ports = pkg.ports
let max_ports = 24
let cond_entries = Bisa.cond_entries
let prog_abits = 10 (* 1024 words: RM_IHPSG13_1P_1024x32 (bchip.ml) *)
let on_entries = pkg.on_entries
let prog_host_end = Hostmap.prog_end
let ctrl_base = Hostmap.ctrl_base

(* [sel] over [l], padded to 2^width sel with [default] *)
let pmux sel l ~default =
  let n = 1 lsl width sel in
  let l = List.take l n in
  mux sel (l @ List.init (n - List.length l) ~f:(fun _ -> default))
;;

let cell name inputs out =
  Map.find_exn (Instantiation.create () ~name ~inputs ~outputs:[ out, 1 ]) out
;;

(* ------------------------------------------------------------------ *)
(* Slot table and issue *)

module Sched = struct
  module I = struct
    type 'a t =
      { clock : 'a
      ; reset : 'a
      ; allow_f : 'a
      ; accept_d : 'a
      ; running : 'a [@bits threads]
      ; st_we : 'a
      ; st_idx : 'a [@bits 2]
      ; st_data : 'a [@bits 8]
      ; commit : 'a
      }
    [@@deriving hardcaml]
  end

  module O = struct
    type 'a t =
      { issue : 'a
      ; cand : 'a (* the slot's thread runs: F reads the program SRAM *)
      ; tid : 'a [@bits tbits] (* F's thread (the slot's entry) *)
      ; slot : 'a [@bits 3]
      ; vd : 'a
      ; tidd : 'a [@bits tbits]
      ; vx : 'a
      ; tidx : 'a [@bits tbits]
      ; vw : 'a
      ; tidw : 'a [@bits tbits]
      ; active : 'a [@bits 32]
      ; staged : 'a [@bits 32]
      ; pending : 'a [@bits 32]
      ; tpend : 'a
      }
    [@@deriving hardcaml]
  end

  let create (i : _ I.t) : _ O.t =
    let spec = Reg_spec.create ~clock:i.clock ~reset:i.reset () in
    let r ?enable d = reg spec ?enable d in
    let slot = reg_fb spec ~width:3 ~f:(fun x -> x +:. 1) -- "slot_ctr" in
    let staged =
      concat_lsb (List.init 4 ~f:(fun k -> r ~enable:(i.st_we &: (i.st_idx ==:. k)) i.st_data))
    in
    let tpend = wire 1 in
    let pending = r ~enable:i.commit staged in
    let apply = tpend &: (slot ==:. 7) in
    tpend <== r (i.commit |: (tpend &: ~:apply));
    let active = r ~enable:apply pending -- "slot_table" in
    let e = mux slot (List.init 8 ~f:(fun k -> select active ((4 * k) + 3) (4 * k))) in
    let tid = sel_bottom e tbits in
    let vd = wire 1
    and tidd = wire tbits
    and vx = wire 1
    and tidx = wire tbits
    and vw = wire 1
    and tidw = wire tbits in
    (* [allow_f] from the pipeline *)
    let busy = ~:(i.allow_f) in
    let cand =
      if threads = 8 then bit e 3 &: mux tid (bits_lsb i.running)
      else bit e 3 &: (tid <:. threads) &: mux tid (bits_lsb i.running)
    in
    let issue = cand &: ~:busy in
    vd <== r issue;
    tidd <== r tid;
    (* named for the tests' probes *)
    vx <== (r (vd &: i.accept_d) -- "sched_vx");
    tidx <== (r tidd -- "sched_tidx");
    vw <== r vx;
    tidw <== r tidx;
    { issue; cand; tid; slot; vd; tidd; vx; tidx; vw; tidw; active; staged; pending; tpend }
  ;;
end

(* ------------------------------------------------------------------ *)
(* Latch storage (storage.ml's protocol, with resets). A [bank] is one
   write-data source; [word bank ~en] takes the bank's data at the clock
   edge after a cycle with [en] high and holds otherwise: an enabled flop
   in behaviour. Silicon: the data is flopped once per bank; each word is
   an sg13cmos5l_dlhrq_1 per bit (RESET_B = ~reset) opened by its own
   gate, an sg13cmos5l_dllrq_1 on [en] (low-transparent, reset) and an
   and2 with the clock. Simulation: an enabled flop on the unflopped data. *)

let silicon () =
  match !Sram.target with
  | Sram.Silicon -> true
  | Simulation -> false
;;

type bank =
  { spec : Reg_spec.t
  ; clock : Signal.t
  ; reset : Signal.t
  ; data : Signal.t
  ; latches : bool
  }

let bank ?name ~clock ~reset d =
  let spec = Reg_spec.create ~clock ~reset () in
  let latches = silicon () in
  let data = if latches then reg spec d else d in
  let data = match name with Some n when latches -> data -- n | _ -> data in
  { spec; clock; reset; data; latches }
;;

let word ?(f = Fn.id) b ~en =
  let d = f b.data in
  if b.latches
  then (
    let reset_b = ~:(b.reset) in
    let q = cell "sg13cmos5l_dllrq_1" [ "D", en; "GATE_N", b.clock; "RESET_B", reset_b ] "Q" in
    let g = cell "sg13cmos5l_and2_1" [ "A", b.clock; "B", q ] "X" in
    concat_lsb
      (List.map (bits_lsb d) ~f:(fun d -> cell "sg13cmos5l_dlhrq_1" [ "D", d; "GATE", g; "RESET_B", reset_b ] "Q")))
  else reg b.spec ~enable:en d
;;

(* Register file: threads x 4 pairs x 2 words of 16 bits. One write port
   (a pair, each half enabled alone), a pair read port and a word read
   port, both asynchronous. *)
let regfile ~clock ~reset ~we_lo ~we_hi ~wpair ~wdata ~rpair ~rword =
  let b = bank ~name:"rf_wdata" ~clock ~reset wdata in
  let pairs =
    List.init (threads * 4) ~f:(fun p ->
      let mine = wpair ==:. p in
      let lo = word b ~en:(we_lo &: mine) ~f:(fun d -> select d 15 0) -- Printf.sprintf "rf%d_lo" p
      and hi = word b ~en:(we_hi &: mine) ~f:(fun d -> select d 31 16) -- Printf.sprintf "rf%d_hi" p in
      lo, hi)
  in
  let pair_q = mux rpair (List.map pairs ~f:(fun (lo, hi) -> hi @: lo)) in
  let word_q = mux rword (List.concat_map pairs ~f:(fun (lo, hi) -> [ lo; hi ])) in
  pair_q, word_q, pairs
;;

(* MSB-first CRC steps [from..to_] (1-based) of 8: step i feeds byte bit
   8 - i if i - 1 <= nm1 *)
let crc_steps ~from ~to_ ~state ~poly ~byte ~nm1 =
  let s = ref state in
  for k = from to to_ do
    let c = !s ^: (bit byte (8 - k) @: zero 31) in
    let stepped = mux2 (msb c) (sll c 1 ^: poly) (sll c 1) in
    s := mux2 (nm1 >=:. k - 1) stepped !s
  done;
  !s
;;

(* ------------------------------------------------------------------ *)

module I = struct
  type 'a t =
    { clock : 'a
    ; reset : 'a
    ; bus : 'a Reg_bus.Master.t [@rtlprefix "bus_"]
    ; instr : 'a [@bits 32] (* program SRAM output *)
    ; mem_dout : 'a [@bits 16] (* data SRAM port A output *)
    ; p_txr : 'a [@bits ports] (* the ports' Tport outputs *)
    ; p_rxv : 'a [@bits ports]
    ; p_busy : 'a [@bits ports]
    ; p_flags : 'a [@bits Tport.nflags * ports]
    ; p_q : 'a [@bits 16 * ports]
    ; p_lvl : 'a [@bits ports] (* pin_o, pin_oe: the hold level of a delay segment *)
    ; p_drv : 'a [@bits ports]
    ; p_watch : 'a [@bits ports] (* the synchronised pin is low *)
    ; c_level : 'a [@bits cond_entries] (* the condition unit (cond.ml): entry outs *)
    ; c_fired : 'a [@bits cond_entries]
    ; c_q : 'a [@bits 16] (* rdata: stamp / counter of entry c_rsel *)
    ; ch_has_data : 'a [@bits Bchan.channels]
    ; ch_has_room : 'a [@bits Bchan.channels]
    ; ch_t_ok : 'a
    ; ch_t_addr : 'a [@bits 10]
    ; ch_thr : 'a [@bits Bisa.thr_channels] (* thresh: the room thresholds' flags (Bisa.src_thr) *)
    }
  [@@deriving hardcaml]
end

module O = struct
  type 'a t =
    { rdata : 'a [@bits 8]
    ; prog_addr : 'a [@bits prog_abits]
    ; prog_ren : 'a
    ; prog_wen : 'a
    ; prog_din : 'a [@bits 32]
    ; mem_addr : 'a [@bits 10]
    ; mem_ren : 'a
    ; mem_wen : 'a
    ; mem_din : 'a [@bits 16]
    ; mem_req : 'a (* 1P packages: X holds a data SRAM op (blocked or not; with yield, one that goes); else 0 *)
    ; ch_push : 'a
    ; ch_pop : 'a
    ; ch_sel : 'a [@bits 3]
    ; ch_cur : 'a [@bits 2] (* cursor: CHK's sub-op in X (Bisa.chk_sub_code), with go; else 0 *)
    ; p_wr : 'a [@bits ports] (* the Tport bus, in W *)
    ; p_op : 'a [@bits 2]
    ; p_f : 'a [@bits Tport.f_width]
    ; p_wd : 'a [@bits 16]
    ; p_rd : 'a [@bits ports]
    ; c_wr : 'a (* the cond unit's command bus (cond.ml section 3), in W; wd = p_wd *)
    ; c_op : 'a [@bits 2]
    ; c_k : 'a [@bits 3]
    ; c_fld : 'a [@bits 3]
    ; c_rsel : 'a [@bits 3] (* its read select, from X *)
    ; c_rcnt : 'a
    ; c_rd : 'a (* X reads rdata (CIN) *)
    ; tbase : 'a [@bits 16]
    ; running : 'a [@bits threads]
    ; dbg_issue : 'a
    ; dbg_tid : 'a [@bits tbits]
    ; dbg_wb : 'a (* an RF write this cycle (W) *)
    ; dbg_wb_tid : 'a [@bits tbits]
    ; dbg_wb_pair : 'a [@bits 2]
    ; dbg_wb_lo : 'a
    ; dbg_wb_hi : 'a
    ; dbg_wb_data : 'a [@bits 32]
    }
  [@@deriving hardcaml]
end

(* Internal state for the per-instruction proofs (barrel_isa_props.ml):
   the architectural context of every thread and the pipeline's stage
   registers. Read only by formal harnesses: [create] drops them, so the
   chip's netlist is unchanged. *)
type probe =
  { pr_issue : Signal.t
  ; pr_tid : Signal.t
  ; pr_vd : Signal.t
  ; pr_tidd : Signal.t
  ; pr_vx : Signal.t
  ; pr_tidx : Signal.t
  ; pr_vw : Signal.t
  ; pr_tidw : Signal.t
  ; pr_pc : Signal.t list
  ; pr_lr : Signal.t list
  ; pr_flags : Signal.t list (* Z 0, C 1, N 2, P 3 *)
  ; pr_tt : Signal.t list
  ; pr_running : Signal.t list
  ; pr_done : Signal.t list
  ; pr_failed : Signal.t list
  ; pr_err : Signal.t list
  ; pr_on_armed : Signal.t list list (* entry k, thread t *)
  ; pr_on_src : Signal.t list list
  ; pr_on_vec : Signal.t list list
  ; pr_treached : Signal.t list (* T reached as the event source reads it *)
  ; pr_regs : Signal.t list (* word 8t + r: thread t's r *)
  ; pr_pages : Signal.t list
  ; pr_polys : Signal.t list
  ; pr_time : Signal.t
  ; pr_stash_v : Signal.t
  ; pr_stash_tid : Signal.t
  ; pr_stash_d : Signal.t
  ; pr_stash_other : Signal.t (* X: another thread holds (or takes) the stash *)
  ; pr_host_start : Signal.t list
  ; pr_host_stop : Signal.t list
  ; pr_vx_go : Signal.t (* X holds a live instruction (B/C: not cancelled by a replay) *)
  ; pr_pcx : Signal.t
  ; pr_firex : Signal.t
  ; pr_fire_kx : Signal.t
  ; pr_w_lo : Signal.t
  ; pr_w_hi : Signal.t
  ; pr_w_pair : Signal.t
  ; pr_w_data : Signal.t
  ; pr_replay : Signal.t
  ; pr_pcd : Signal.t
  ; pr_fired_d : Signal.t
  }

let create_probed (i : _ I.t) : _ O.t * probe =
  let spec = Reg_spec.create ~clock:i.clock ~reset:i.reset () in
  let r ?enable d = reg spec ?enable d in
  let b = i.bus in
  let time = reg_fb spec ~width:16 ~f:(fun x -> x +:. 1) -- "time_base" in
  (* host decode *)
  let ctrl = (b.addr >=:. ctrl_base) &: (b.addr <:. ctrl_base + Hostmap.ctrl_size) in
  let off = sel_bottom b.addr 8 in
  let hw k = b.write &: ctrl &: (off ==:. k) in
  let prog_w = b.write &: (b.addr <:. prog_host_end) in
  let lane = sel_bottom b.addr 2 in
  let stage = List.init 3 ~f:(fun k -> r ~enable:(prog_w &: (lane ==:. k)) b.wdata) in
  let commit_word = prog_w &: (lane ==:. 3) in
  let pw_data = r ~enable:commit_word (concat_msb (b.wdata :: List.rev stage)) in
  let pw_addr = r ~enable:commit_word (select b.addr (prog_abits + 1) 2) in
  let pw_pend = wire 1 in
  let running = List.init threads ~f:(fun _ -> wire 1) in
  let accept_d = wire 1 and allow_f = wire 1 in
  let s =
    Sched.create
      { clock = i.clock
      ; reset = i.reset
      ; allow_f
      ; accept_d
      ; running = concat_lsb running
      ; st_we = b.write &: ctrl &: (off <:. 4)
      ; st_idx = sel_bottom off 2
      ; st_data = b.wdata
      ; commit = hw Hostmap.off_commit
      }
  in
  (* the SRAM is read for any running slot thread ([cand]), so that
     its address does not wait for X's verdicts in [allow_f] *)
  let fetch = s.cand in
  let prog_write = ~:fetch &: pw_pend in
  pw_pend <== r (commit_word |: (pw_pend &: ~:prog_write));
  (* contexts (state as wires, written below) *)
  let ws n = List.init threads ~f:(fun _ -> wire n) in
  let pc = ws 12
  and lr = ws 12
  and flags = ws 4
  and tt = ws 16
  and done_ = ws 1
  and failed = ws 1
  and err = ws 8 in
  let on_armed = List.init on_entries ~f:(fun _ -> ws 1)
  and on_src = List.init on_entries ~f:(fun _ -> ws 7)
  and on_vec = List.init on_entries ~f:(fun _ -> ws 12) in
  let host_t k t = hw (Hostmap.off_thread t + k) in
  (* host-written tables: latch words on the bus data *)
  let hbank = bank ~name:"host_wdata" ~clock:i.clock ~reset:i.reset b.wdata in
  let pages = List.init threads ~f:(fun t -> word hbank ~en:(hw (Hostmap.off_page t)) ~f:(fun d -> sel_bottom d 6)) in
  let polys =
    List.init 4 ~f:(fun k ->
      concat_lsb (List.init 4 ~f:(fun j -> word hbank ~en:(hw (Hostmap.off_poly k + j)))))
  in
  let pc_lo = r ~enable:(b.write &: ctrl &: (off >=:. 0x10) &: (off <:. 0x30) &: (sel_bottom off 2 ==:. 0)) b.wdata in
  let pick l t = mux t l in
  (* events *)
  (* T reached, sticky (H4): the 16-bit compare ~msb(time - T) sets a
     per-thread flop, which holds until the thread writes T again (SETT,
     ADDT); so a T reached long ago (a stale T) still reads reached.
     [t_wr] (thread t writes T at the end of this X) is driven below. *)
  let t_wr = List.init threads ~f:(fun _ -> wire 1) in
  let treached =
    List.map2_exn tt t_wr ~f:(fun t wr_t ->
      let now = ~:(msb (time -: t)) in
      let st = wire 1 in
      st <== r (~:wr_t &: (st |: now));
      st |: now)
  in
  (* a port's event: any sticky flag set (late included) *)
  let p_event = concat_lsb (List.map (split_lsb ~part_width:Tport.nflags i.p_flags) ~f:(fun f -> f <>:. 0)) in
  (* Bisa's 7-bit event sources; T is added per thread; the cond unit's
     levels and fired bits (Bisa section 1) *)
  let ev_bits =
    let a = Array.create ~len:128 gnd in
    for p = 0 to ports - 1 do
      a.(Bisa.src_port p 0) <- bit i.p_txr p;
      a.(Bisa.src_port p 1) <- bit i.p_rxv p;
      a.(Bisa.src_port p 2) <- bit p_event p;
      a.(Bisa.src_pin_low p) <- bit i.p_watch p
    done;
    for c = 0 to Bchan.channels - 1 do
      a.(Bisa.src_chan c 0) <- bit i.ch_has_data c;
      a.(Bisa.src_chan c 1) <- bit i.ch_has_room c
    done;
    if Bchan.thresh then for j = 0 to Bisa.thr_channels - 1 do a.(Bisa.src_thr j) <- bit i.ch_thr j done;
    for k = 0 to cond_entries - 1 do
      a.(Bisa.src_level k) <- bit i.c_level k;
      a.(Bisa.src_fired k) <- bit i.c_fired k
    done;
    a.(Bisa.src_always) <- vdd;
    Array.to_list a
  in
  let ev src treach = mux src ev_bits |: ((src ==:. Bisa.src_t) &: treach) in
  (* ---- F ---- *)
  let tidf = s.tid in
  let tr_f = pick treached tidf in
  (* no ~on check while a port / channel op of the thread is in
     flight (its events are not up to date until the cycle after its W) *)
  let fire_ok = wire 1 in
  let fires =
    List.init on_entries ~f:(fun k ->
      pick (List.nth_exn on_armed k) tidf &: ev (pick (List.nth_exn on_src k) tidf) tr_f &: fire_ok)
  in
  let fire = List.reduce_exn fires ~f:( |: ) in
  let fire_k, fire_vec =
    List.foldi
      (List.rev fires)
      ~init:(zero 2, pick pc tidf)
      ~f:(fun j (kk, v) f ->
        let k = on_entries - 1 - j in
        mux2 f (of_int ~width:2 k) kk, mux2 f (pick (List.nth_exn on_vec k) tidf) v)
  in
  (* [pc] holds the thread's oldest instruction not yet accepted in
     D; if D accepts one of this thread now ([advance]), F fetches the
     word after it, else the PC (a retry when D rejects) *)
  let advance = wire 1
  and next_d = wire 12 in
  let pcf = mux2 (advance &: ~:fire) next_d fire_vec in
  let prog_addr = mux2 fetch (sel_bottom pcf prog_abits) pw_addr in
  (* ---- D ---- *)
  let pcd = r pcf
  and fired = r (s.issue &: fire)
  and fire_kd = r fire_k in
  let ctl = Bdecode.decode i.instr in
  (* W-stage write port, defined below *)
  let w_lo = wire 1
  and w_hi = wire 1
  and w_pair = wire 5
  and w_data = wire 32 in
  let a32, bword, rf_pairs =
    regfile
      ~clock:i.clock
      ~reset:i.reset
      ~we_lo:w_lo
      ~we_hi:w_hi
      ~wpair:w_pair
      ~wdata:w_data
      ~rpair:(s.tidd @: select ctl.pa 2 1)
      ~rword:(s.tidd @: ctl.rb)
  in
  (* ---- X ---- *)
  let c = Ctl.map ctl ~f:(fun x -> r x) in
  (* W's write into D's reads (any result) and into X's (an X result:
     W's flopped [w_res]; a late one never meets a reader in X) *)
  let w_early = wire 1 in
  let a32, bword = Hz.forward ~w_lo ~w_hi ~w_pair ~w_data ~tid:s.tidd ~pa:ctl.pa ~rb:ctl.rb a32 bword in
  let a32x = r a32 -- "a32x"
  and bx = r bword -- "bx"
  and pcx = r pcd -- "pcx"
  and firex = r fired
  and fire_kx = r fire_kd in
  let replay = wire 1
  and replay_pc = wire 12
  and w_res_fwd = wire 16 in
  let a32x, bx =
    Hz.forward
      ~w_lo:(w_lo &: w_early)
      ~w_hi:(w_hi &: w_early)
      ~w_pair
      ~w_data:(w_res_fwd @: w_res_fwd)
      ~tid:s.tidx
      ~pa:c.pa
      ~rb:c.rb
      a32x
      bx
  in
  (* a port item W refuses (replay, below) cancels its thread's X *)
  let vx = s.vx &: ~:(replay &: (s.tidw ==: s.tidx))
  and tidx = s.tidx in
  let fl = pick flags tidx in
  let z = bit fl 0
  and cf = bit fl 1
  and nf = bit fl 2
  and pf = bit fl 3 in
  let a = mux2 (lsb c.pa) (select a32x 31 16) (select a32x 15 0) in
  let bop = mux2 c.use_imm c.imm bx in
  let pbit l = pmux c.port (bits_lsb l) ~default:gnd in
  let pword l = pmux c.port (split_lsb ~part_width:16 l) ~default:(zero 16) in
  (* a pseudo-port 24 + k: cond entry k (Bisa section 1) *)
  let is_c = select c.port 4 3 ==:. 3 in
  let c_k = select c.port 2 0 in
  let c_level_x = mux c_k (bits_lsb i.c_level)
  and c_fired_x = mux c_k (bits_lsb i.c_fired) in
  let cin_cnt = is_c &: bit c.p_flags 1 (* CIN cnt: the pf keep bit *) in
  let cond = mux c.cc [ vdd; z; ~:z; cf; ~:cf; nf; pf; ~:pf ] in
  let tr_x = pick treached tidx in
  let ev0 = ev c.src0 tr_x
  and ev1 = ev c.src1 tr_x in
  (* adder: SUB / CMP: a + ~b + 1, C = borrow; SUBC / CMPC: a + ~b + ~C *)
  let b_in = mux2 c.sub ~:bop bop |: repeat c.dbnz 16 in
  let cin = mux2 c.carry (cf ^: c.sub) c.sub in
  let sum = uresize a 17 +: uresize b_in 17 +: uresize cin 17 in
  let add_c = msb sum ^: c.sub in
  (* shift amount and mask length: constants of the word, b, or rs (nr) *)
  let nm1r = select bx 3 0 -:. 1 in
  let shk = mux c.k_src [ c.sh_k; select bop 3 0; ~:nm1r; c.sh_k ] in
  let lenm1 = mux2 c.len_nr nm1r c.sh_len in
  let mask = log_shift srl (ones 16) ~:lenm1 in
  (* right shifter (SHR SAR EXT BREV, IN's alignment): {x, 0} >> k, the
     bit below the result is C (the last bit out) *)
  let pq = mux2 is_c i.c_q (pword i.p_q) in
  let xr = mux c.r_in [ a; reverse a; pq; reverse pq ] in
  let r18 = log_shift sra ((c.sar &: msb xr) @: xr @: gnd) shk in
  let right = select r18 16 1 &: mask
  and right_c = lsb r18 in
  (* left shifter (SHL, INS): {0, x} << k, the bit above is C *)
  let l17 = log_shift sll (gnd @: (a &: mask)) shk in
  let left16 = sel_bottom l17 16 in
  let ins_rng =
    let top = uresize shk 5 +: uresize lenm1 5 in
    concat_lsb (List.init 16 ~f:(fun j -> (shk <=:. j) &: (top >=:. j)))
  in
  let left = mux2 c.ins (bx &: ~:ins_rng |: left16) left16 in
  let pin_lvl = ~:(pbit i.p_watch) in
  let bitv = mux c.bsrc [ cond; ev0; pin_lvl; gnd ] in
  let parity = List.reduce_exn (bits_lsb a) ~f:( ^: ) in
  let alu_res =
    mux
      c.alu
      [ select sum 15 0
      ; a &: bop
      ; a |: bop
      ; a ^: bop
      ; a &: ~:bop
      ; left
      ; right
      ; a
      ; bop
      ; mux2 (mux2 c.sel_c cf z) a bop
      ; uresize bitv 16
      ; uresize parity 16
      ]
  in
  let alu_c =
    mux2
      (c.alu ==:. Bdecode.Alu.left)
      (msb l17)
      (mux2 (c.alu ==:. Bdecode.Alu.right) right_c add_c)
  in
  let zres = alu_res ==:. 0 in
  let is_chk = c.fl_src ==:. Bdecode.Flsrc.chk in
  let hd = mux c.ch (bits_lsb i.ch_has_data)
  and hr = mux c.ch (bits_lsb i.ch_has_room) in
  let new_flags =
    let we k = bit c.fl_we k in
    concat_lsb
      [ mux2 (we 0) (mux2 is_chk ~:hd (mux2 c.z_chain (z &: zres) zres)) z
      ; mux2 (we 1) (mux2 is_chk hr alu_c) cf
      ; mux2 (we 2) (msb alu_res) nf
      ; mux2 (we 3) (mux2 (c.fl_src ==:. Bdecode.Flsrc.pop) ~:(i.ch_t_ok) (pbit p_event)) pf
      ]
  in
  let imm8 = uresize c.imm8 16 in
  let taken = c.br &: mux2 c.dbnz (a <>:. 1) (mux c.cmpi [ cond; a ==: imm8; a <>: imm8; a <: imm8 ]) in
  let is_p k = c.p_op ==:. k in
  let is_ch k = c.ch_op ==:. k in
  let p_item = is_p Bdecode.Pop.out |: is_p Bdecode.Pop.at |: is_p Bdecode.Pop.drive in
  let txr_x = is_c |: pbit i.p_txr
  and rxv_x = mux2 is_c c_fired_x (pbit i.p_rxv) in
  (* OUTC (POP + OUT): the pop leaves at the end of X, the item in W; if
     the port refuses the item in W (replay), the popped word is kept in a
     one-entry stash for its thread, whose replayed OUTC sends it without
     popping. While the stash is taken (or being taken in this cycle by a
     refusal in W), the other threads' OUTCs block. *)
  let w_outc = wire 1 in
  let stash_v = wire 1
  and stash_tid = wire tbits
  and stash_d = wire 16 in
  let outc = is_p Bdecode.Pop.out &: c.fused in
  let mine = stash_v &: (stash_tid ==: tidx) in
  let stash_other = (stash_v &: ~:mine) |: (replay &: w_outc) in
  let outc_pop_ok = txr_x &: ~:mine &: ~:stash_other in
  (* the thread's channel request (to Bchan; t_ok comes back): a fused op
     only asks when its port condition holds, so a refused port never
     moves a pointer *)
  let ch_pop_x = vx &: is_ch Bdecode.Chop.pop &: (~:(c.fused) |: outc_pop_ok) in
  let ch_push_x = vx &: is_ch Bdecode.Chop.push &: (~:(c.fused) |: rxv_x) in
  let blocked =
    (p_item &: ~:txr_x)
    |: (is_p Bdecode.Pop.in_ &: ~:rxv_x &: ~:cin_cnt)
    |: (is_p Bdecode.Pop.cfg &: pbit i.p_busy)
    |: (is_ch Bdecode.Chop.push &: ~:(i.ch_t_ok))
    |: (is_ch Bdecode.Chop.pop &: ~:(c.nowait) &: ~:(c.fused &: mine) &: ~:(i.ch_t_ok))
    |: (outc &: ~:mine &: stash_other)
    |: (c.wait &: ~:ev0 &: ~:ev1)
  in
  let go = vx &: ~:blocked in
  let lr_x = pick lr tidx in
  let pc1 = pcx +:. 1 in
  let npc =
    mux2
      (c.wait &: ~:ev0 &: ev1)
      c.target
      (mux2 blocked pcx (mux2 (taken |: c.call) c.target (mux2 c.ret lr_x pc1)))
  in
  let t_x = pick tt tidx in
  (* context writes: X (end of X) and the host (wins). PC, running, done,
     failed, err and the armed bits are flops; flags, T, LR and the ~on
     sources / vectors are latch words, one bank (data flop) per field
     shared by the threads: only thread tidx writes them, at the end of X. *)
  let fl_bank = bank ~name:"ctx_flags_d" ~clock:i.clock ~reset:i.reset new_flags in
  let t_bank =
    bank ~name:"ctx_t_d" ~clock:i.clock ~reset:i.reset (mux2 c.sett a (mux2 c.addt_now time t_x +: bop))
  in
  let lr_bank = bank ~name:"ctx_lr_d" ~clock:i.clock ~reset:i.reset pc1 in
  let src_bank = bank ~name:"ctx_on_src_d" ~clock:i.clock ~reset:i.reset c.on_src in
  let vec_bank = bank ~name:"ctx_on_vec_d" ~clock:i.clock ~reset:i.reset c.target in
  (* D accepts or rejects (Hz.reject) its instruction; only an
     accepted one goes on to X. [pc] (see F) moves past it when accepted,
     to X's next PC when X redirects (a branch taken, CALL, RET, a WAIT's
     jump, a blocked op: retried), and back to a W-refused port item. A
     redirect or a replay cancels the thread's younger D and F. *)
  let redirect = blocked |: taken |: c.call |: c.ret |: (c.wait &: ~:ev0) |: c.done_ |: c.fail in
  let same_x t = vx &: (tidx ==: t) in
  let poison t = (same_x t &: redirect) |: (replay &: (s.tidw ==: t)) in
  let rejected = Hz.reject ~src:(Hz.reads ctl) ~x:c ~in_x:(same_x s.tidd) ctl in
  let d_ok = s.vd &: ~:rejected in
  accept_d <== (d_ok &: ~:(poison s.tidd));
  next_d <== pcd +:. 1;
  (* the address path leaves out [poison]: a poisoned D's thread does not
     issue in F either *)
  advance <== (d_ok &: (s.tidd ==: tidf));
  (* a port / channel op in W that went (its effect is seen next cycle) *)
  let w_port = r (go &: Hz.port_op c) in
  fire_ok
  <== (~:(advance &: Hz.port_op ctl) &: ~:(same_x tidf &: Hz.port_op c) &: ~:(w_port &: (s.tidw ==: tidf)));
  allow_f
  <== (~:(poison tidf)
       &: ~:(advance &: (Hz.control ctl |: fired))
       &: ~:(same_x tidf &: (Hz.control c |: firex)));
  List.iteri (List.zip_exn pc running) ~f:(fun t (pc_t, run_t) ->
    let x = vx &: (tidx ==:. t) in
    let xg = x &: go in
    let start = host_t 1 t
    and stop = host_t 2 t in
    pc_t
    <== r
          (mux2
             start
             (sel_bottom b.wdata 4 @: pc_lo)
             (mux2
                (replay &: (s.tidw ==:. t))
                replay_pc
                (mux2 (x &: redirect) npc (mux2 (accept_d &: (s.tidd ==:. t)) next_d pc_t))));
    run_t <== r (mux2 start vdd (mux2 stop gnd (run_t &: ~:(xg &: (c.done_ |: c.fail)))));
    let d = List.nth_exn done_ t
    and f = List.nth_exn failed t
    and e = List.nth_exn err t in
    d <== r (mux2 start gnd (d |: (xg &: c.done_)));
    f <== r (mux2 start gnd (f |: (xg &: c.fail)));
    e <== r ~enable:(xg &: c.fail) c.imm8;
    let fl_t = List.nth_exn flags t in
    fl_t <== word fl_bank ~en:xg;
    List.nth_exn tt t <== word t_bank ~en:(xg &: (c.sett |: c.addt));
    List.nth_exn t_wr t <== (xg &: (c.sett |: c.addt));
    List.nth_exn lr t <== word lr_bank ~en:(xg &: c.call);
    for k = 0 to on_entries - 1 do
      let armed = List.nth_exn (List.nth_exn on_armed k) t in
      let set = xg &: c.on &: (c.on_k ==:. k) in
      let clr = (xg &: c.off &: bit c.imm k) |: (x &: firex &: (fire_kx ==:. k)) in
      armed <== r (~:start &: mux2 set vdd (armed &: ~:clr));
      List.nth_exn (List.nth_exn on_src k) t <== word src_bank ~en:set;
      List.nth_exn (List.nth_exn on_vec k) t <== word vec_bank ~en:set
    done);
  (* memory and channels (requests leave at the end of X) *)
  let page = pick pages tidx in
  let imm10 = sel_bottom c.imm 10 in
  let direct = mux2 c.mem_x (sel_bottom a 10 +: imm10) ((page @: zero 4) +: imm10) in
  let ch_req = is_ch Bdecode.Chop.push |: is_ch Bdecode.Chop.pop in
  let mem_addr = mux2 ch_req i.ch_t_addr direct in
  (* yield (1P packages with the "yield" token, F3): the request is only
     an op that goes (a blocked one, and an OUTC replayed from its stash,
     which pops nothing, leave the port to the host); else as 2P *)
  let yield = Poly.(pkg.data_sram = Chip_pkg.Pkg.One_port) && Chip_pkg.Pkg.has pkg "yield" in
  let mem_ren = go &: (c.mem_ld |: if yield then ch_pop_x else is_ch Bdecode.Chop.pop) in
  let mem_wen = go &: (c.mem_st |: if yield then ch_push_x else is_ch Bdecode.Chop.push) in
  (* 1P packages (bchip.ml): X holds a data SRAM op, blocked or not (the
     host's arbiter; no path through the channels' t_ok); with yield, an
     op that goes (through t_ok: data1p's t_req is then late) *)
  let mem_req =
    if yield
    then mem_ren |: mem_wen
    else if Poly.(pkg.data_sram = Chip_pkg.Pkg.One_port)
    then vx &: (c.mem_ld |: c.mem_st |: ch_req)
    else gnd
  in
  (* PUSH: rd (the B read); INC: IN's aligned result *)
  let mem_din = mux2 c.fused alu_res bx in
  (* ports: the instruction's fields are registered at the end of X; W
     translates them into one Tport bus command (tport.ml section 2,
     Bisa section 2):
       OUT    ITEM, f = {pf, n - 1} (pf = f[10:4]), wd = r, or with msb
              the low n bits of r reversed (here, in W); n - 1 from the
              word or rs - 1 (nr, in X)
       OUTC   the same, wd = the popped word (the data SRAM's output in
              W), or the stash's
       AT     only the delay segment, holding the pin's level and drive,
              count T - w - 3 (w: this W cycle)
       DRV    ITEM segment, last, count 1: level 0 low, 1 high, 2 released
       PCFG   CFG, f = {sub, reg} (f[8:2], f[1:0]), wd = r
       PSTAT  CLR of the flags it read in X
       PABORT STOP
     IN / INC take the result with rd in W. An item that finds txr = 0 in
     W (it was 1 in X) is not accepted by the port; it replays. *)
  let pflags = split_lsb ~part_width:Tport.nflags i.p_flags in
  let fl_x = pmux c.port pflags ~default:(zero Tport.nflags) in
  (* a port command in W; on a pseudo-port also CIN (its CLR) *)
  let p_cmd = go &: (c.p_op <>:. Bdecode.Pop.none) &: (~:(is_p Bdecode.Pop.in_) |: (is_c &: ~:cin_cnt)) in
  let wp_v = r p_cmd
  and wp_port = r c.port
  and wp_op = r c.p_op
  and wp_n = r (mux2 c.p_nr nm1r c.p_n)
  and wp_flags = r c.p_flags
  and wp_aux = r c.p_aux
  and wp_msb = r c.p_msb
  and wp_a = r (mux2 (outc &: mine) stash_d (mux2 (c.use_imm &: (c.p_op ==:. Bdecode.Pop.cfg)) c.imm a))
  and wp_mem = r (outc &: ~:mine)
  and wp_outc = r outc
  and wp_t = r t_x
  and wp_fl = r fl_x
  and wp_pc = r pcx
  and wp_c = r is_c
  and wp_fired = r c_fired_x in
  let is_w k = wp_op ==:. k in
  let w_item = is_w Bdecode.Pop.out |: is_w Bdecode.Pop.at |: is_w Bdecode.Pop.drive in
  let at_t = is_w Bdecode.Pop.at in
  let wsel l = pmux wp_port (bits_lsb l) ~default:gnd in
  let fw = Tport.f_width in
  let fb k = of_int ~width:fw (1 lsl k) in
  (* AT's and DRV's segments count cycles, whatever the port's tick (f_raw) *)
  let seg_f ~lvl ~drv ~last =
    fb Tport.f_seg
    |: fb Tport.f_raw
    |: mux2 last (fb Tport.f_last) (zero fw)
    |: mux2 lvl (fb Tport.f_keep) (zero fw)
    |: mux2 drv (fb Tport.f_tx) (zero fw)
  in
  (* the @T guard (H3): the delay d = T - w - 3 (w this cycle) is exact for
     2 <= d <= 4095 (T - w in 5..4098) on an idle port: the segment is
     in the port's buffer at w + 1, so the next item is accepted at w + 2
     at the earliest, the latest it can be for a segment of 2 (tport
     section 3, successor due; rev-tport 5: d = 1 lands a cycle late).
     Otherwise the segment is still written, marked f_late (the port sets
     its sticky flag late): d <= 1 (T is past or too near) saturates to
     1, the next item starts as soon as it can; 4096 <= d < 2^15
     saturates to 4095; a busy port queues it as it is. *)
  let delay = wp_t -: time -:. 3 in
  let d_past = msb delay |: (select delay 15 1 ==:. 0) in
  let d_far = ~:(msb delay) &: (select delay 14 Tport.default.w <>:. 0) in
  let at_late = d_past |: d_far |: wsel i.p_busy in
  let delay =
    mux2 d_past (of_int ~width:16 1) (mux2 d_far (of_int ~width:16 ((1 lsl Tport.default.w) - 1)) delay)
  in
  let item_f =
    mux2
      at_t
      (seg_f ~lvl:(wsel i.p_lvl) ~drv:(wsel i.p_drv) ~last:gnd |: mux2 at_late (fb Tport.f_late) (zero fw))
      (mux2
         (is_w Bdecode.Pop.drive)
         (seg_f ~lvl:(bit wp_aux 0) ~drv:~:(bit wp_aux 1) ~last:vdd)
         (uresize (wp_flags @: wp_n) fw))
  in
  let word = mux2 wp_mem i.mem_dout wp_a in
  let wd_item = mux2 wp_msb (log_shift srl (reverse word) ~:wp_n) word in
  (* the cond unit's command (Bisa section 1): PCFG aux -> CFG fld / SFLG
     / PAD / CLR, wd = r; PSTAT: CLR of fired k if it read 1; CIN: CLR of
     fired k; PABORT: CLR of fired k and counter k *)
  let ck1 = binary_to_onehot (select wp_port 2 0) in
  let aux_is k = wp_aux ==:. k in
  let cfg_w = is_w Bdecode.Pop.cfg in
  let c_valid =
    mux2 cfg_w
      ((wp_aux <:. 4) |: aux_is Bisa.ca_sflg |: aux_is Bisa.ca_pad |: aux_is Bisa.ca_clr)
      (is_w Bdecode.Pop.stat |: is_w Bdecode.Pop.in_ |: is_w Bdecode.Pop.abort)
  in
  let c_op =
    let k = of_int ~width:2 in
    mux2 cfg_w
      (mux2 (wp_aux <:. 4) (k Cond.op_cfg) (mux2 (aux_is Bisa.ca_sflg) (k Cond.op_sflg) (mux2 (aux_is Bisa.ca_pad) (k Cond.op_pad) (k Cond.op_clr))))
      (k Cond.op_clr)
  in
  let c_wd =
    mux2 cfg_w wp_a
      (mux2 (is_w Bdecode.Pop.abort) (ck1 @: ck1) (zero 8 @: mux2 (is_w Bdecode.Pop.stat &: ~:wp_fired) (zero 8) ck1))
  in
  let p_wd = mux2 wp_c c_wd (mux2 at_t delay (mux2 (is_w Bdecode.Pop.drive) (of_int ~width:16 1) wd_item)) in
  let p_op =
    let k = of_int ~width:2 in
    mux2
      (is_w Bdecode.Pop.cfg)
      (k Tport.op_cfg)
      (mux2 (is_w Bdecode.Pop.stat) (k Tport.op_clr) (mux2 (is_w Bdecode.Pop.abort) (k Tport.op_stop) (k Tport.op_item)))
  in
  let p_f =
    mux2
      (is_w Bdecode.Pop.cfg)
      (uresize (wp_flags @: sel_bottom wp_n 2) fw)
      (mux2 (is_w Bdecode.Pop.stat) (uresize wp_fl fw) item_f)
  in
  let p_wr = mux2 (wp_v &: ~:wp_c) (sel_bottom (binary_to_onehot wp_port) ports) (zero ports) in
  (* named for tools/fuzz/isa's port bus tap (names only) *)
  let p_wr = p_wr -- "port_wr" and p_op = p_op -- "port_op" and p_f = p_f -- "port_f" and p_wd = p_wd -- "port_wd" in
  let c_wr = wp_v &: wp_c &: c_valid in
  replay <== ((wp_v &: ~:wp_c &: w_item &: ~:(wsel i.p_txr)) -- "port_replay");
  replay_pc <== wp_pc;
  w_outc <== (wp_v &: wp_outc);
  (* the OUTC stash: taken by a refused OUTC in W, freed when its thread
     next completes an op in X (the replayed OUTC, which sends it; or
     whatever an ~on vector runs instead: the word is then dropped) or is
     started / stopped by the host *)
  let stash_set = replay &: w_outc in
  let host_ss =
    List.fold (List.init threads ~f:Fn.id) ~init:gnd ~f:(fun acc t ->
      acc |: ((host_t 1 t |: host_t 2 t) &: (stash_tid ==:. t)))
  in
  let stash_clr = (vx &: go &: (tidx ==: stash_tid)) |: host_ss in
  stash_v <== r (stash_set |: (stash_v &: ~:stash_clr));
  stash_tid <== r ~enable:stash_set s.tidw;
  stash_d <== r ~enable:stash_set word;
  let p_rd = r (mux2 (go &: is_p Bdecode.Pop.in_) (sel_bottom (binary_to_onehot c.port) ports) (zero ports)) in
  (* X result and CRC steps 1-4. CRC: wide, the state is rd:rd+1 (32
     bits); narrow, rd alone, placed in the 32-bit engine MSB-aligned (msb)
     or LSB-aligned (lsb, reversed to the top), with the poly entry's low
     half cleared *)
  (* PSTAT: {late 7, busy 6, rxv 5, txr 4, flags 3:0}; a pseudo-port's:
     {0, 0, fired, level, 0} (p_busy, p_flags read 0 past port 19) *)
  let status =
    uresize (bit fl_x Tport.fl_late @: pbit i.p_busy @: rxv_x @: mux2 is_c c_level_x txr_x @: sel_bottom fl_x 4) 16
  in
  let res16 = mux c.res [ alu_res; time; status; alu_res ] in
  let lsbm = bit c.imm Bisa.F.c_lsb
  and nm1 = select c.imm 2 0 in
  let poly = mux (select c.imm 6 5) polys in
  let poly = mux2 c.crc_wide poly (select poly 31 16 @: zero 16) in
  let s32 = mux2 c.crc_wide a32x (mux2 lsbm (zero 16 @: a) (a @: zero 16)) in
  let s0 = mux2 lsbm (reverse s32) s32 in
  let byte = mux2 (bit c.imm Bisa.F.c_hi) (select bx 15 8) (select bx 7 0) in
  let byte = mux2 lsbm (reverse byte) byte in
  let s4 = crc_steps ~from:1 ~to_:4 ~state:s0 ~poly ~byte ~nm1 in
  (* ---- W ---- *)
  let w_we = r (go &: (c.wr |: c.crc)) in
  let w_pairw = r (c.crc &: c.crc_wide) in
  let w_reg = r c.rd in
  let w_src =
    r (mux2 (c.nowait &: ~:(i.ch_t_ok)) (of_int ~width:2 Bdecode.Wsrc.zero) c.wsrc)
  in
  let w_res = r res16 in
  w_res_fwd <== w_res;
  w_early <== ~:((w_src ==:. Bdecode.Wsrc.mem) |: (w_src ==:. Bdecode.Wsrc.crc));
  let w_s4 = r s4
  and w_poly = r poly
  and w_byte = r byte
  and w_nm1 = r nm1
  and w_lsbm = r lsbm in
  let s8 = crc_steps ~from:5 ~to_:8 ~state:w_s4 ~poly:w_poly ~byte:w_byte ~nm1:w_nm1 in
  let crc_out = mux2 w_lsbm (reverse s8) s8 in
  let crc16 = mux2 w_lsbm (select crc_out 15 0) (select crc_out 31 16) in
  let tidw = s.tidw in
  w_lo <== (w_we &: (w_pairw |: ~:(lsb w_reg)));
  w_hi <== (w_we &: (w_pairw |: lsb w_reg));
  w_pair <== (tidw @: select w_reg 2 1);
  w_data
  <== mux
        w_src
        [ w_res @: w_res; i.mem_dout @: i.mem_dout; mux2 w_pairw crc_out (crc16 @: crc16); zero 32 ];
  (* host read back (registered) *)
  let bits_of l = uresize (concat_lsb l) 8 in
  let tsel = select (off -:. 0x10) 4 2 in
  let thread_reg =
    mux
      (sel_bottom off 2)
      [ uresize (pick failed tsel @: pick done_ tsel @: pick running tsel) 8
      ; pick err tsel
      ; select (pick pc tsel) 7 0
      ; uresize (select (pick pc tsel) 11 8) 8
      ]
  in
  let thread_reg = if threads = 8 then thread_reg else mux2 (tsel <:. threads) thread_reg (zero 8) in
  let byte_of w k = select w ((8 * k) + 7) (8 * k) in
  let ctrl_rd =
    let in_ lo hi = (off >=:. lo) &: (off <:. hi) in
    List.fold
      ~init:(zero 8)
      [ in_ 0 4, mux (sel_bottom off 2) (List.init 4 ~f:(byte_of s.staged))
      ; in_ 4 5, uresize s.tpend 8
      ; in_ 5 6, uresize pw_pend 8
      ; in_ 8 9, bits_of running
      ; in_ 9 10, bits_of done_
      ; in_ 10 11, bits_of failed
      ; in_ 0x10 0x30, thread_reg
      ; in_ 0x40 (0x40 + threads), uresize (mux (sel_bottom off 3) pages) 8
      ; ( in_ 0x50 0x60
        , mux (sel_bottom off 2) (List.init 4 ~f:(fun j -> byte_of (mux (select off 3 2) polys) j)) )
      ]
      ~f:(fun acc (cnd, v) -> mux2 cnd v acc)
  in
  ( { rdata = r (mux2 ctrl ctrl_rd (zero 8))
  ; prog_addr
  ; prog_ren = fetch
  ; prog_wen = prog_write
  ; prog_din = pw_data
  ; mem_addr
  ; mem_ren
  ; mem_wen
  ; mem_din
  ; mem_req
  ; ch_push = ch_push_x
  ; ch_pop = ch_pop_x
  ; ch_sel = c.ch
  ; ch_cur = (if Bchan.cursor then mux2 (go &: is_ch Bdecode.Chop.chk) (select c.imm 1 0) (zero 2) else zero 2)
  ; p_wr
  ; p_op
  ; p_f
  ; p_wd
  ; p_rd
  ; c_wr
  ; c_op
  ; c_k = select wp_port 2 0
  ; c_fld = select wp_aux 2 0
  ; c_rsel = c_k
  ; c_rcnt = cin_cnt
  ; c_rd = vx &: is_c &: is_p Bdecode.Pop.in_
  ; tbase = time
  ; running = concat_lsb running
  ; dbg_issue = s.issue
  ; dbg_tid = s.tid
  ; dbg_wb = w_lo |: w_hi
  ; dbg_wb_tid = tidw
  ; dbg_wb_pair = select w_reg 2 1
  ; dbg_wb_lo = w_lo
  ; dbg_wb_hi = w_hi
  ; dbg_wb_data = w_data
  }
  , { pr_issue = s.issue
    ; pr_tid = s.tid
    ; pr_vd = s.vd
    ; pr_tidd = s.tidd
    ; pr_vx = s.vx
    ; pr_tidx = s.tidx
    ; pr_vw = s.vw
    ; pr_tidw = s.tidw
    ; pr_pc = pc
    ; pr_lr = lr
    ; pr_flags = flags
    ; pr_tt = tt
    ; pr_running = running
    ; pr_done = done_
    ; pr_failed = failed
    ; pr_err = err
    ; pr_on_armed = on_armed
    ; pr_on_src = on_src
    ; pr_on_vec = on_vec
    ; pr_treached = treached
    ; pr_regs = List.concat_map rf_pairs ~f:(fun (lo, hi) -> [ lo; hi ])
    ; pr_pages = pages
    ; pr_polys = polys
    ; pr_time = time
    ; pr_stash_v = stash_v
    ; pr_stash_tid = stash_tid
    ; pr_stash_d = stash_d
    ; pr_stash_other = stash_other
    ; pr_host_start = List.init threads ~f:(fun t -> host_t 1 t)
    ; pr_host_stop = List.init threads ~f:(fun t -> host_t 2 t)
    ; pr_vx_go = vx
    ; pr_pcx = pcx
    ; pr_firex = firex
    ; pr_fire_kx = fire_kx
    ; pr_w_lo = w_lo
    ; pr_w_hi = w_hi
    ; pr_w_pair = w_pair
    ; pr_w_data = w_data
    ; pr_replay = replay
    ; pr_pcd = pcd
    ; pr_fired_d = fired
    } )
;;

let create i = fst (create_probed i)
