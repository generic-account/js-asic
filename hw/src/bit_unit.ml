(* The engine's bit unit (isa.ml sections 5, 6, 10): runs a line's
   transfers bit by bit from the items the core pushes.

   Structure (one transfer at a time, one line slot active):
   - config: line slots, contexts, CRC configs (Bit_config layouts), byte
     registers written over the host bus while idle (no reset: the host
     writes them before use); a slot's TP is a union by TIM;
   - queue: 2 items (q0 current, q1 queued); an item is set up as it
     becomes current (its X read on port A, counts, regions begun); at most
     one set-up a cycle, so at most two completions a cycle (a read's and
     a zero-bit item's);
   - grid: one timing engine for the active line (period, clocked,
     clocked_by, pulses) giving the bit's classify point (its change, or
     our clock's first edge), tx change, Manchester middle and read point;
     reads timed by our own edge are seen 3 cycles later (a 3-stage pipe);
     clocked_by slots keep their edge monitors between transfers;
   - walker: classifies the next bit of the current item at its classify
     point (stuff bit, chars start / parity / stop, data bit of the kind,
     or a trailing added bit), into a one-deep descriptor (the DSL keeps r
     of a bit <= the next bit's D); a theirs bit whose item is current only
     by its read is classified at the read (bypass);
   - reader: at r takes the pin(s) (NRZ, NRZI, Manchester, pulses), does
     the item's and the regions' work (DATA words on W and zero tags,
     stream pushes, EXPECT, CHECK, HUNT, chars parity / stop, stuffing
     errors, monitor, arbitration loss), completes the item;
   - CRC (crc.ml, one op a cycle through a 4-bit lane serializer), parity,
     stuffing run, chars position; regions begin at S and as their first
     item becomes current;
   - streams: AV latched at each read; takes at the word's first bit's D
     (strobed at D+1), commit when the transfer retires, rewind on an
     event, cut, stop or loss;
   - UD (until): loaded by a header push, watched from S, COUNT on W and
     OK on a flag port at E;
   - pins: tx lanes and our clock, owned from the bit unit's first change
     until a later PD commit.

   [Bit_if] is the bit unit's own view of the port to the core: every
   signal it needs, named from the bit unit's side. *)
open! Base
open Hardcaml
open Signal

let k_data = 0
let k_const = 1
let k_skip = 2
let k_stream = 3
let k_until = 4
let k_check = 5
let k_hunt = 6

(* descriptor kinds *)
let b_data = 0
let b_stuff = 1
let b_start = 2
let b_par = 3
let b_stop = 4
let b_skip = 5

(* engine modes *)
let m_idle = 0
let m_run = 1
let m_wait = 2
let m_rest = 3
let m_p2 = 4
let m_p2w = 5
let m_p1w = 6
let m_hold = 7

module type Config = sig
  val p : Isa.params

  (* byte offsets of the three tables on the config bus *)
  val line_at : int
  val context_at : int
  val crc_at : int
end

(* A bit descriptor: what the walker decided for a bit, used at its read. *)
type desc =
  { kind : Signal.t (* 3: b_* *)
  ; ours : Signal.t (* this side drives it *)
  ; asrd : Signal.t (* its value is taken as read *)
  ; rdp : Signal.t (* this side reads the pin (r is our edge + 3 on our grid) *)
  ; vals : Signal.t (* 4: sent value per lane, lane 0 first *)
  ; exh : Signal.t (* the item's data is exhausted after it *)
  ; wlast : Signal.t (* the last data bit of a 16-bit word / stream word *)
  ; q : Signal.t (* 8: the data bit's index *)
  ; clast : Signal.t (* a character's last stop bit *)
  ; nk : Signal.t (* 3: bits in this bit time (lanes) *)
  }

let desc_fields d = [ d.kind; d.ours; d.asrd; d.rdp; d.vals; d.exh; d.wlast; d.q; d.clast; d.nk ]

(* What a read does, from one descriptor. *)
type rres =
  { fv : Signal.t
  ; comp : Signal.t
  ; srun_a : Signal.t
  ; sval_a : Signal.t
  ; loss : Signal.t
  ; leaf : Signal.t
  ; mon_e : Signal.t
  ; reg_e : Signal.t
  ; s_push : Signal.t
  ; s_over : Signal.t
  ; s_dest : Signal.t
  ; hwin_n : Signal.t
  ; hcnt_n : Signal.t
  ; par_rd : Signal.t
  ; par_good : Signal.t
  ; stop_rd : Signal.t
  ; rv : Signal.t
  ; wend : Signal.t (* a stream / until word's last read (after its added bits) *)
  ; owed_n : Signal.t (* next w_owed *)
  }

let desc_of_list = function
  | [ kind; ours; asrd; rdp; vals; exh; wlast; q; clast; nk ] -> { kind; ours; asrd; rdp; vals; exh; wlast; q; clast; nk }
  | _ -> assert false

let dmux c a b = desc_of_list (List.map2_exn (desc_fields a) (desc_fields b) ~f:(fun x y -> Signal.mux2 c x y))

module Make (C : Config) = struct
  let p = C.p
  let () = if p.queue <> 2 then Isa.err "Bit_unit: a queue of %d (2 only)" p.queue
  let rb = p.reg_bits
  let fb = Isa.flag_bits p
  let pcb = p.pc_bits
  let pb = Bit_config.pin_bits p
  let chb = Isa.clog2 p.channels
  let tb = p.timer_bits
  let nsrc = Isa.source_count p
  let cb = Isa.cond_bits p
  let lfs = Bit_config.line_fields p
  let cfs = Bit_config.context_fields p
  let kfs = Bit_config.crc_fields p
  let line_stride = Bit_config.stride lfs
  let context_stride = Bit_config.stride cfs
  let crc_stride = Bit_config.stride kfs
  let top = Isa.top p
  let fnone = Isa.flag_none p

  module Bit_if = struct
    module I = struct
      type 'a t =
        { clock : 'a
        ; clear : 'a
        ; bus_addr : 'a [@bits 16] (* config writes (host, idle) *)
        ; bus_wdata : 'a [@bits 8]
        ; bus_write : 'a
        ; word : 'a [@bits Isa.word_bits] (* the core's current word and pc *)
        ; pc : 'a [@bits p.pc_bits]
        ; push : 'a (* the ITEM [word] acts (not gated by an event) *)
        ; finish : 'a (* a word S1 holds is current *)
        ; s2 : 'a (* a word S2 holds is current *)
        ; cut : 'a
        ; stop : 'a (* the end cycle X *)
        ; step : 'a (* a timed step that is not a transfer reaches S *)
        ; rf_a : 'a [@bits 16] (* port A at rf_a_addr (a tagged word reads 0) *)
        ; rf_a1 : 'a [@bits 16] (* A's window: rf_a_addr + 1 *)
        ; rf_b : 'a [@bits 16]
        ; flags : 'a [@bits p.flags] (* FL as seen *)
        ; sources : 'a [@bits Isa.source_count p] (* condition sources in t *)
        ; cp : 'a list [@length p.copies] [@bits 16]
        ; pin_level : 'a [@bits p.pins] (* seen *)
        ; pin_od : 'a [@bits p.pins] (* pin table OD *)
        ; pd_commit : 'a [@bits p.pins] (* a PD commit drives the pin in t *)
        ; drive_value : 'a [@bits p.pins] (* the core's own drives (a fresh NRZI send's level) *)
        ; drive_enable : 'a [@bits p.pins]
        ; ch_avail : 'a [@bits p.channels] (* a word at the cursor (from_host) *)
        ; ch_room : 'a [@bits p.channels] (* room for a word (to_host) *)
        ; ch_data : 'a list [@length p.channels] [@bits 16] (* the cursor word's entry [ch_entry] *)
        ; ch_wb : 'a list [@length p.channels] [@bits 8] (* WB (word bits - 1) *)
        }
      [@@deriving hardcaml]
    end

    module O = struct
      type 'a t =
        { room : 'a
        ; continues : 'a
        ; released : 'a
        ; active : 'a
        ; hs_done : 'a
        ; ev : 'a
        ; vector : 'a [@bits p.pc_bits]
        ; rf_a_addr : 'a [@bits p.reg_bits]
        ; rf_b_addr : 'a [@bits p.reg_bits]
        ; rf_we : 'a
        ; rf_waddr : 'a [@bits p.reg_bits]
        ; rf_wdata : 'a [@bits 16]
        ; tag : 'a
        ; tag_lo : 'a [@bits p.reg_bits]
        ; tag_n : 'a [@bits 5]
        ; fl0_we : 'a
        ; fl0_addr : 'a [@bits Isa.flag_bits p]
        ; fl0_data : 'a
        ; fl1_we : 'a
        ; fl1_addr : 'a [@bits Isa.flag_bits p]
        ; fl1_data : 'a
        ; ch_take : 'a [@bits p.channels]
        ; ch_commit : 'a [@bits p.channels]
        ; ch_rewind : 'a [@bits p.channels]
        ; ch_push : 'a [@bits p.channels]
        ; ch_push_data : 'a [@bits 16]
        ; ch_entry : 'a [@bits 4] (* the entry of a sent stream word read (ch_data) *)
        ; ovf : 'a [@bits p.channels]
        ; unf : 'a [@bits p.channels]
        ; pin_own : 'a [@bits p.pins]
        ; pin_value : 'a [@bits p.pins]
        ; pin_enable : 'a [@bits p.pins]
        }
      [@@deriving hardcaml]
    end
  end

  module I = Bit_if.I
  module O = Bit_if.O

  (* Internal signals the properties and tests look at. *)
  type monitor =
    { q_n : Signal.t
    ; h_set : Signal.t
    ; d_v : Signal.t
    ; d_ours : Signal.t
    ; d_exh : Signal.t
    ; pend : Signal.t
    ; cls : Signal.t (* the grid's classify point *)
    ; cls_w : Signal.t (* a bit classified *)
    ; txc : Signal.t
    ; r_now : Signal.t
    ; bypass : Signal.t
    ; comp_rd : Signal.t
    ; comp_su : Signal.t
    ; take_now : Signal.t (* channels: a take decided (strobed next cycle) *)
    ; av_take : Signal.t (* channels: the AV a take decides on (a stream word's, at its first bit) *)
    ; took : Signal.t
    ; tk_q : Signal.t
    ; q_empty_next : Signal.t
    ; drv_tx : Signal.t
    ; ck_run : Signal.t
    ; ours_bit_now : Signal.t (* an ours bit is on tx (classified, not yet followed) *)
    ; em : Signal.t
    ; cnt : Signal.t
    ; lost : Signal.t
    ; xopen : Signal.t
    ; own : Signal.t
    ; tx_lane0 : Signal.t
    ; take_pins : Signal.t (* pins: the bit unit takes the pin in t *)
    ; s_push : Signal.t (* a START pushed (the core does so once S1 is over) *)
    ; i_push : Signal.t (* an item not a START pushed (the core does so inside a transfer) *)
    ; inv : Signal.t (* internal invariants (strengthen the induction; checked in the tests) *)
    }

  let create_with_monitor ?cfg ?storage (i : _ I.t) =
    let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
    (* registers are named by part (PART__n), for the area by part *)
    let part = ref "config" and nreg = ref 0 in
    let rg ?(enable = vdd) d =
      Int.incr nreg;
      reg spec ~enable d -- Printf.sprintf "%s__%d" !part !nreg
    in
    let ( <-- ) s d = s <== rg d in
    let ofi w v = of_int ~width:w v in
    let pick idx l = match l with [ x ] -> x | _ -> mux idx l in
    let umin a b = mux2 (a <: b) a b in
    let any l = reduce ~f:( |: ) l in
    let bitsel v idx = mux idx (bits_lsb v) in
    let code_bit c = c <>:. 0 in
    let sat_inc x = mux2 (x ==: ones (width x)) x (x +:. 1) in
    let dec_sat x = mux2 (x ==:. 0) x (x -:. 1) in
    (* ---------------- configuration ---------------- *)
    part := "config";
    let bank = Storage.bank ?kind:storage ~clock:i.clock i.bus_wdata in
    let table name at n stride =
      Array.init n ~f:(fun e ->
        concat_lsb
          (List.init stride ~f:(fun b ->
             (* no reset: written by the host before use (section 7) *)
             Int.incr nreg;
             Storage.word bank ~enable:(i.bus_write &: (i.bus_addr ==:. at + (e * stride) + b)) Fn.id
             -- Printf.sprintf "%s__%d" name !nreg)))
    in
    let lines_t, ctx_t, crc_t =
      match cfg with
      | Some c -> c
      | None ->
        ( table "cfgline" C.line_at p.lines line_stride
        , table "cfgctx" C.context_at p.contexts context_stride
        , table "cfgcrc" C.crc_at p.crc_configs crc_stride )
    in
    let fld e (f : Bit_config.field) = select e (f.lo + f.width - 1) f.lo in
    let lf e n = fld e (Bit_config.line_field p n) in
    let cx e n = fld e (Bit_config.find cfs n) in
    (* a context flag: stored, or a region's parameter not 0 / a flag field
       not none *)
    let cx_on e = function
      | "stf_en" -> cx e "stf_after" <>:. 0
      | "chr_en" -> cx e "chr_stop" <>:. 0
      | "chr_oken" -> cx e "chr_ok" <>:. fnone
      | "won_en" -> cx e "won" <>:. fnone
      | n -> cx e n ==:. 1
    in
    (* a line's pin field: (enabled, the pin; 0 if none) *)
    let pin_of e n =
      let v = lf e n in
      let en = v <>:. Bit_config.pin_none p in
      en, mux2 en (uresize v pb) (zero pb)
    in
    let kx e n = fld e (Bit_config.find kfs n) in
    let ctx_of rc = pick rc (Array.to_list ctx_t) in
    let crc_of k = pick k (Array.to_list crc_t) in
    let line_of l = pick l (Array.to_list lines_t) in
    (* ---------------- word fields ---------------- *)
    let wf k w n =
      let f = Isa.field p (Isa.Item_kind k) n in
      select w (f.lo + f.width - 1) f.lo
    in
    let cm w n = wf 0 w n in
    let is_kind w k = cm w "kind" ==:. k in
    let is_item w = cm w "u" ==:. Isa.u_item in
    let leaf_vec w pc = mux2 (cm w "nx" ==:. 3) (pc +:. 1) (cm w "t") in
    (* ---------------- state ---------------- *)
    let q_n = wire 2 and q0w = wire 64 and q0p = wire pcb and q1w = wire 64 and q1p = wire pcb in
    let h_set = wire 1 in
    (* transfer *)
    let xopen = wire 1 and xsend = wire 1 and rxm = wire 1 and lost = wire 1 and ln_q = wire (Isa.clog2 p.lines) in
    let live = wire 1 in
    let l0e = wire tb and l1e = wire tb in
    (* walker *)
    let w_n = wire 16 and w_u = wire 16 and w_q = wire 8 and w_word = wire 16 and w_first = wire 1 in
    let w_done = wire 1 and w_inf = wire 1 and rest_q = wire 16 in
    let after_stop = wire 1 in
    (* regions *)
    let o_crc = wire 1 and o_par = wire 1 and o_stf = wire 1 and o_chr = wire 1 in
    let crc_sel = wire (Isa.clog2 p.crc_configs) and crc_ps = wire 1 and crc_nb = wire 6 and okw = wire 1 in
    let par_q = wire 1 and srun = wire 3 and sval = wire 1 in
    let cpos = wire 4 and cpar_w = wire 1 and cpar_r = wire 1 and chr_acc = wire 1 in
    let ck_ok = wire 1 in
    (* reader *)
    let w_owed = wire 1 in
    let acc = wire 16 and hwin = wire 16 and hcnt = wire 5 and hb = wire 32 and hb_en = wire 1 in
    let ucount = wire 16 and nrzi_tx = wire 1 and nrzi_rx = wire 1 and lastrd = wire 1 in
    (* descriptor *)
    let d_v = wire 1 and pend = wire 1 in
    let dq =
      { kind = wire 3
      ; ours = wire 1
      ; asrd = wire 1
      ; rdp = wire 1
      ; vals = wire 4
      ; exh = wire 1
      ; wlast = wire 1
      ; q = wire 8
      ; clast = wire 1
      ; nk = wire 3
      }
    in
    (* engine *)
    let em = wire 3 and cnt = wire tb and hc = wire 16 and rsy = wire 1 and first = wire 1 and took_b = wire 1 in
    let psym = wire 1 and pours = wire 1 and ptot = wire 21 in
    let prev_rx = wire 1 and prev_ck = wire 1 in
    let rpd = Array.init 3 ~f:(fun _ -> wire 1) in
    (* streams *)
    let av_q = wire p.channels and took = wire p.channels and tk_q = wire p.channels in
    (* UD *)
    let ud_v = wire 1 and ud_arm = wire 1 and ud_c = wire cb and ud_cnt = wire rb and ud_cw = wire 4 in
    let ud_ok = wire fb and ud_t = wire pcb and src_q = wire nsrc in
    let cntp_v = wire 1 and cntp_a = wire rb and cntp_d = wire 16 in
    (* pins *)
    let drv_tx = wire 1 and own = wire p.pins in
    let txl = Array.init 4 ~f:(fun _ -> wire 2) in
    let kill = i.cut |: i.stop in
    (* ---------------- the pushed word, START ---------------- *)
    let is_hd w = is_kind w k_until &: (wf k_until w "hd" ==:. 1) in
    let push_ok = i.push &: ~:kill &: (q_n <:. 2) &: is_item i.word &: ~:(is_hd i.word) in
    let hd_push = i.push &: ~:kill &: is_item i.word &: is_hd i.word in
    let word_ctx = ctx_of (cm i.word "rc") in
    let word_line = cx word_ctx "line" in
    let continues = is_item i.word &: (cm i.word "st" <>:. 0) &: live &: (word_line ==: ln_q) in
    let s_now = push_ok &: (cm i.word "st" <>:. 0) in
    let fresh = s_now &: ~:continues in
    let st_send = cm i.word "st" ==:. 1 in
    let ln_now = mux2 s_now word_line ln_q in
    (* ---------------- line config ---------------- *)
    let le = line_of ln_now in
    let tim = lf le "tim" in
    let tx_en, tx_pin = pin_of le "tx" and rx_en, rx_pin = pin_of le "rx" and ck_en, ck_pin = pin_of le "ck" in
    let lnk = uresize (lf le "ln") 3 +:. 1 in
    let idle = lf le "idle" and lsbf = lf le "ord" and cod = lf le "cod" in
    let t_per = tim ==:. 0 and t_clk = tim ==:. 1 and t_cb = tim ==:. 2 and t_pul = tim ==:. 3 in
    let nrzi = cod ==:. 1 and man = cod ==:. 2 in
    (* TP is a union by TIM: R0's bits are pulses' symbols (R1 and L1 are
       read only by period and clocked) *)
    let rt n ?(gate = vdd) base =
      let en = lf le (n ^ "_en") &: gate and two = lf le (n ^ "_two") and c = lf le (n ^ "_cp") in
      let lo = pick c i.cp in
      let hi = pick (c +:. 1) i.cp in
      let v = uresize (mux2 two (concat_msb [ hi; lo ]) (uresize lo 32)) tb in
      mux2 (en &: (v >: base)) v base
    in
    let l0_field = mux2 t_pul (uresize (lf le "read") tb) (lf le "l0") in
    let l0_now = mux2 s_now (rt "r0" ~gate:~:t_pul l0_field) l0e in
    let l1_now = mux2 s_now (rt "r1" (lf le "l1")) l1e in
    part := "rtlen";
    l0e <-- l0_now;
    l1e <-- l1_now;
    let pin_at v k = pick k (bits_lsb v) in
    let rx_lvl j = pin_at i.pin_level (rx_pin +:. j) in
    let rxl = rx_lvl 0 in
    let ckl = pin_at i.pin_level ck_pin in
    let ck_od = pin_at i.pin_od ck_pin in
    (* ---------------- queue ---------------- *)
    part := "queue";
    let hv = (q_n >:. 0) |: push_ok in
    let hw = mux2 (q_n ==:. 0) i.word q0w and hpc = mux2 (q_n ==:. 0) i.pc q0p in
    let sv = (q_n ==:. 2) |: ((q_n ==:. 1) &: push_ok) in
    let sw = mux2 (q_n ==:. 2) q1w i.word and spc = mux2 (q_n ==:. 2) q1p i.pc in
    let comp_reg = wire 1 in
    let su_head = hv &: ~:h_set in
    let su_succ = h_set &: comp_reg &: sv in
    let su = su_head |: su_succ in
    let ww = mux2 su_succ sw hw and wpc = mux2 su_succ spc hpc in
    let ctx_h = ctx_of (cm hw "rc") and ctx_w = ctx_of (cm ww "rc") in
    let kind_h = cm hw "kind" and kind_w = cm ww "kind" in
    let s_cyc = s_now in
    (* ---------------- regions at set-up ---------------- *)
    part := "regions";
    let has n = cx_on ctx_w n in
    let closed_crc_q = wire 1 and closed_par_q = wire 1 in
    let comp_reg_chk par = comp_reg &: (cm hw "kind" ==:. k_check) &: (wf k_check hw "par" ==:. par) in
    let closed_crc = closed_crc_q |: comp_reg_chk 0 and closed_par = closed_par_q |: comp_reg_chk 1 in
    let o_eff o closed = ~:s_cyc &: o &: ~:closed in
    let st_crc = su &: has "crc_en" &: ~:(o_eff o_crc closed_crc) in
    let st_par = su &: has "par_en" &: ~:(o_eff o_par closed_par) in
    let st_stf = su &: has "stf_en" &: ~:(o_eff o_stf gnd) in
    let st_chr = su &: has "chr_en" &: ~:(o_eff o_chr gnd) in
    let crc_sel_now = mux2 st_crc (cx ctx_w "crc") crc_sel in
    let ke = crc_of crc_sel_now in
    let crc_wm1 = kx ke "width_m1" in
    let crc32 n = uresize (kx ke n) 32 in
    (* ---------------- set-up values (item ww, when su) ---------------- *)
    part := "setup";
    let rxm_s = mux2 s_cyc (~:st_send) rxm in
    let x_field =
      mux kind_w [ wf k_data ww "x"; wf k_data ww "x"; wf k_skip ww "x"; wf k_stream ww "x"; wf k_data ww "x"; wf k_data ww "x"; wf k_hunt ww "x" ]
    in
    let rf_we = wire 1 and rf_waddr = wire rb and rf_wdata = wire 16 in
    (* a W write of a read word is forwarded to X (from the registered
       descriptor's read: a bypass read's word is not) *)
    let fwd_v = wire 1 and fwd_addr = wire rb and fwd_data = wire 16 in
    let fwd a v = mux2 (fwd_v &: (fwd_addr ==: a)) fwd_data v in
    let x_val = fwd x_field i.rf_a and x_hi = fwd (x_field +:. 1) i.rf_a1 in
    let x_zero = x_field ==:. top in
    let ch_w = uresize (wf k_stream ww "ch") chb in
    let ch_u = uresize (wf k_until ww "ch") chb in
    let ch_k = mux2 (kind_w ==:. k_until) ch_u ch_w in
    let wb_k = pick ch_k i.ch_wb in
    (* DATA *)
    let d_len = wf k_data ww "len" and d_n = wf k_data ww "n" in
    let d_cnt =
      mux2 (wf k_data ww "ct" ==:. 1) rest_q
        (mux2 (d_n <>:. 0) (uresize (d_n -:. 1) 16) (mux2 x_zero (ones 16) x_val))
    in
    let d_nb = umin (uresize d_len 16) d_cnt in
    let d_rest = mux2 (d_cnt >: uresize d_len 16) (d_cnt -: uresize d_len 16) (zero 16) in
    (* the rest is CT's count: what this DATA left *)
    let skip_n = mux2 (wf k_skip ww "x" ==:. top) (wf k_skip ww "n") x_val in
    let str_n = mux2 (wf k_stream ww "x" ==:. top) (wf k_stream ww "n") x_val in
    let chk_par = wf k_check ww "par" ==:. 1 in
    let chk_n = mux2 chk_par (ofi 16 1) (uresize crc_wm1 16 +:. 1) in
    let c_len = wf k_const ww "len" and c_reps = wf k_const ww "reps" in
    let msb_q w = mux2 lsbf (zero (width w)) w in
    let n0 =
      mux kind_w
        [ d_nb; uresize c_len 16 +:. 1; skip_n; uresize wb_k 16 +:. 1; uresize wb_k 16 +:. 1; chk_n; ofi 16 1 ]
    in
    let u0 = mux kind_w [ zero 16; uresize c_reps 16; zero 16; mux2 (str_n ==:. 0) (zero 16) (str_n -:. 1); zero 16; zero 16; zero 16 ] in
    let q0 =
      mux kind_w
        [ msb_q (uresize (d_len -:. 1) 8); msb_q (uresize c_len 8); zero 8; msb_q (uresize wb_k 8); msb_q (uresize wb_k 8); zero 8; zero 8 ]
    in
    let zb =
      mux kind_w [ d_nb ==:. 0; gnd; skip_n ==:. 0; str_n ==:. 0; gnd; gnd; gnd ]
    in
    let inf0 = (kind_w ==:. k_until) |: (kind_w ==:. k_hunt) in
    (* HUNT bound *)
    let h_n = wf k_hunt ww "n" in
    let h_bound =
      mux2 (wf k_hunt ww "x" ==:. top) (uresize (h_n -:. 1) 32)
        (mux2 (wf k_hunt ww "two" ==:. 1) (concat_msb [ x_hi; x_val ]) (uresize x_val 32))
    in
    let h_has = (wf k_hunt ww "x" <>:. top) |: (h_n <>:. 0) in
    (* ---------------- AV, underrun at entry ---------------- *)
    part := "streams";
    let r_now = wire 1 in
    let av_eff = mux2 (r_now |: s_cyc) i.ch_avail av_q in
    let ours_of w rxmode = (cm w "rx" ==: rxmode) &: ~:(is_kind w k_skip) in
    let loss_reg = wire 1 in
    let rxm_now = rxm_s |: loss_reg in
    let ours_w = ours_of ww rxm_now in
    let str_else_w = wf k_stream ww "else" ==:. 1 in
    let unf_entry =
      su &: is_kind ww k_stream &: ours_w &: str_else_w &: ~:zb &: ~:(pick ch_w (bits_lsb av_eff))
    in
    let hunt0 = su &: is_kind ww k_hunt &: h_has &: (h_bound ==:. 0) in
    let comp_su = su &: zb in
    (* ---------------- walker effective state ---------------- *)
    part := "walker";
    let e_n = mux2 su n0 w_n and e_u = mux2 su u0 w_u and e_q = mux2 su q0 w_q in
    let e_first = su |: w_first and e_done = mux2 su zb w_done and e_inf = mux2 su inf0 w_inf in
    let wv = (su &: ~:zb) |: (h_set &: ~:comp_reg) in
    let srun_rd = wire 3 and sval_rd = wire 1 in
    (* the reader's update (registered descriptor) applies before the walker *)
    let srun_in = mux2 st_stf (zero 3) srun_rd and sval_in = mux2 st_stf gnd sval_rd in
    let cpos_in = mux2 (st_chr |: s_now) (zero 4) cpos in
    let cpar_in = mux2 st_chr gnd cpar_w in
    let stf_after = cx ctx_w "stf_after" and stf_v = cx ctx_w "stf_val" in
    let w_stf = has "stf_en" and w_chr = has "chr_en" in
    let chr_par = cx ctx_w "chr_par" and chr_stop = cx ctx_w "chr_stop" in
    let stuff_due = w_stf &: (srun_in ==: stf_after) in
    let c_start = w_chr &: (cpos_in ==:. 0) &: ~:e_done in
    let c_par = w_chr &: (cpos_in ==:. 9) &: (chr_par <>:. 0) in
    let c_stop = w_chr &: ((cpos_in >=:. 10) |: ((cpos_in ==:. 9) &: (chr_par ==:. 0))) in
    let c_trail = w_chr &: (cpos_in >=:. 9) in
    let nobit = e_done &: ~:stuff_due &: ~:c_trail in
    let can_cls = wv &: ~:nobit in
    (* data values *)
    let qn = select e_q 3 0 in
    let lane_q j = mux2 lsbf (qn +:. j) (qn -:. j) in
    let lanes_of src = concat_lsb (List.init 4 ~f:(fun j -> bitsel src (lane_q j))) in
    let lane_mask = concat_lsb (List.init 4 ~f:(fun j -> lnk >:. j)) in
    let d_r = wf k_data ww "r" and d_fl = wf k_data ww "fl" ==:. 1 and d_inv = wf k_data ww "inv" in
    let d_widx = select e_q 7 4 in
    let rf_b_addr = uresize d_r rb +: uresize d_widx rb in
    let d_src = mux2 e_first i.rf_b w_word in
    let d_vals =
      mux2 d_fl (uresize (bitsel i.flags (uresize d_r fb)) 4) (lanes_of d_src) ^: repeat d_inv 4
    in
    let c_vals = lanes_of (wf k_const ww "value") in
    (* a stream word of k > 1 entries: entry q / 16 is read at its first
       bit; the take (AV at the word's first bit decides) strobes at the
       last entry's, the cursor held till then *)
    let s_word_begin = e_n ==: uresize wb_k 16 +:. 1 in
    let s_okq = wire 1 in
    let s_take_ok = mux2 s_word_begin (pick ch_w (bits_lsb av_eff)) s_okq in
    let s_entry = select e_q 7 4 in
    let s_last_entry = mux2 lsbf (s_entry ==: select wb_k 7 4) (s_entry ==:. 0) in
    let s_src = mux2 e_first (mux2 s_take_ok (pick ch_w i.ch_data) (zero 16)) w_word in
    let s_vals = lanes_of s_src in
    (* CRC expected bits *)
    let crc_reg = wire 32 in
    let crc_base = mux2 (crc_ps |: st_crc) (crc32 "init") crc_reg in
    let crc_sent = crc_base ^: crc32 "xor_out" in
    let crc_exp = concat_lsb (List.init 4 ~f:(fun j -> bitsel crc_sent (crc_wm1 -:. j))) in
    let par_base = mux2 st_par (cx ctx_w "par_init") par_q in
    let par_exp = par_base ^: cx ctx_w "par_xor" in
    let k_vals = mux2 chk_par (uresize par_exp 4) crc_exp in
    let data_vals = mux kind_w [ d_vals; c_vals; zero 4; s_vals; zero 4; k_vals; zero 4 ] in
    (* FL and PAR are fields of DATA and CHECK words only *)
    let nk = mux2 (w_stf |: w_chr |: (is_kind ww k_data &: d_fl) |: (is_kind ww k_check &: chk_par)) (ofi 3 1) lnk in
    let is_stuffb = stuff_due in
    let is_start = ~:stuff_due &: c_start in
    let is_parb = ~:stuff_due &: ~:c_start &: c_par in
    let is_stopb = ~:stuff_due &: ~:c_start &: ~:c_par &: c_stop in
    let is_datab = ~:stuff_due &: ~:c_start &: ~:c_par &: ~:c_stop &: ~:e_done in
    let is_skipb = is_datab &: (kind_w ==:. k_skip) in
    let cbit_par = mux2 (chr_par ==:. 2) ~:cpar_in cpar_in in
    let w_vals =
      mux2 is_stuffb (uresize ~:sval_in 4)
        (mux2 is_start (zero 4) (mux2 is_parb (uresize cbit_par 4) (mux2 is_stopb (ofi 4 1) data_vals)))
    in
    let w_kind =
      mux2 is_stuffb (ofi 3 b_stuff)
        (mux2 is_start (ofi 3 b_start)
           (mux2 is_parb (ofi 3 b_par) (mux2 is_stopb (ofi 3 b_stop) (mux2 is_skipb (ofi 3 b_skip) (ofi 3 b_data)))))
    in
    let arb_w = has "arb" and mon_w = has "mon" in
    let into_none w = mux2 (wf k_data w "fl" ==:. 1) (wf k_data w "into" ==:. fnone) (wf k_data w "into" ==:. top) in
    let w_ours = ours_w &: ~:is_skipb in
    let w_asrd = ~:ours_w |: arb_w in
    let w_rdp = ~:is_skipb &: (~:ours_w |: arb_w |: mon_w |: (is_kind ww k_data &: ~:(into_none ww))) in
    (* next state after a data bit *)
    let unit_end = e_n <=: uresize nk 16 in
    let last_unit = (e_u ==:. 0) &: ~:e_inf in
    let item_end = unit_end &: last_unit in
    let nk8 = uresize nk 8 in
    let q_step = mux2 lsbf (e_q +: nk8) (e_q -: nk8) in
    let crosses = mux2 lsbf (uresize qn 5 +: uresize nk 5 >:. 15) (uresize qn 5 <: uresize nk 5) in
    let is_word_kind = is_kind ww k_stream |: is_kind ww k_until in
    let w_wlast =
      mux2 (is_kind ww k_data) (crosses |: unit_end) (is_word_kind &: unit_end)
    in
    let n_after = mux2 unit_end (mux2 is_word_kind (uresize wb_k 16 +:. 1) (uresize c_len 16 +:. 1)) (e_n -: uresize nk 16) in
    let u_after = mux2 (unit_end &: ~:e_inf) (dec_sat e_u) e_u in
    let q_after =
      mux2 (unit_end &: is_word_kind) (msb_q (uresize wb_k 8))
        (mux2 (unit_end &: is_kind ww k_const) (msb_q (uresize c_len 8)) q_step)
    in
    let first_after = mux2 (is_kind ww k_data) crosses (is_word_kind &: (unit_end |: (is_kind ww k_stream &: crosses))) in
    let w_exh_data = item_end in
    (* a trailing added bit, or a mid-item one *)
    let trail = e_done in
    let w_exh = mux2 is_datab w_exh_data trail in
    (* chars position after the bit *)
    let cpos_after =
      mux2 is_start (ofi 4 1)
        (mux2 (is_datab &: w_chr)
           (mux2 (cpos_in ==:. 8) (mux2 (chr_par <>:. 0) (ofi 4 9) (ofi 4 10)) (cpos_in +:. 1))
           (mux2 is_parb (ofi 4 10)
              (mux2 is_stopb
                 (mux2 (cpos_in ==: uresize chr_stop 4 +:. 9) (zero 4) (cpos_in +:. 1))
                 cpos_in)))
    in
    let w_clast = is_stopb &: (cpos_after ==:. 0) in
    let wout =
      { kind = w_kind
      ; ours = w_ours
      ; asrd = w_asrd
      ; rdp = w_rdp
      ; vals = w_vals &: mux2 (is_stuffb |: is_start |: is_parb |: is_stopb) (ofi 4 1) lane_mask
      ; exh = w_exh
      ; wlast = is_datab &: w_wlast
      ; q = e_q
      ; clast = w_clast
      ; nk = mux2 is_datab nk (ofi 3 1)
      }
    in
    (* stuffing run after a bit of value b *)
    let stf_next run v b stuffbit =
      let counts = (stf_v ==:. 0) |: (b ==: (stf_v ==:. 2)) in
      let run' =
        mux2 stuffbit (mux2 counts (ofi 3 1) (zero 3))
          (mux2 ((b ==: v) &: counts &: (run <>:. 0)) (run +:. 1) (mux2 counts (ofi 3 1) (zero 3)))
      in
      run', b
    in
    let w_srun, w_sval = stf_next srun_in sval_in (lsb w_vals) is_stuffb in
    (* ---------------- grid engine ---------------- *)
    part := "engine";
    let ev = wire 1 in
    let ready = can_cls in
    let fall = prev_rx &: ~:rxl and redge = prev_rx ^: rxl in
    let c1 = cnt +:. 1 in
    (* period *)
    let smp_code = lf le "smp" in
    let half = srl l0_now 1 and quart = srl l0_now 2 in
    let smp = mux smp_code [ l1_now; half; half +: quart; half +: quart ] in
    let sjw = uresize (lf le "sjw") tb in
    let drv_dom = d_v &: dq.ours &: ~:(lsb dq.vals) in
    let rs_en = t_per &: (sjw <>:. 0) &: rx_en &: (em ==:. m_run) &: fall &: lastrd &: ~:rsy &: ~:drv_dom &: ~:man in
    let ph = mux2 xsend (cnt -:. 3) cnt in
    let ph_ok = ~:xsend |: (cnt >=:. 3) in
    let lengthen = rs_en &: ph_ok &: (ph >:. 0) &: (ph <=: smp) in
    let shorten = rs_en &: ph_ok &: (ph >: smp) in
    let dl = umin ph sjw and ds = umin (l0_now -: ph) sjw in
    let sh_now = shorten &: (cnt +: ds >=: l0_now) in
    let p_run = em ==:. m_run and p_wait = em ==:. m_wait and p_rest = em ==:. m_rest in
    let xsend_now = mux2 s_cyc st_send xsend in
    let man_rx = man &: ~:xsend_now in
    (* a fresh receive waits for an edge only for a chars start bit or
       Manchester; with ~resync its grid starts at S, as the interpreter's
       (a CAN receive after a flag, a reply after the fall a wait saw) *)
    let p_fresh_wait = ~:st_send &: (cx_on ctx_w "chr_en" |: man) in
    let p_c0 = p_run &: (cnt ==:. 0) &: ~:man_rx in
    let p_to_rest = p_c0 &: after_stop &: xsend &: ~:ready in
    let p_man_take = p_wait &: man_rx &: redge &: (first |: (cnt >=: half +: quart)) in
    (* a send continuing a receive that ended at its last stop bit (m_wait,
       seen time, past the sample point): as to_tx below, its first bit
       changes at the grid's next change less the latency, or at S if that
       is past (LIN: a response continuing the PID's grid) *)
    let w_tx = t_per &: s_cyc &: continues &: st_send &: p_wait &: ~:man in
    let w_late = w_tx &: (uresize cnt (tb + 1) +:. 4 >=: uresize l0_now (tb + 1)) in
    let p_cls =
      (fresh &: ~:p_fresh_wait)
      |: w_late
      |: (p_c0 &: ~:p_to_rest)
      |: sh_now
      |: (p_wait &: ~:man_rx &: fall)
      |: p_man_take
      |: (p_rest &: ready)
    in
    let p_rp = (p_run &: (cnt ==: smp) &: ~:man_rx) |: (p_wait &: man_rx &: took_b &: (cnt ==: quart)) in
    let p_mid = man &: xsend &: p_run &: (cnt ==: half) in
    let p_wrap x = mux2 (x >=: l0_now) (zero tb) x in
    (* a sender counts in issue time (3 cycles ahead of the wire), a reader
       in seen time: a START that continues the grid the other way shifts
       the count by the latency, as the interpreter's off (a CAN loser's EOF
       receive after its ACK, a flag after a receive) *)
    let to_rx = t_per &: s_cyc &: continues &: xsend &: ~:st_send &: (cnt >=:. 3) in
    let to_tx = t_per &: s_cyc &: continues &: ~:xsend &: st_send in
    let pc1 = mux2 to_rx (c1 -:. 3) (mux2 to_tx (c1 +:. 3) c1) in
    let p_cnt =
      mux2 (fresh &: p_fresh_wait) (zero tb)
        (mux2 p_cls (ofi tb 1)
           (mux2 w_tx (c1 +:. 3)
           (mux2 p_run
              (mux2 p_to_rest (zero tb) (p_wrap (mux2 lengthen (pc1 -: dl) (mux2 shorten (pc1 +: ds) pc1))))
              (mux2 p_wait (mux2 (cnt ==: ones tb) cnt c1) cnt))))
    in
    let p_em =
      mux2 (fresh &: p_fresh_wait) (ofi 3 m_wait)
        (mux2 ((p_cls &: ~:man_rx) |: w_tx) (ofi 3 m_run) (mux2 p_to_rest (ofi 3 m_rest) em))
    in
    (* clocked (our clock) *)
    let c_edge = lf le "edge" and cki = lf le "cki" and c_hold = uresize (lf le "hold") tb in
    let p1lvl = c_edge in
    let p1len = mux2 c_edge l1_now l0_now and p2len = mux2 c_edge l0_now l1_now in
    let odp2 = ck_od &: ~:p1lvl and odp1 = ck_od &: p1lvl in
    let c_restlike = (em ==:. m_rest) |: (em ==:. m_idle) |: fresh in
    let c_p1 = em ==:. m_run and c_p2 = em ==:. m_p2 and c_p2w = em ==:. m_p2w and c_p1w = em ==:. m_p1w in
    (* an OD clock whose first phase is the released high (sample on its
       fall): that phase counts from where the clock is seen high (m_wait
       until then: held low by another, or our own low not yet seen gone),
       and a seen-low in it ends it (pulled early): we drive the low phase
       from there *)
    let c_p1h = em ==:. m_wait in
    let c_p1h_go = c_p1h &: ckl in
    let c_sync1 = c_p1 &: odp1 &: ~:ckl &: (cnt >=:. 1) in
    let c_sync = c_p2 &: odp2 &: ~:ckl &: (cnt >=:. 1) in
    let c_cls = ((c_restlike &: (xopen |: s_cyc)) |: c_p1w |: c_sync) &: ready in
    let c_cls_wait = c_cls &: odp1 &: ~:ckl in
    (* phases end at >= (a length latched at S may be shorter than the
       count, or 0); a hold past phase 1 changes at its last cycle *)
    let ends len = (len ==:. 0) |: (cnt >=: len -:. 1) in
    let c_p1_end = c_p1 &: ends p1len and c_p2_end = c_p2 &: ends p2len in
    let c_p1_end = c_p1_end &: ~:c_sync1 in
    let c_txc = (c_cls &: (c_hold ==:. 0)) |: (c_p1 &: (c_hold <>:. 0) &: ((cnt ==: c_hold) |: (c_p1_end &: (cnt <: c_hold)))) in
    let c_rp = (c_p2 &: (cnt ==:. 0) &: ~:odp2) |: (c_p2w &: ckl) |: c_sync1 in
    let c_rp_dly = c_p2 &: ~:odp2 in
    let c_em =
      mux2 c_cls (mux2 c_cls_wait (ofi 3 m_wait) (ofi 3 m_run))
        (mux2 c_p1h_go (ofi 3 m_run)
        (mux2 c_sync1 (ofi 3 m_p2)
        (mux2 c_p1_end (mux2 odp2 (ofi 3 m_p2w) (ofi 3 m_p2))
           (mux2 c_sync (mux2 xopen (ofi 3 m_p1w) (ofi 3 m_rest))
              (mux2 c_p2_end (ofi 3 m_rest)
                 (mux2 (c_p2w &: ckl) (ofi 3 m_p2)
                    (mux2 (c_p1w &: ~:xopen) (ofi 3 m_rest) (mux2 (em ==:. m_idle) (ofi 3 m_rest) em))))))))
    in
    let c_cnt =
      mux2 (c_cls |: c_p1h_go |: c_sync1) (ofi tb 1)
        (mux2 (c_p1_end |: c_p2_end) (zero tb) (mux2 (c_p2w &: ckl) (ofi tb 1) (mux2 (c_p1 |: c_p2) c1 cnt)))
    in
    (* a seen-low ends the OD high phase: we drive low there (the next
       bit's first edge, or a stretch while its item is late), or rest if
       the transfer is over *)
    let ck_code =
      mux2 c_cls (uresize p1lvl 2)
        (mux2 c_restlike cki
           (mux2 c_p1w (zero 2)
              (mux2 c_p1h (uresize p1lvl 2)
                 (mux2 c_sync1 (uresize ~:p1lvl 2)
                    (mux2 c_p1 (uresize p1lvl 2) (mux2 c_sync (mux2 xopen (zero 2) cki) (uresize ~:p1lvl 2)))))))
    in
    (* clocked_by: per-slot monitors *)
    let cb_mon =
      List.init p.lines ~f:(fun l ->
        let e = lines_t.(l) in
        let lvl = pin_at i.pin_level (snd (pin_of e "ck")) in
        let prev = rg lvl in
        (* sample Rise: the change edge is the fall (it leaves 0); Fall: the rise *)
        let chl = lf e "edge" in
        let ce = (prev ^: lvl) &: (lvl ==: chl) in
        let hold = lf e "hold" in
        let cbc = wire 16 and cblv = wire 1 and cbs = wire 1 in
        cbc <-- mux2 ce (zero 16) (mux2 (cbc >=: hold) cbc (cbc +:. 1));
        cblv <-- mux2 ce lvl cblv;
        cbs <-- (cbs |: ce);
        (ce, (prev ^: lvl) &: (lvl ==: ~:chl), cbc, cblv, cbs))
    in
    let cb_get f = pick ln_now (List.map cb_mon ~f) in
    let cb_ce = cb_get (fun (a, _, _, _, _) -> a) and cb_se = cb_get (fun (_, b, _, _, _) -> b) in
    let cb_c = cb_get (fun (_, _, c, _, _) -> c) and cb_lv = cb_get (fun (_, _, _, d, _) -> d) in
    let cb_s = cb_get (fun (_, _, _, _, e) -> e) in
    let cb_hold = lf le "hold" in
    let cb_fresh_now = fresh &: (~:cb_s |: ((ckl ==: cb_lv) &: (cb_c >=: cb_hold))) in
    let cb_fresh_cnt = fresh &: cb_s &: (ckl ==: cb_lv) &: (cb_c <: cb_hold) in
    let cb_hw = em ==:. m_hold in
    let cb_live = ~:fresh &: (em <>:. m_idle) in
    let cb_ce_now = cb_live &: ~:cb_hw &: cb_ce &: (cb_hold ==:. 0) in
    let cb_cls = cb_fresh_now |: cb_ce_now |: (cb_hw &: (hc ==:. 0)) in
    let cb_em =
      mux2 (fresh &: ~:cb_fresh_cnt) (ofi 3 m_wait)
        (mux2 cb_fresh_cnt (ofi 3 m_hold)
           (mux2 (cb_live &: ~:cb_hw &: cb_ce &: (cb_hold <>:. 0)) (ofi 3 m_hold)
              (mux2 (cb_hw &: (hc ==:. 0)) (ofi 3 m_wait) em)))
    in
    let cb_hc =
      mux2 cb_fresh_cnt (cb_hold -: cb_c -:. 1)
        (mux2 (cb_live &: ~:cb_hw &: cb_ce) (cb_hold -:. 1) (dec_sat hc))
    in
    let cb_rp = cb_live &: cb_se in
    (* SPI modes 1, 3: at S the clock rests at the level the sample edge
       leaves, so no change edge follows a transfer's last bit: tx releases
       as the next step or the end reaches S2 *)
    let cb_m13 = wire 1 in
    cb_m13 <-- mux2 s_cyc (ckl ==: ~:(lf le "edge")) cb_m13;
    (* pulses (both symbols start at Z0's level) *)
    let z0 = lf le "z0_len" and z1 = lf le "z1_len" and o0 = lf le "o0_len" and o1 = lf le "o1_len" in
    let z0l = lf le "z0_lvl" and z1l = lf le "z1_lvl" and o0l = lf le "z0_lvl" and o1l = lf le "o1_lvl" in
    let ext x = uresize x 21 in
    let ztot = ext z0 +: ext z1 and otot = ext o0 +: ext o1 in
    let mintot = umin ztot otot in
    let rp_off = mux2 (l0_now ==:. 0) (ext (umin z0 o0)) (uresize l0_now 21) in
    let pc21 = uresize cnt 21 in
    let pu_run = em ==:. m_run and pu_wait = em ==:. m_wait in
    let pu_send = mux2 s_cyc st_send xsend in
    (* >=: a theirs bit's read may shorten the symbol under way *)
    let pu_end = pu_run &: (pc21 >=: ptot -:. 1) in
    let pu_cls_s = pu_send &: ((c_restlike &: (xopen |: s_cyc)) |: (em ==:. m_rest)) &: ready in
    let pu_into = (prev_rx ^: rxl) &: (rxl ==: code_bit z0l) in
    let pu_cls_r = ~:pu_send &: (((fresh &: ~:pu_run) |: pu_wait) &: pu_into &: (first |: fresh |: (pc21 >=: mintot))) in
    let pu_cls = pu_cls_s |: pu_cls_r in
    let pu_rp = ((pu_run &: pu_send) |: (pu_wait &: ~:pu_send &: took_b)) &: (pc21 ==: rp_off) in
    (* a symbol starts only with a bit classified (cls_w, below) *)
    let cls_w_f = wire 1 in
    let pu_em =
      mux2 (pu_cls_s &: cls_w_f) (ofi 3 m_run)
        (mux2 pu_end (ofi 3 m_rest) (mux2 (~:pu_send &: ~:pu_run &: (fresh |: (em ==:. m_rest))) (ofi 3 m_wait) (mux2 (em ==:. m_idle) (mux2 pu_send (ofi 3 m_rest) em) em)))
    in
    let pu_cnt = mux2 pu_cls (ofi tb 1) (mux2 (pu_run |: pu_wait) (mux2 (cnt ==: ones tb) cnt c1) cnt) in
    (* select by TIM *)
    let by_tim a b c d = mux tim [ a; b; c; d ] in
    let cls = by_tim p_cls c_cls cb_cls pu_cls &: ~:kill in
    let txc_g = by_tim p_cls c_txc cb_cls pu_cls &: ~:kill in
    let rp = by_tim p_rp c_rp cb_rp pu_rp &: ~:kill in
    let ourgrid = by_tim xsend c_rp_dly gnd xsend in
    let em_next = by_tim p_em c_em cb_em pu_em in
    let cnt_next = by_tim p_cnt c_cnt cnt pu_cnt in
    (* ---------------- classification, descriptor, read ---------------- *)
    part := "desc";
    let slot_free = ~:d_v |: r_now in
    let cls_reg = cls &: can_cls &: slot_free in
    let bypass = r_now &: ~:d_v &: pend &: can_cls in
    let cls_w = ((cls_reg &: ~:bypass) |: bypass) &: ~:ev in
    cls_w_f <== cls_w;
    let rd_valid = d_v |: bypass in
    let rdd = dmux bypass wout dq in
    (* a read point is for the bit in the descriptor, or a pending one (a
       bit is never classified at its own read point) *)
    let rp_bit = d_v |: pend in
    let rp_rd = mux2 d_v dq.rdp vdd in
    let dly = ourgrid &: rp_rd in
    let r_imm = rp &: rp_bit &: ~:dly in
    let until_end = wire 1 in
    r_now <== ((r_imm |: rpd.(2)) &: ~:kill &: ~:until_end);
    rpd.(0) <-- (rp &: rp_bit &: dly &: ~:kill);
    rpd.(1) <-- (rpd.(0) &: ~:kill);
    rpd.(2) <-- (rpd.(1) &: ~:kill);
    (* ---------------- reader ---------------- *)
    part := "reader";
    let rbit_lane j =
      let lvl = rx_lvl j in
      mux tim
        [ mux2 nrzi (lvl ==: nrzi_rx) lvl; lvl; lvl; lvl ==: code_bit (mux2 (rp_off <: ext o0) o0l o1l) ]
    in
    let rbits = concat_lsb (List.init 4 ~f:rbit_lane) in
    let arb_h = cx ctx_h "arb" ==:. 1 and mon_h = cx ctx_h "mon" ==:. 1 in
    let stf_h = cx_on ctx_h "stf_en" and chr_h = cx_on ctx_h "chr_en" in
    let crc_h = cx ctx_h "crc_en" ==:. 1 and par_h = cx ctx_h "par_en" ==:. 1 in
    let reader (d : desc) valid =
      let rv = r_now &: valid in
      let fv = mux2 d.asrd rbits d.vals in
      let b0 = lsb fv in
      let is k = d.kind ==:. k in
      let is_data = is b_data in
      let kd k = kind_h ==:. k in
      (* stuffing run (as-read bits) *)
      let stf_after_h = cx ctx_h "stf_after" in
      let counts_h b = (cx ctx_h "stf_val" ==:. 0) |: (b ==: (cx ctx_h "stf_val" ==:. 2)) in
      let srun' =
        mux2 (is b_stuff) (mux2 (counts_h b0) (ofi 3 1) (zero 3))
          (mux2 ((b0 ==: sval) &: counts_h b0 &: (srun <>:. 0)) (srun +:. 1) (mux2 (counts_h b0) (ofi 3 1) (zero 3)))
      in
      let stf_upd = rv &: stf_h &: d.asrd &: (is_data |: is b_stuff) in
      let srun_a = mux2 stf_upd srun' srun and sval_a = mux2 stf_upd b0 sval in
      let owe = (stf_h &: (srun_a ==: stf_after_h)) |: (chr_h &: (cpos >=:. 9)) in
      (* HUNT *)
      let h_len = wf k_hunt hw "len" and h_pat = wf k_hunt hw "pattern" in
      let hwin' = concat_lsb [ b0; select hwin 14 0 ] in
      let hmask = log_shift srl (ones 16) (ofi 4 15 -: h_len) in
      (* the window has the last bit read at bit 0: MSB first that is
         PATTERN as it is, LSB first PATTERN reversed in its LEN bits *)
      let hpat = mux2 lsbf (log_shift srl (reverse h_pat) (ofi 4 15 -: h_len)) h_pat in
      let hcnt' = sat_inc hcnt in
      let hmatch = (hcnt' >: uresize h_len 5) &: ((hwin' &: hmask) ==: (hpat &: hmask)) in
      let hunt_rd = rv &: is_data &: kd k_hunt in
      let hbound = hunt_rd &: ~:hmatch &: hb_en &: (hb ==:. 1) in
      let comp = rv &: ((d.exh &: ~:owe) |: (hunt_rd &: hmatch)) in
      (* events *)
      let rd_theirs = ~:(d.ours) in
      let exp_bad = rv &: is_data &: kd k_const &: (wf k_const hw "expect" ==:. 1) &: rd_theirs &: ((fv ^: d.vals) &: lane_mask <>:. 0) in
      let mon_bad = rv &: d.ours &: (mon_h |: arb_h) &: (lsb rbits <>: lsb d.vals) in
      let loss = mon_bad &: arb_h &: lsb d.vals &: ~:(lsb rbits) &: ~:lost in
      let mon_e = mon_bad &: ~:loss &: mon_h in
      let stuff_err = rv &: is b_stuff &: rd_theirs &: (b0 ==: sval) in
      let par_good = b0 ==: mux2 (cx ctx_h "chr_par" ==:. 2) ~:cpar_r cpar_r in
      let par_rd = rv &: is b_par &: rd_theirs in
      let stop_rd = rv &: is b_stop &: rd_theirs in
      let chr_oken = cx_on ctx_h "chr_oken" in
      let chr_err = (par_rd &: ~:par_good &: ~:chr_oken) |: (stop_rd &: ~:b0) in
      (* stream / until overrun *)
      (* a word's last read is its last data bit's, or that of the bits
         its regions add after it (a stuff bit, parity, stop bits) *)
      let w_due = d.wlast |: w_owed in
      let wend = rv &: w_due &: ~:owe in
      let owed_n = mux2 rv (w_due &: owe) w_owed in
      let s_into = wf k_stream hw "into_en" ==:. 1 in
      (* a from_host stream with INTO pushes there what it reads once lost
         (the bits after the loss are not ours, d.ours is 0, but CH is the
         from_host channel); without INTO a loser's reads go nowhere; a
         to_host stream (also one read in a send: 1-wire) pushes to CH *)
      let s_dest = mux2 (kd k_until) (uresize (wf k_until hw "ch") chb) (mux2 s_into (uresize (wf k_stream hw "into") chb) (uresize (wf k_stream hw "ch") chb)) in
      let lost_now = lost |: loss in
      (* CW is the header's (UD): an HD = 0 item has only CH and ELSE *)
      let u_lim = log_shift srl (ones 16) (ofi 4 15 -: ud_cw) in
      let s_push_ok =
        (kd k_stream &: mux2 s_into lost_now (rd_theirs &: ~:lost_now)) |: (kd k_until &: (ucount <: u_lim))
      in
      let s_push = wend &: (kd k_stream |: kd k_until) &: s_push_ok in
      let s_room = pick s_dest (bits_lsb i.ch_room) in
      let s_else = mux2 (kd k_until) (wf k_until hw "else") (wf k_stream hw "else") ==:. 1 in
      let s_over = s_push &: ~:s_room in
      let leaf =
        exp_bad |: hbound |: (s_over &: s_else)
      in
      { fv
      ; comp
      ; srun_a
      ; sval_a
      ; loss
      ; leaf
      ; mon_e
      ; reg_e = stuff_err |: chr_err
      ; s_push
      ; s_over
      ; s_dest
      ; hwin_n = hwin'
      ; hcnt_n = hcnt'
      ; par_rd
      ; par_good
      ; stop_rd
      ; rv
      ; wend
      ; owed_n
      }
    in
    let rr = reader dq d_v in
    let ra = reader rdd rd_valid in
    comp_reg <== rr.comp;
    srun_rd <== rr.srun_a;
    sval_rd <== rr.sval_a;
    loss_reg <== rr.loss;
    let comp_rd = ra.comp in
    (* look-ahead underrun at r: the STREAM's next word *)
    let la_unf =
      ra.rv &: ra.wend &: ~:(rdd.exh) &: (kind_h ==:. k_stream) &: rdd.ours &: (wf k_stream hw "else" ==:. 1)
      &: ~:(pick (uresize (wf k_stream hw "ch") chb) (bits_lsb i.ch_avail))
    in
    (* ---------------- until ---------------- *)
    part := "until";
    let cond_of c srcs =
      let src = select c (cb - 2) 0 and inv = msb c in
      inv ^: pick src (bits_lsb srcs @ [ gnd; vdd ])
    in
    let ud_watch = mux2 s_cyc (cond_of ud_c i.sources) (cond_of ud_c src_q) in
    until_end <== (ud_v &: (ud_arm |: s_cyc) &: ud_watch &: ~:kill);
    (* ---------------- events ---------------- *)
    part := "events";
    let mon_in = cx ctx_h "mon_in" ==:. 1 in
    let rd_ev = ra.leaf |: ra.mon_e |: ra.reg_e in
    let entry_ev = unf_entry |: hunt0 in
    ev <== ((until_end |: rd_ev |: la_unf |: entry_ev) &: ~:kill);
    let vec_rd =
      mux2 ra.leaf (leaf_vec hw hpc)
        (mux2 (ra.mon_e &: (mon_in |: ~:(ra.reg_e))) (cx ctx_h "h_mon") (mux2 ra.reg_e (cx ctx_h "h_reg") (cx ctx_h "h_mon")))
    in
    let vector =
      mux2 until_end ud_t (mux2 rd_ev vec_rd (mux2 la_unf (leaf_vec hw hpc) (leaf_vec ww wpc)))
    in
    (* ---------------- queue update ---------------- *)
    part := "queue";
    let pops = uresize comp_rd 2 +: uresize comp_su 2 in
    let len = q_n +: uresize push_ok 2 in
    let e0w = hw and e0p = hpc and e1w = sw and e1p = spc in
    let drop = ev |: kill in
    let qn_next = mux2 drop (zero 2) (len -: pops) in
    q_n <-- qn_next;
    q0w <-- mux2 (pops ==:. 0) e0w e1w;
    q0p <-- mux2 (pops ==:. 0) e0p e1p;
    q1w <-- e1w;
    q1p <-- e1p;
    let su_succ_eff = su_succ &: ~:bypass in
    h_set <-- (~:drop &: (((pops ==:. 0) &: (h_set |: su_head)) |: ((pops ==:. 1) &: su_succ_eff &: ~:comp_su)));
    let q_empty_next = qn_next ==:. 0 in
    (* ---------------- walker registers ---------------- *)
    part := "walker";
    let cls_data = cls_w &: is_datab in
    let wkeep = ~:drop in
    let upd_w = (su |: cls_data) &: wkeep in
    w_n <== rg ~enable:upd_w (mux2 cls_data n_after e_n);
    w_u <== rg ~enable:upd_w (mux2 cls_data u_after e_u);
    w_q <== rg ~enable:upd_w (mux2 cls_data q_after e_q);
    w_first <== rg ~enable:upd_w (mux2 cls_data first_after e_first);
    w_done <== rg ~enable:upd_w (mux2 cls_data (item_end |: e_done) e_done);
    w_inf <== rg ~enable:upd_w e_inf;
    let word_now = mux2 (kind_w ==:. k_stream) s_src d_src in
    w_word <== rg ~enable:(cls_data &: e_first) word_now;
    rest_q <== rg ~enable:(su &: is_kind ww k_data &: ~:drop) d_rest;
    after_stop <== rg ~enable:(cls_w |: kill) (cls_w &: w_clast);
    (* ---------------- descriptor ---------------- *)
    part := "desc";
    (* a bypass read uses the walker: a classify point in that cycle is
       left pending *)
    let set_d = cls_reg &: ~:bypass &: ~:ev in
    d_v <-- (~:drop &: (set_d |: (d_v &: ~:r_now)));
    List.iter2_exn (desc_fields dq) (desc_fields wout) ~f:(fun q w -> q <== rg ~enable:set_d w);
    pend <-- (~:drop &: ((cls &: ~:(cls_reg &: ~:bypass)) |: (pend &: ~:r_now)));
    (* ---------------- regions ---------------- *)
    part := "regions";
    let su_ok = su &: ~:drop in
    let check_done_crc = comp_rd &: (kind_h ==:. k_check) &: (wf k_check hw "par" ==:. 0) in
    let check_done_par = comp_rd &: (kind_h ==:. k_check) &: (wf k_check hw "par" ==:. 1) in
    closed_crc_q <== rg (mux2 (s_cyc |: st_crc) gnd (closed_crc_q |: check_done_crc));
    closed_par_q <== rg (mux2 (s_cyc |: st_par) gnd (closed_par_q |: check_done_par));
    let o_upd o n = mux2 kill gnd (mux2 su_ok (has n) (mux2 s_cyc gnd o)) in
    o_crc <-- o_upd o_crc "crc_en";
    o_par <-- o_upd o_par "par_en";
    o_stf <-- o_upd o_stf "stf_en";
    o_chr <-- o_upd o_chr "chr_en";
    crc_sel <-- crc_sel_now;
    (* CRC ops: the reader's (as read) or the walker's (sent), through a
       lane serializer *)
    let crc_w = has "crc_en" in
    let w_op_v = cls_w &: ~:w_asrd &: crc_w &: (is_datab &: ~:is_skipb) in
    let w_op_send = is_kind ww k_check &: ~:chk_par in
    let r_kind_chk = kind_h ==:. k_check in
    let r_par = wf k_check hw "par" ==:. 1 in
    let r_op_v = ra.rv &: rdd.asrd &: crc_h &: (rdd.kind ==:. b_data) &: ~:drop in
    let r_op_send = r_kind_chk &: ~:r_par in
    let cs_n = wire 3 and cs_bits = wire 4 and cs_send = wire 1 in
    let new_v = (r_op_v |: w_op_v) &: ~:kill in
    let new_send = mux2 r_op_v r_op_send w_op_send in
    let new_bits = mux2 r_op_v ra.fv (mux2 w_op_send crc_exp w_vals) in
    let new_k = mux2 r_op_v rdd.nk (mux2 (is_datab) nk (ofi 3 1)) in
    let busy = cs_n <>:. 0 in
    let op_v = busy |: new_v in
    let op_send = mux2 busy cs_send new_send in
    let op_bit = mux2 busy (lsb cs_bits) (lsb new_bits) in
    cs_n <-- mux2 kill (zero 3) (mux2 busy (cs_n -:. 1) (mux2 new_v (new_k -:. 1) (zero 3)));
    cs_bits <-- mux2 busy (srl cs_bits 1) (srl new_bits 1);
    cs_send <-- mux2 busy cs_send new_send;
    let crc_start = (crc_ps |: st_crc) &: op_v in
    crc_ps <-- mux2 kill gnd ((crc_ps |: (st_crc &: ~:drop)) &: ~:op_v);
    let crc_o, crc_r =
      Crc.create_with_reg
        { Crc.I.clock = i.clock
        ; clear = i.clear
        ; width_m1 = crc_wm1
        ; poly = crc32 "poly"
        ; init = crc32 "init"
        ; xor_out = crc32 "xor_out"
        ; residue = crc32 "residue"
        ; start = crc_start
        ; feed = op_v &: ~:op_send
        ; check = gnd
        ; send = op_v &: op_send
        ; data = op_bit
        }
    in
    crc_reg <== crc_r;
    let fed = op_v &: ~:op_send in
    let nb0 = mux2 (st_crc |: s_cyc) (zero 6) crc_nb in
    let nb1 = mux2 fed (sat_inc nb0) nb0 in
    crc_nb <-- nb1;
    (* parity *)
    let par_w = has "par_en" in
    let w_par_v = cls_w &: ~:w_asrd &: par_w &: is_datab &: ~:is_skipb &: ~:(is_kind ww k_check &: chk_par) in
    let r_par_v = ra.rv &: rdd.asrd &: par_h &: (rdd.kind ==:. b_data) &: ~:(r_kind_chk &: r_par) in
    let par_from = mux2 st_par (cx ctx_w "par_init") par_q in
    par_q <-- mux2 r_par_v (par_q ^: lsb ra.fv) (mux2 w_par_v (par_from ^: lsb w_vals) par_from);
    (* stuffing run *)
    let w_stf_upd = cls_w &: ~:w_asrd &: w_stf in
    srun <-- mux2 kill (zero 3) (mux2 w_stf_upd w_srun (mux2 st_stf (zero 3) ra.srun_a));
    sval <-- mux2 w_stf_upd w_sval (mux2 st_stf gnd ra.sval_a);
    (* chars *)
    cpos <-- mux2 kill (zero 4) (mux2 (cls_w &: w_chr) cpos_after cpos_in);
    cpar_w <-- mux2 (cls_w &: is_start) gnd (mux2 (cls_w &: is_datab &: w_chr) (cpar_in ^: lsb w_vals) cpar_in);
    cpar_r <-- mux2 (ra.rv &: (rdd.kind ==:. b_start)) gnd (mux2 (ra.rv &: (rdd.kind ==:. b_data) &: chr_h) (cpar_r ^: lsb ra.fv) cpar_r);
    let chr_acc_in = mux2 st_chr vdd chr_acc in
    let char_good_now = mux2 ra.par_rd ra.par_good vdd &: mux2 ra.stop_rd (lsb ra.fv) vdd in
    let chr_acc_next = chr_acc_in &: char_good_now in
    chr_acc <-- chr_acc_next;
    let chr_flag_w = ra.stop_rd &: rdd.clast &: cx_on ctx_h "chr_oken" in
    (* ---------------- reader registers and writes ---------------- *)
    part := "reader";
    let fv = ra.fv in
    let data_h = kind_h ==:. k_data in
    let d_fl_h = wf k_data hw "fl" ==:. 1 in
    let lost_now = lost |: ra.loss in
    (* a DATA read: the word so far, its write (from a descriptor and its read) *)
    let dwrite (d : desc) (r : rres) =
      let is_rd_data = r.rv &: (d.kind ==:. b_data) in
      let rq = select d.q 3 0 in
      let pos j = mux2 lsbf (rq +:. j) (rq -:. j) in
      let lost_n = lost |: r.loss in
      let as_r = ~:(d.ours) |: lost_n |: arb_h in
      (* a sender's ~into takes the bits as read *)
      let v = mux2 (data_h &: ~:as_r) rbits r.fv in
      let acc_set =
        List.fold (List.init 4 ~f:Fn.id) ~init:acc ~f:(fun a j ->
          let hit = binary_to_onehot (pos j) &: repeat (is_rd_data &: (uresize d.nk 3 >:. j)) 16 in
          mux2 (bit v j) (a |: hit) (a &: ~:hit))
      in
      let d_writes = data_h &: (as_r |: ~:(into_none hw)) in
      let d_dest = mux2 as_r (wf k_data hw "r") (wf k_data hw "into") in
      let widx = select d.q 7 4 in
      let d_wr = is_rd_data &: d_writes &: (d.wlast |: r.comp) &: ~:d_fl_h in
      let d_waddr = uresize d_dest rb +: uresize widx rb in
      let d_fl_wr = is_rd_data &: d_writes &: d_fl_h in
      acc_set, d_wr, d_waddr, d_fl_wr, d_dest, widx
    in
    let acc_set, d_wr, d_waddr, d_fl_wr, d_dest, widx = dwrite rdd ra in
    let _, fwd_we, fwd_a, _, _, _ = dwrite dq rr in
    let fwd_acc, _, _, _, _, _ = dwrite dq rr in
    fwd_v <== (fwd_we &: ~:kill);
    fwd_addr <== fwd_a;
    fwd_data <== fwd_acc;
    acc <-- mux2 (su |: d_wr |: ra.s_push |: (ra.wend &: (kind_h ==:. k_until)) |: drop) (zero 16) acc_set;
    (* zero tags at a DATA reader's completion *)
    let nwords_h = uresize (srl (uresize (wf k_data hw "len") 9 +:. 15) 4) 5 in
    let tag_cmp = d_wr &: ra.comp in
    let tag_lo_c = mux2 lsbf (uresize d_dest rb +: uresize widx rb +:. 1) (uresize d_dest rb) in
    let tag_n_c = mux2 lsbf (nwords_h -: uresize widx 5 -:. 1) (uresize widx 5) in
    let zb_data_rd = comp_su &: is_kind ww k_data &: (~:ours_w |: ~:(into_none ww)) &: (wf k_data ww "fl" ==:. 0) in
    let ww_dest = mux2 ~:ours_w (wf k_data ww "r") (wf k_data ww "into") in
    let tag = (tag_cmp &: (tag_n_c <>:. 0)) |: zb_data_rd in
    let tag_lo = mux2 tag_cmp tag_lo_c (uresize ww_dest rb) in
    let tag_n = mux2 tag_cmp tag_n_c (uresize (srl (uresize (wf k_data ww "len") 9 +:. 15) 4) 5) in
    (* HUNT *)
    let hunt_su = su &: is_kind ww k_hunt in
    hwin <-- mux2 hunt_su (zero 16) (mux2 (ra.rv &: (kind_h ==:. k_hunt)) ra.hwin_n hwin);
    hcnt <-- mux2 hunt_su (zero 5) (mux2 (ra.rv &: (kind_h ==:. k_hunt)) ra.hcnt_n hcnt);
    hb <-- mux2 hunt_su h_bound (mux2 (ra.rv &: (kind_h ==:. k_hunt)) (dec_sat hb) hb);
    hb_en <-- mux2 hunt_su h_has hb_en;
    (* CHECK compare *)
    let k_exp_h = mux2 r_par (uresize (par_q ^: cx ctx_h "par_xor") 4) crc_exp in
    (* the CHECK's own bits (a stuff bit inside it is no CRC bit) *)
    let ck_bad =
      ra.rv &: r_kind_chk &: ~:(rdd.ours) &: (rdd.kind ==:. b_data) &: (((ra.fv ^: k_exp_h) &: lane_mask) <>:. 0)
    in
    let ck_in = mux2 (su &: is_kind ww k_check) vdd ck_ok in
    ck_ok <-- (ck_in &: ~:ck_bad);
    let chk_ok_w = ra.comp &: r_kind_chk &: ~:(rdd.ours) &: (wf k_check hw "ok" <>:. fnone) in
    (* UNTIL count, OKW *)
    w_owed <== reg spec (mux2 (s_cyc |: drop) gnd ra.owed_n);
    let u_wend = ra.wend &: (kind_h ==:. k_until) in
    ucount <-- mux2 s_cyc (zero 16) (mux2 u_wend (sat_inc ucount) ucount);
    okw <-- mux2 s_cyc gnd (mux2 u_wend (crc_o.at_residue &: (uresize nb1 6 >: uresize crc_wm1 6)) okw);
    (* NRZI / last read *)
    nrzi_rx <-- mux2 (s_cyc &: fresh) rxl (mux2 ra.rv rxl nrzi_rx);
    (* fresh: as after a recessive read (the interpreter's) *)
    lastrd <-- mux2 (s_cyc &: fresh) vdd (mux2 ra.rv rxl lastrd);
    av_q <-- mux2 (r_now |: s_cyc) i.ch_avail av_q;
    (* ---------------- streams: takes, commit, rewind ---------------- *)
    part := "streams";
    let s_word_first = cls_data &: (kind_w ==:. k_stream) &: ours_w &: ~:lost_now &: e_first in
    let take_now = mux2 (s_word_first &: s_last_entry &: s_take_ok) (binary_to_onehot ch_w |> fun x -> uresize x p.channels) (zero p.channels) in
    let unf_now = mux2 (s_word_first &: s_word_begin &: ~:s_take_ok &: ~:str_else_w) (uresize (binary_to_onehot ch_w) p.channels) (zero p.channels) in
    s_okq <== reg spec ~enable:(s_word_first &: s_word_begin) s_take_ok;
    let rewind_now = ev |: kill |: ra.loss in
    let commit_now = xopen &: i.finish &: q_empty_next &: ~:rewind_now in
    let all_took = took |: tk_q in
    let ch_commit = mux2 commit_now all_took (zero p.channels) in
    let ch_rewind = mux2 rewind_now all_took (zero p.channels) in
    tk_q <-- mux2 rewind_now (zero p.channels) take_now;
    took <-- mux2 (rewind_now |: commit_now) (zero p.channels) (took |: tk_q);
    let ch_push = mux2 (ra.s_push &: ~:(ra.s_over) &: ~:kill &: ~:until_end) (uresize (binary_to_onehot ra.s_dest) p.channels) (zero p.channels) in
    let ovf = mux2 (ra.s_over &: ~:(mux2 (kind_h ==:. k_until) (wf k_until hw "else") (wf k_stream hw "else") ==:. 1)) (uresize (binary_to_onehot ra.s_dest) p.channels) (zero p.channels) in
    (* ---------------- transfer registers ---------------- *)
    part := "xfer";
    let x_end = drop |: commit_now in
    xopen <-- mux2 s_cyc vdd (mux2 x_end gnd xopen);
    xsend <-- mux2 s_cyc st_send xsend;
    rxm <-- mux2 s_cyc ~:st_send (rxm |: ra.loss);
    lost <-- mux2 s_cyc gnd (lost |: ra.loss);
    ln_q <-- ln_now;
    live <-- mux2 (kill |: i.step |: s_cyc) gnd (live |: cls_w);
    (* ---------------- UD ---------------- *)
    part := "until";
    ud_v <-- mux2 hd_push vdd (mux2 (kill |: ev) gnd ud_v);
    ud_arm <-- mux2 (kill |: ev |: hd_push) gnd (ud_arm |: (s_cyc &: ud_v));
    let hdw = i.word in
    ud_c <== rg ~enable:hd_push (wf k_until hdw "until");
    ud_cnt <== rg ~enable:hd_push (wf k_until hdw "count");
    ud_cw <== rg ~enable:hd_push (wf k_until hdw "cw");
    ud_ok <== rg ~enable:hd_push (wf k_until hdw "ok");
    ud_t <== rg ~enable:hd_push (cm hdw "t");
    src_q <-- i.sources;
    let ud_end = ev &: ud_v &: (ud_arm |: s_cyc) in
    let u_lim_ud = log_shift srl (ones 16) (ofi 4 15 -: ud_cw) in
    let count_val = mux2 (ucount >: u_lim_ud) u_lim_ud ucount in
    let count_wr = ud_end &: (ud_cnt <>:. top) in
    (* ---------------- RF write port ---------------- *)
    part := "ports";
    let w_busy = d_wr in
    let rf_we_v = (d_wr &: ~:kill) |: (count_wr &: ~:w_busy) |: cntp_v in
    rf_we <== rf_we_v;
    rf_waddr <== mux2 d_wr d_waddr (mux2 cntp_v cntp_a ud_cnt);
    rf_wdata <== mux2 d_wr acc_set (mux2 cntp_v cntp_d count_val);
    cntp_v <-- (count_wr &: w_busy);
    cntp_a <-- ud_cnt;
    cntp_d <-- count_val;
    (* ---------------- flag ports ---------------- *)
    part := "ports";
    let won_en_w = cx_on word_ctx "won_en" in
    let reqs =
      [ (* a sender's ~into flag takes the bit as read, as an RF ~into does *)
        (d_fl_wr &: ~:kill, uresize d_dest fb, lsb (mux2 (data_h &: rdd.ours &: ~:lost_now &: ~:arb_h) rbits fv))
      ; (chk_ok_w &: ~:kill, wf k_check hw "ok", ck_in &: ~:ck_bad)
      ; (s_cyc &: won_en_w, cx word_ctx "won", st_send)
      ; (ra.loss &: cx_on ctx_h "won_en", cx ctx_h "won", gnd)
      ; (ud_end &: (ud_ok <>:. fnone), ud_ok, mux2 (u_wend) (crc_o.at_residue &: (uresize nb1 6 >: uresize crc_wm1 6)) okw)
      ; (chr_flag_w &: ~:kill, cx ctx_h "chr_ok", chr_acc_next)
      ]
    in
    let pick_first l =
      List.fold_right l ~init:(gnd, zero fb, gnd) ~f:(fun (v, a, d) (v', a', d') ->
        (v |: v', mux2 v a a', mux2 v d d'))
    in
    let fl0_we, fl0_addr, fl0_data = pick_first reqs in
    (* port 1: the first request after port 0's *)
    let rec second seen = function
      | [] -> []
      | (v, a, d) :: rest -> (v &: seen, a, d) :: second (seen |: v) rest
    in
    let fl1_we, fl1_addr, fl1_data = pick_first (second gnd reqs) in
    (* ---------------- tx and the clock ---------------- *)
    part := "tx";
    let txc = txc_g &: ~:ev in
    let tx_bit_src = dmux (cls_w &: ~:bypass) wout dq in
    let tx_has = (cls_w &: ~:bypass) |: d_v in
    let tx_ours = txc &: tx_has &: tx_bit_src.ours in
    let idle_c = idle in
    let lv_code b = mux2 b (ofi 2 1) (ofi 2 0) in
    (* a fresh NRZI send starts from the engine's own tx output: ours, or
       the core's drive, else (released) the level as seen *)
    let nrzi_init =
      let own_tx = pin_at own tx_pin and c0 = txl.(0) in
      mux2 (own_tx &: (c0 <>:. 2)) (code_bit c0)
        (mux2 (~:own_tx &: pin_at i.drive_enable tx_pin) (pin_at i.drive_value tx_pin) (pin_at i.pin_level tx_pin))
    in
    let nrzi_cur = mux2 (s_cyc &: fresh &: st_send) nrzi_init nrzi_tx in
    let nrzi_lvl = mux2 (lsb tx_bit_src.vals) nrzi_cur ~:nrzi_cur in
    let tx0_ours = mux2 nrzi (lv_code nrzi_lvl) (mux2 man (lv_code ~:(lsb tx_bit_src.vals)) (lv_code (lsb tx_bit_src.vals))) in
    nrzi_tx <-- mux2 (tx_ours &: nrzi) nrzi_lvl nrzi_cur;
    let mid = by_tim p_mid gnd gnd gnd &: d_v &: dq.ours &: ~:kill in
    (* the drive changes in the cycle of the change (txc is not in a cut cycle;
       the cut releases at t+1) *)
    (* clocked_by modes 1, 3: tx releases as a step after the transfer
       reaches S2 *)
    let rel_s2 = t_cb &: cb_m13 &: i.s2 &: (q_n ==:. 0) &: ~:tx_has &: ~:kill in
    (* period, no bit next: tx releases at the change of the bit that
       would follow, as the sender rests (no change there) *)
    let rel_p = t_per &: p_to_rest &: ~:d_v &: ~:kill in
    (* clocked (our clock), no bit next: our clock rests at the next bit's
       first edge, tx goes idle at that bit's change, HOLD later (isa.ml 5:
       Release); a bit classified meanwhile takes over *)
    let c_rest_now = t_clk &: ~:c_cls &: ~:xopen &: (q_n ==:. 0) &: (c_p2_end |: c_sync) in
    let crel_p = wire 1 and crel_c = wire tb in
    (* at c_rest_now our clock's idle is issued in the next cycle: tx's
       release HOLD cycles after that *)
    let crel_fire = ~:kill &: crel_p &: ~:c_cls &: (crel_c ==:. 0) in
    crel_p <== reg spec (mux2 (kill |: c_cls |: crel_fire) gnd (mux2 c_rest_now vdd crel_p));
    crel_c <== reg spec (mux2 c_rest_now c_hold (mux2 crel_p (crel_c -:. 1) crel_c));
    let txl_now =
      Array.mapi txl ~f:(fun j r ->
        let lane_on = lnk >:. j in
        let v_ours = if j = 0 then tx0_ours else lv_code (bit tx_bit_src.vals j) in
        mux2 ((txc &: (~:tx_has |: ~:(tx_bit_src.ours) |: ~:lane_on)) |: rel_s2 |: rel_p |: crel_fire) idle_c
          (mux2 tx_ours v_ours (if j = 0 then mux2 mid (lv_code (lsb dq.vals)) r else r)))
    in
    Array.iteri txl ~f:(fun j r -> r <-- mux2 kill idle_c txl_now.(j));
    (* pulses: a slot we start to read the answer is ours too (we drive
       its first level), so it releases at the symbol's end, as the
       interpreter's (1-Wire: the transaction ends after the last slot) *)
    let pu_answer = t_pul &: xsend_now &: tx_en &: tx_has &: ~:lost in
    drv_tx <-- mux2 (kill |: rel_s2 |: rel_p) gnd (mux2 txc (tx_ours |: pu_answer) (mux2 (t_pul &: (em ==:. m_rest) &: ~:ready &: ~:(d_v &: dq.ours)) gnd drv_tx));
    (* pulses: tx follows the symbol *)
    psym <-- mux2 (pu_cls &: cls_w) (lsb wout.vals) (mux2 (ra.rv &: t_pul &: ~:(rdd.ours)) (lsb ra.fv) psym);
    pours <-- mux2 (pu_cls &: cls_w) wout.ours pours;
    let tot_of s = mux2 s otot ztot in
    ptot <-- mux2 (pu_cls &: cls_w) (mux2 wout.ours (tot_of (lsb wout.vals)) otot)
               (mux2 (ra.rv &: t_pul &: ~:(rdd.ours)) (tot_of (lsb ra.fv)) ptot);
    let pu_pos = mux2 pu_cls (zero 21) pc21 in
    let pu_sym1 = mux2 pu_cls (lsb wout.vals) psym and pu_ours = mux2 pu_cls wout.ours pours in
    (* a reader's symbol (not ours, not a slot we start) leaves tx idle,
       from its first cycle on (CEC: a follower's EOM after a lost
       arbitration) *)
    let pu_on = mux2 pu_cls (cls_w &: (wout.ours |: pu_send)) ((pu_run |: pu_wait) &: (pc21 <: ptot) &: (pours |: pu_send)) in
    let pu_tx =
      mux2 pu_on
        (mux2 pu_ours
           (mux2 (pu_pos <: mux2 pu_sym1 (ext o0) (ext z0)) (mux2 pu_sym1 o0l z0l) (mux2 pu_sym1 o1l z1l))
           (mux2 (pu_pos <: ext o0) o0l idle_c))
        idle_c
    in
    let tx_code j = if j = 0 then mux2 t_pul pu_tx txl_now.(0) else txl_now.(j) in
    (* our clock *)
    let ck_drv = t_clk &: ck_en in
    let ck_run = wire 1 in
    ck_run <-- mux2 kill gnd (t_clk &: ((em_next ==:. m_run) |: (em_next ==:. m_p2) |: (em_next ==:. m_p2w) |: (em_next ==:. m_p1w) |: (em_next ==:. m_wait)));
    (* ---------------- engine registers ---------------- *)
    part := "engine";
    let em_k = mux2 kill (ofi 3 m_idle) (mux2 (r_now &: rdd.clast &: ~:(rdd.ours) &: t_per) (ofi 3 m_wait) em_next) in
    em <-- em_k;
    cnt <-- mux2 kill (zero tb) cnt_next;
    hc <-- mux2 kill (zero 16) (mux2 t_cb cb_hc hc);
    rsy <-- mux2 cls gnd (rsy |: lengthen |: shorten);
    first <-- mux2 fresh vdd (mux2 cls gnd first);
    (* a fresh START begins with no bit taken (a Manchester reader waits
       for its first middle; one left over from the transfer before would
       read a quarter bit after S) *)
    took_b <-- mux2 cls vdd (mux2 (rp |: fresh) gnd took_b);
    prev_rx <-- rxl;
    prev_ck <-- ckl;
    (* ---------------- pins ---------------- *)
    part := "pins";
    let take_tx j = tx_ours &: (lnk >:. j) in
    let take_ck = cls &: t_clk in
    (* the line before's tx releases HOLD after our clock rests; a fresh
       START on another line may act in that cycle (the release lets it):
       those pins go to that line's idle then *)
    let le_q = line_of ln_q in
    let txq_en, txq_pin = pin_of le_q "tx" and lnk_q = uresize (lf le_q "ln") 3 +:. 1 and idle_q = lf le_q "idle" in
    let sw_rel = ~:kill &: crel_p &: (crel_c ==:. 0) &: s_now &: (word_line <>: ln_q) in
    let pins =
      List.init p.pins ~f:(fun k ->
        let lane = List.init 4 ~f:(fun j -> tx_en &: (tx_pin +:. j ==:. k) &: (lnk >:. j)) in
        let is_tx = any lane in
        let is_ck = ck_drv &: (ck_pin ==:. k) in
        let take = any (List.mapi lane ~f:(fun j l -> l &: take_tx j)) |: (is_ck &: take_ck) in
        let code =
          mux2 is_ck ck_code
            (List.foldi lane ~init:(ofi 2 2) ~f:(fun j acc l -> mux2 l (tx_code j) acc))
        in
        let own_k = bit own k in
        let own_now = (take |: (own_k &: ~:(bit i.pd_commit k))) &: ~:(i.stop) &: (is_tx |: is_ck |: own_k) in
        let od = bit i.pin_od k in
        (* a pin still ours from an earlier line (not in this one) keeps the
           level it was left at (its IDLE after the release) until PD commits *)
        let in_line = is_tx |: is_ck in
        let last_v = wire 1 and last_e = wire 1 in
        let was_tx = txq_en &: any (List.init 4 ~f:(fun j -> (txq_pin +:. j ==:. k) &: (lnk_q >:. j))) in
        let code = mux2 in_line code (mux2 (sw_rel &: was_tx) idle_q (ofi 2 3)) in
        let value = mux2 (in_line |: (code <>:. 3)) (code ==:. 1) last_v in
        let enable = mux2 (in_line |: (code <>:. 3)) ((code ==:. 0) |: ((code ==:. 1) &: ~:od)) last_e in
        last_v <-- value;
        last_e <-- enable;
        (own_now, value, enable, take))
    in
    let pin_own = concat_lsb (List.map pins ~f:(fun (a, _, _, _) -> a)) in
    let take_pins = concat_lsb (List.map pins ~f:(fun (_, _, _, t) -> t)) in
    own <-- pin_own;
    let pin_value = concat_lsb (List.map pins ~f:(fun (_, b, _, _) -> b)) in
    let pin_enable = concat_lsb (List.map pins ~f:(fun (_, _, c, _) -> c)) in
    (* released: tx carries no bit of ours, our clock rests *)
    (* [released] reads the line slot as it was (ln_q), not a START's
       pushed in t: that START does not change whether the transfer before
       let go of its pins, and the core needs [released] to let it act (on
       the new line [released] would depend on the push it allows) *)
    let tim_q = lf le_q "tim" in
    let ck_q = lf le_q "ck" in
    let c_sync_q = c_p2 &: pin_at i.pin_od ck_q &: ~:(lf le_q "edge") &: ~:(pin_at i.pin_level ck_q) &: (cnt >=:. 1) in
    let dec_np = mux tim_q [ p_run &: (cnt ==:. 0); (em ==:. m_rest) |: c_sync_q; cb_hw &: (hc ==:. 0); em ==:. m_rest ] in
    (* the S2 release (clocked_by modes 1, 3): with the queue empty and a
       word S2 holds current nothing is classified in t, so a pending bit
       is [d_v] alone (not [tx_has]: that would make [released] depend on
       this cycle's event, and the end the core makes of [released] on it) *)
    (* our clock's release completes HOLD after its idle (isa.ml 5: the end
       is the later), tx driven or not *)
    let crel_wait = crel_p &: (crel_c <>:. 0) in
    let released = ((~:drv_tx &: ~:ck_run) |: (dec_np &: (q_n ==:. 0))) &: ~:crel_wait |: ((tim_q ==:. 2) &: cb_m13 &: i.s2 &: (q_n ==:. 0) &: ~:d_v) in
    let hs_done = ((comp_rd &: (cm hw "hs" ==:. 1)) |: (comp_su &: (cm ww "hs" ==:. 1))) &: ~:ev in
    let o =
      { O.room = q_n <:. 2
      ; continues
      ; released
      ; active = q_n >:. 0
      ; hs_done
      ; ev
      ; vector
      ; rf_a_addr = x_field
      ; rf_b_addr
      ; rf_we
      ; rf_waddr
      ; rf_wdata
      ; tag = tag &: ~:kill
      ; tag_lo
      ; tag_n
      ; fl0_we
      ; fl0_addr
      ; fl0_data
      ; fl1_we
      ; fl1_addr
      ; fl1_data
      ; ch_take = tk_q
      ; ch_entry = s_entry
      ; ch_commit
      ; ch_rewind
      ; ch_push
      ; ch_push_data = acc_set
      ; ovf
      ; unf = unf_now
      ; pin_own
      ; pin_value
      ; pin_enable
      }
    in
    let inv =
      let implies a b = ~:a |: b in
      concat_lsb
        [ (* pulses: a running symbol has a length (two phases) *)
          implies (t_pul &: (em ==:. m_run)) (ptot >=:. 2)
        ; (* an item set up belongs to an open transfer *)
          implies h_set xopen
        ; (* pulses: an ours bit pending its read is on a symbol under way *)
          implies (t_pul &: d_v &: dq.ours) (em <>:. m_idle)
        ; (* a pending bit belongs to an open transfer *)
          implies d_v xopen
        ; (* an ours bit pending is on tx, but in our clock's phase 1 before
             the hold point (or waiting for an OD phase 1 to be seen high) *)
          implies (d_v &: dq.ours &: ~:drv_tx)
            (t_clk &: ((em ==:. m_run) |: (em ==:. m_wait)) &: (c_hold <>:. 0) &: (cnt <=: c_hold))
        ]
    in
    let m =
      (* named, for traces of the proofs *)
      let n s x = x -- ("bu_" ^ s) in
      { q_n = n "q_n" q_n
      ; h_set = n "h_set" h_set
      ; d_v = n "d_v" d_v
      ; d_ours = n "d_ours" dq.ours
      ; d_exh = dq.exh
      ; pend = n "pend" pend
      ; cls = n "cls" cls
      ; cls_w = n "cls_w" cls_w
      ; txc = n "txc" txc
      ; r_now = n "r_now" r_now
      ; bypass = n "bypass" bypass
      ; comp_rd = n "comp_rd" comp_rd
      ; comp_su = n "comp_su" comp_su
      ; take_now
      ; av_take =
          (let w1 = uresize (binary_to_onehot ch_w) p.channels in
           (av_eff &: ~:w1) |: mux2 s_take_ok w1 (zero p.channels))
      ; took
      ; tk_q
      ; q_empty_next
      ; drv_tx = n "drv_tx" drv_tx
      ; ck_run = n "ck_run" ck_run
      ; ours_bit_now = drv_tx
      ; em = n "em" em
      ; cnt = n "cnt" cnt
      ; lost
      ; xopen = n "xopen" xopen
      ; own
      ; tx_lane0 = txl.(0)
      ; take_pins = n "take_pins" take_pins
      ; s_push = n "s_push" s_now
      ; i_push = n "i_push" (push_ok &: ~:s_now)
      ; inv = n "inv" inv
      }
    in
    o, m

  let create ?cfg ?storage i = fst (create_with_monitor ?cfg ?storage i)
end
