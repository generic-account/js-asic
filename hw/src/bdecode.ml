(* Instruction decode of the barrel engine (barrel.ml): ISA A revision 2,
   whose encodings and semantics are hw/src/bisa.ml's (its top comment,
   sections 2-3). Every opcode and field position here is Bisa's (Bisa.F,
   Bisa.op_*, Bisa.alu_code). The pipeline only sees [Ctl].

   Register ports (D): the pair port reads Ctl.pa (A = pa's register, the
   pair for CRC), the word port Ctl.rb (B).
     ALU R/I    A = ra, B = rb (I: b = imm16)       INS: B = rd (the old value)
     CRC        A = rd's pair, B = rb               LD/ST/LDX/STX: A = ra, B = rd
     PUSH       B = rd                              B format (BEQI.., DBNZ): A = ra (25:23)
   DBNZ: the adder's a + ffff (Ctl.dbnz forces b), written to ra; taken iff
   ra <> 1 (the result is not 0), compared on a.
     P format   A = r (25:23), B = rs (6:4)
   ALU datapath (barrel.ml X): one adder (ADD ADDC SUB SUBC CMP CMPC, DBNZ),
   the logic ops, one left shifter (SHL, INS), one right shifter with an
   input select (a, reverse a, the port's q, reverse q) and a mask (SHR SAR
   EXT BREV, and IN's alignment), MOV, SEL, a one-bit result (SET, EVT,
   RDP) and PAR. Shift amounts and mask lengths come from [sh_k] / [sh_len]
   (constants of the word), from b's low 4 bits, or from rs - 1 (nr).

   Pseudo-ports 24-31 (the condition unit, Bisa section 1): the P-format
   ops decode as for a port (Ctl.port >= 24); barrel.ml's X and W stages
   send them to the cond unit instead of a tport. Ctl.p_aux is the cond
   aux (P format: aux 3:0; PCFGI: {sub 17:16, reg 25:24}); CIN is IN raw,
   its counter read the pf keep bit (Ctl.p_flags bit 1).

   An undefined opcode (Bisa.defined_opcode: 31, 45 (SFLG's, freed), 47,
   61-63; opcode 0 only as the all-zero NOP) decodes as FAIL
   #Bisa.fail_undef: the thread stops with failed set and FAIL code 255
   (host status, barrel.ml). *)
open! Base
open Hardcaml
open Signal

module Op = struct
  let alu f = Bisa.alu_code f
  let ldi = Bisa.op_ldi
  let crc = Bisa.op_crc
  let ld = Bisa.op_ld
  let st = Bisa.op_st
  let ldx = Bisa.op_ldx
  let stx = Bisa.op_stx
  let push = Bisa.op_push
  let pop = Bisa.op_pop
  let out = Bisa.op_out
  let in_ = Bisa.op_in
  let pcfg = Bisa.op_pcfg
  let pcfgi = Bisa.op_pcfgi
  let pstat = Bisa.op_pstat
  let pabort = Bisa.op_pabort
  let drv = Bisa.op_drv
  let inc = Bisa.op_inc
  let time = Bisa.op_time
  let sett = Bisa.op_sett
  let addt = Bisa.op_addt
  let rdp = Bisa.op_rdp
  let evt = Bisa.op_evt
  let b = Bisa.op_b
  let beqi = Bisa.op_beqi
  let bnei = Bisa.op_bnei
  let bltui = Bisa.op_bltui
  let dbnz = Bisa.op_dbnz
  let jmp = Bisa.op_jmp
  let call = Bisa.op_call
  let ret = Bisa.op_ret
  let done_ = Bisa.op_done
  let fail = Bisa.op_fail
  let wait = Bisa.op_wait
  let on = Bisa.op_on
  let off = Bisa.op_off
end

(* ALU result select (Ctl.alu) *)
module Alu = struct
  let add = 0 (* a + b + cin; b inverted by Ctl.sub, cin from Ctl.sub / carry *)
  let and_ = 1
  let or_ = 2
  let xor = 3
  let andn = 4
  let left = 5 (* SHL; INS (with Ctl.ins) *)
  let right = 6 (* SHR SAR EXT BREV IN: the right shifter, masked *)
  let mova = 7 (* MOV: a *)
  let movb = 8 (* LDI: b (imm16) *)
  let sel = 9
  let bit = 10 (* SET / EVT / RDP: Ctl.bsrc, zero-extended *)
  let par = 11
end

(* the right shifter's input (Ctl.r_in) *)
module Rin = struct
  let a = 0
  let rev_a = 1
  let q = 2 (* the port's result *)
  let rev_q = 3
end

(* where the shift amount comes from (Ctl.k_src) *)
module Ksrc = struct
  let const = 0 (* Ctl.sh_k *)
  let b = 1 (* b's low 4 bits *)
  let nr = 2 (* ~(rs - 1) = 16 - rs: IN nr, lsb *)
end

(* the one-bit result (Ctl.bsrc) *)
module Bsrc = struct
  let cc = 0 (* SET: cc(aux 2:0) *)
  let ev = 1 (* EVT: event source src0 *)
  let pin = 2 (* RDP: the pin's synchronised level *)
end

(* X-stage result (Ctl.res) and W-stage write source (Ctl.wsrc) *)
module Res = struct
  let alu = 0
  let time = 1
  let status = 2
end

module Wsrc = struct
  let res = 0
  let mem = 1
  let crc = 2
  let zero = 3 (* POP nowait on an empty channel (set in X) *)
end

(* Ctl.p_op; Ctl.fused makes IN an INC *)
module Pop = struct
  let none = 0
  let out = 1
  let in_ = 2
  let at = 3
  let cfg = 4
  let stat = 5
  let abort = 6
  let drive = 7
end

(* Ctl.ch_op *)
module Chop = struct
  let none = 0
  let push = 1 (* PUSH, INC *)
  let pop = 2
end

(* Ctl.fl_src: where the written flags come from *)
module Flsrc = struct
  let alu = 0 (* Z N from the result, C from the adder / shifters; P from the port's event *)
  let pop = 3 (* POP nowait: P = empty *)
end

(* Ctl.cmpi *)
module Cmpi = struct
  let none = 0
  let eq = 1
  let ne = 2
  let ltu = 3
end

(* event sources (Bisa's) *)
module Src = struct
  let tx_ready p = Bisa.src_port p 0
  let rx_valid p = Bisa.src_port p 1
  let event p = Bisa.src_port p 2
  let pin_low p = Bisa.src_pin_low p
  let level k = Bisa.src_level k
  let fired k = Bisa.src_fired k
  let has_data c = Bisa.src_chan c 0
  let has_room c = Bisa.src_chan c 1
  let t = Bisa.src_t
  let always = Bisa.src_always
  let never = Bisa.src_none
end

module Ctl = struct
  type 'a t =
    { rd : 'a [@bits 3] (* register written *)
    ; pa : 'a [@bits 3] (* pair-port read: A = pa's register, the pair = pa's pair *)
    ; rb : 'a [@bits 3] (* B-port read *)
    ; rd_a : 'a (* the A operand is a real register read (Bisa.effects): pa's word, or (CRC wide) its pair *)
    ; rd_b : 'a (* the B operand is a real register read (Bisa.effects): rb's word *)
    ; use_imm : 'a (* b = imm instead of the B read *)
    ; imm : 'a [@bits 16] (* imm16, or aux *)
    ; alu : 'a [@bits 4]
    ; sub : 'a (* invert b, carry in 1 (or ~C); C out = borrow *)
    ; carry : 'a (* carry in from C *)
    ; ins : 'a (* left: merge into B (INS) *)
    ; sar : 'a (* right: sign fill *)
    ; r_in : 'a [@bits 2] (* Rin *)
    ; k_src : 'a [@bits 2] (* Ksrc *)
    ; sh_k : 'a [@bits 4]
    ; len_nr : 'a (* mask length - 1 = rs - 1, else sh_len *)
    ; sh_len : 'a [@bits 4] (* mask length - 1 *)
    ; sel_c : 'a (* SEL on C, else Z *)
    ; bsrc : 'a [@bits 2]
    ; wr : 'a (* write rd *)
    ; wsrc : 'a [@bits 2]
    ; res : 'a [@bits 2]
    ; fl_we : 'a [@bits 4] (* Z C N P *)
    ; fl_src : 'a [@bits 2]
    ; z_chain : 'a (* Z = old Z & result zero (ADDC SUBC CMPC) *)
    ; crc : 'a
    ; crc_wide : 'a (* rd:rd+1, else rd alone *)
    ; br : 'a
    ; dbnz : 'a (* ra := ra - 1 (b forced to ffff); taken iff ra <> 1 *)
    ; cc : 'a [@bits 3]
    ; cmpi : 'a [@bits 2]
    ; imm8 : 'a [@bits 8]
    ; target : 'a [@bits 12]
    ; call : 'a
    ; ret : 'a
    ; mem_ld : 'a
    ; mem_st : 'a
    ; mem_x : 'a (* address ra + imm, else page + imm *)
    ; ch_op : 'a [@bits 2]
    ; ch : 'a [@bits 3]
    ; nowait : 'a (* POP: no block when empty *)
    ; p_op : 'a [@bits 3]
    ; fused : 'a (* INC (p_op in, ch_op push) *)
    ; port : 'a [@bits 5]
    ; p_n : 'a [@bits 4] (* n - 1; PCFG: the register (f[1:0]) *)
    ; p_nr : 'a (* n from rs *)
    ; p_flags : 'a [@bits 7] (* f[10:4]: the item flags; PCFG: sub *)
    ; p_aux : 'a [@bits 4] (* DRV: level 1:0; a pseudo-port's cond aux *)
    ; p_msb : 'a (* OUT: the low n bits MSB first *)
    ; sett : 'a
    ; addt : 'a
    ; addt_now : 'a (* ADDT base: now, else T *)
    ; wait : 'a
    ; src0 : 'a [@bits 7] (* WAIT src0; EVT's src *)
    ; src1 : 'a [@bits 7]
    ; on : 'a
    ; on_k : 'a [@bits 2]
    ; on_src : 'a [@bits 7]
    ; off : 'a
    ; done_ : 'a
    ; fail : 'a
    }
  [@@deriving hardcaml]
end

let decode (w : Signal.t) : Signal.t Ctl.t =
  let f (hi, lo) = select w hi lo in
  let op = f Bisa.F.op in
  (* area study 2 (Area2_var): AREA2=rmop=INC+EVT+.. decodes those opcodes
     as undefined (ALU ops by name, others by Bisa's op_ name) *)
  let removed =
    List.filter_map (Area2_var.list "rmop") ~f:(fun n ->
      match n with
      | "INC" -> Some Bisa.op_inc | "RDP" -> Some Bisa.op_rdp | "EVT" -> Some Bisa.op_evt
      | "DBNZ" -> Some Bisa.op_dbnz | "CALL" -> Some Bisa.op_call | "RET" -> Some Bisa.op_ret
      | "LDX" -> Some Bisa.op_ldx | "STX" -> Some Bisa.op_stx | "BLTUI" -> Some Bisa.op_bltui
      | "TIME" -> Some Bisa.op_time | "PSTAT" -> Some Bisa.op_pstat | "B" -> Some Bisa.op_b
      | n -> (match List.find Bisa.alu_ops ~f:(fun a -> String.equal (Bisa.alu_name a) n) with
              | Some a -> Some (Bisa.alu_code a) | None -> failwith ("AREA2 rmop " ^ n)))
  in
  let is k = if List.mem removed k ~equal:Int.equal then gnd else op ==:. k in
  let any l = List.fold l ~init:gnd ~f:(fun acc k -> acc |: is k) in
  let alu l = any (List.map l ~f:Op.alu) in
  let is_alu = (op >=:. 1) &: (op <=:. Bisa.op_alu_last) in
  (* an undefined opcode: FAIL #Bisa.fail_undef *)
  let undef =
    let defined = List.fold (List.init 64 ~f:Fn.id) ~init:gnd ~f:(fun acc k -> if Bisa.defined_opcode k then acc |: is k else acc) in
    ~:defined &: ~:(is 0 &: (sel_bottom w 26 ==:. 0))
  in
  let rd = f Bisa.F.rd
  and ra = f Bisa.F.ra
  and rb = f Bisa.F.rb
  and rs = f Bisa.F.rs in
  let imm_bit = bit w Bisa.F.imm_bit in
  let imm = f Bisa.F.imm in
  let aux4 = f Bisa.F.aux in
  let abit k = bit aux4 k in
  let b_fmt = any [ Op.beqi; Op.bnei; Op.bltui; Op.dbnz ] in
  let p_fmt = any [ Op.out; Op.in_; Op.pcfg; Op.pstat; Op.pabort; Op.drv; Op.inc; Op.rdp ] in
  let is_in = any [ Op.in_; Op.inc ] in
  let is_ins = is (Op.alu Bisa.INS) in
  let pa = mux2 (is Op.crc |: b_fmt |: p_fmt) rd ra in
  let rb_read =
    mux2 (any [ Op.st; Op.stx; Op.push ] |: is_ins) rd (mux2 p_fmt rs rb)
  in
  let dbnz = is Op.dbnz in
  let pcfgi = is Op.pcfgi in
  (* PCFGI: wd = imm16 (W takes it for the A read) *)
  let use_imm = ((is_alu |: is Op.addt) &: imm_bit) |: is Op.ldi |: pcfgi in
  let c4 k = of_int ~width:4 k in
  let c2 k = of_int ~width:2 k in
  let table l ~default = List.fold l ~init:default ~f:(fun acc (c, v) -> mux2 c v acc) in
  let alu_sel =
    table
      ~default:(c4 Alu.add)
      [ alu Bisa.[ AND; TST ], c4 Alu.and_
      ; alu Bisa.[ OR ], c4 Alu.or_
      ; alu Bisa.[ XOR ], c4 Alu.xor
      ; alu Bisa.[ ANDN ], c4 Alu.andn
      ; alu Bisa.[ SHL; INS ], c4 Alu.left
      ; alu Bisa.[ SHR; SAR; EXT; BREV ] |: is_in, c4 Alu.right
      ; alu Bisa.[ MOV ], c4 Alu.mova
      ; is Op.ldi, c4 Alu.movb
      ; alu Bisa.[ SEL ], c4 Alu.sel
      ; alu Bisa.[ SET ] |: any [ Op.evt; Op.rdp ], c4 Alu.bit
      ; alu Bisa.[ PAR ], c4 Alu.par
      ]
  in
  let arith = alu Bisa.[ ADD; ADDC; SUB; SUBC; CMP; CMPC ] in
  let sub = alu Bisa.[ SUB; SUBC; CMP; CMPC ] in
  let carry = alu Bisa.[ ADDC; SUBC; CMPC ] in
  let shift = alu Bisa.[ SHL; SHR; SAR ] in
  (* IN's alignment: lsb q >> (16 - n), msb reverse q masked to n, raw q *)
  (* CIN (IN on a pseudo-port 24..31): r := the entry's word as it is;
     decode_a reads no n, aux or rs for it (the encoder writes n 15, raw) *)
  let cin = is Op.in_ &: (select (f Bisa.F.port) 4 3 ==:. 3) in
  let in_raw = (if Area2_var.on "noinraw" then gnd else abit Bisa.F.a_raw) |: cin
  and in_msb = abit Bisa.F.a_msb &: ~:(abit Bisa.F.a_raw) &: ~:cin
  (* nr (n from rs) is OUT's and IN's only (Bisa.decode_a): INC and CIN
     ignore aux bit 1 *)
  and nr = abit Bisa.F.a_nr &: any [ Op.out; Op.in_ ] &: ~:cin in
  let pn = f Bisa.F.n in
  let r_in =
    mux2 is_in (mux2 in_msb (c2 Rin.rev_q) (c2 Rin.q)) (mux2 (is (Op.alu Bisa.BREV)) (c2 Rin.rev_a) (c2 Rin.a))
  in
  let in_lsb = is_in &: ~:in_raw &: ~:in_msb in
  let k_src =
    table ~default:(c2 Ksrc.const) [ shift, c2 Ksrc.b; in_lsb &: nr, c2 Ksrc.nr ]
  in
  let sh_k =
    table
      ~default:(select imm 3 0) (* EXT / INS pos *)
      [ is (Op.alu Bisa.BREV), ~:(select imm 3 0); is_in, mux2 in_lsb ~:pn (zero 4) ]
  in
  let len_nr = is_in &: nr &: ~:in_raw in
  let sh_len =
    table ~default:(ones 4) [ alu Bisa.[ EXT; INS ], select imm 7 4; is_in &: ~:in_raw, pn ]
  in
  let writes_alu = is_alu &: ~:(alu Bisa.[ CMP; CMPC; TST ]) in
  let wr =
    writes_alu
    |: dbnz
    |: any [ Op.ldi; Op.ld; Op.ldx; Op.pop; Op.in_; Op.pstat; Op.time; Op.rdp; Op.evt ]
  in
  let wsrc =
    mux2 (any [ Op.ld; Op.ldx; Op.pop ]) (c2 Wsrc.mem) (mux2 (is Op.crc) (c2 Wsrc.crc) (c2 Wsrc.res))
  in
  let res = mux2 (is Op.time) (c2 Res.time) (mux2 (is Op.pstat) (c2 Res.status) (c2 Res.alu)) in
  (* flags: bit 0 Z, 1 C, 2 N, 3 P *)
  let zn = is_alu &: ~:(alu Bisa.[ SEL; SET ]) in
  let pop_nw = if Area2_var.on "nonowait" then gnd else is Op.pop &: bit imm Bisa.F.m_nowait in
  let fl_we =
    concat_lsb
      [ zn
      ; arith |: shift
      ; zn &: ~:(alu Bisa.[ PAR ])
      ; is_in |: pop_nw
      ]
  in
  let fl_src = mux2 (is Op.pop) (c2 Flsrc.pop) (c2 Flsrc.alu) in
  let p_op =
    let c k = of_int ~width:3 k in
    let at = is Op.out &: abit Bisa.F.a_at in
    table
      ~default:(c Pop.none)
      [ is Op.out, c Pop.out
      ; at, c Pop.at
      ; is_in, c Pop.in_
      ; is Op.pcfg |: pcfgi, c Pop.cfg
      ; is Op.pstat, c Pop.stat
      ; is Op.pabort, c Pop.abort
      ; is Op.drv, c Pop.drive
      ]
  in
  let fused = is Op.inc in
  let ch_op =
    table
      ~default:(c2 Chop.none)
      [ any [ Op.push; Op.inc ], c2 Chop.push; is Op.pop, c2 Chop.pop ]
  in
  let cmpi =
    table
      ~default:(c2 Cmpi.none)
      [ is Op.beqi, c2 Cmpi.eq; is Op.bnei, c2 Cmpi.ne; is Op.bltui, c2 Cmpi.ltu ]
  in
  let set = is (Op.alu Bisa.SET) in
  (* the registers the op really reads (Bisa.effects; barrel.ml's Hz
     takes its RAW hazards from these): the A word (pa), the B word (rb).
     Not reads: SET, LDI, PCFGI (its reg field overlaps rd / pa), AT, DRV,
     INC (rd holds the channel), an OUT that neither drives, keeps
     nor sends a segment (its word is not used; an RX word's is the hunt
     pattern under mode hs: Bisa version 4) *)
  let pf_bit k = bit (f Bisa.F.pf) k in
  let out_word = is Op.out &: ~:(abit Bisa.F.a_at) &: (pf_bit 0 |: pf_bit 1 |: pf_bit 4) in
  let rd_a =
    (is_alu &: ~:set)
    |: any [ Op.crc; Op.ldx; Op.stx; Op.sett; Op.pcfg ]
    |: b_fmt
    |: out_word
  in
  let rd_b =
    (is_alu &: ~:imm_bit &: ~:(alu Bisa.[ MOV; EXT; BREV; PAR; SET ]))
    |: is_ins (* the merge reads rd (rb_read), in the I form too *)
    |: any [ Op.crc; Op.st; Op.stx; Op.push ]
    |: (is Op.addt &: ~:imm_bit)
    (* aux bit 0 (at) is OUT's only: IN ignores it (decode_a) *)
    |: (((is Op.out &: ~:(abit Bisa.F.a_at)) |: is Op.in_) &: nr)
  in
  { rd
  ; pa
  ; rb = rb_read
  ; rd_a
  ; rd_b
  ; use_imm
  ; imm
  ; alu = alu_sel
  ; sub
  ; carry
  ; ins = is_ins
  ; sar = is (Op.alu Bisa.SAR)
  ; r_in
  ; k_src
  ; sh_k
  ; len_nr
  ; sh_len
  ; sel_c = lsb imm (* aux bit 0: aux = word 15:0 in both forms (Bisa section 3) *)
  ; bsrc = table ~default:(c2 Bsrc.cc) [ is Op.evt, c2 Bsrc.ev; is Op.rdp, c2 Bsrc.pin ]
  ; wr
  ; wsrc
  ; res
  ; fl_we
  ; fl_src
  ; z_chain = carry
  ; crc = is Op.crc
  ; crc_wide = (if Area2_var.on "nowide" then gnd else bit imm Bisa.F.c_wide)
  ; br = any [ Op.b; Op.jmp ] |: b_fmt
  ; cc = mux2 (is Op.b) (f Bisa.F.cc) (mux2 set (select imm 2 0) (zero 3))
  ; cmpi
  ; imm8 = mux2 undef (of_int ~width:8 Bisa.fail_undef) (f Bisa.F.imm8)
  ; dbnz
  ; target = f Bisa.F.target
  ; call = is Op.call
  ; ret = is Op.ret
  ; mem_ld = any [ Op.ld; Op.ldx ]
  ; mem_st = any [ Op.st; Op.stx ]
  ; mem_x = any [ Op.ldx; Op.stx ]
  ; ch_op
  ; ch = mux2 fused rd rb
  ; nowait = pop_nw
  ; p_op
  ; fused
  ; port = f Bisa.F.port
  ; p_n = mux2 pcfgi (uresize (f Bisa.F.ci_reg) 4) (mux2 (is Op.pcfg) (uresize (select aux4 1 0) 4) pn)
  ; p_nr = nr &: any [ Op.out; Op.in_ ]
  ; p_flags = mux2 pcfgi (uresize (f Bisa.F.ci_sub) 7) (f Bisa.F.pf)
  ; p_aux = mux2 pcfgi (f Bisa.F.ci_sub @: f Bisa.F.ci_reg) aux4
  ; p_msb = is Op.out &: abit Bisa.F.a_msb
  ; sett = is Op.sett
  ; addt = is Op.addt
  ; addt_now = lsb rd
  ; wait = is Op.wait
  ; src0 = mux2 (is Op.evt) (select imm 6 0) (f Bisa.F.src0)
  ; src1 = f Bisa.F.src1
  ; on = is Op.on
  ; on_k = f Bisa.F.on_k
  ; on_src = f Bisa.F.on_src
  ; off = is Op.off
  ; done_ = is Op.done_
  ; fail = is Op.fail |: undef
  }
;;

(* Assembler, for tests: Bisa ops with labels, encoded by Bisa.encode_a;
   [assemble] resolves labels (two passes). *)
module Asm = struct
  module B = Bisa

  type item =
    | Label of string
    | I of ((string -> int) -> B.op)

  let k o = I (fun _ -> o)
  let label s = Label s
  let op = k

  (* ALU, register and immediate forms *)
  let alu ?(aux = 0) f rd ra rb = k (B.Alu { f; rd; ra; b = B.R rb; aux })
  let alui f rd ra imm = k (B.Alu { f; rd; ra; b = B.I imm; aux = (if B.takes_aux f then imm land 0xFFFF else 0) })
  let add rd ra rb = alu B.ADD rd ra rb
  let addi rd ra imm = alui B.ADD rd ra imm
  let sub rd ra rb = alu B.SUB rd ra rb
  let subi rd ra imm = alui B.SUB rd ra imm
  let andi rd ra imm = alui B.AND rd ra imm
  let ori rd ra imm = alui B.OR rd ra imm
  let xori rd ra imm = alui B.XOR rd ra imm
  let shli rd ra n = alui B.SHL rd ra n
  let shri rd ra n = alui B.SHR rd ra n
  let cmp ra rb = alu B.CMP 0 ra rb
  let cmpi ra imm = alui B.CMP 0 ra imm
  let mov rd ra = alu B.MOV rd ra 0
  let ldi rd imm = k (B.Ldi { rd; imm })
  let ext rd ra ~pos ~len = alu ~aux:(pos lor ((len - 1) lsl 4)) B.EXT rd ra 0
  let ins rd ra ~pos ~len = alu ~aux:(pos lor ((len - 1) lsl 4)) B.INS rd ra 0
  let brev rd ra n = alu ~aux:(n - 1) B.BREV rd ra 0
  let par rd ra = alu B.PAR rd ra 0
  let set cc rd = alu ~aux:(B.cc_code cc) B.SET rd 0 0
  let sel ?(on_c = false) rd ra rb = alu ~aux:(Bool.to_int on_c) B.SEL rd ra rb

  let crc ?(n = 8) ?(lsb = false) ?(hi = false) ?(poly = 0) ?(wide = false) rd rb =
    k (B.Crc { rd; rb; n; lsb; hi; poly; wide })
  ;;

  (* memory, channels *)
  let ld rd off = k (B.Ld { rd; off })
  let ldx rd ra off = k (B.Ldx { rd; ra; off })
  let st rd off = k (B.St { rd; off })
  let stx rd ra off = k (B.Stx { rd; ra; off })
  let push ch rd = k (B.Push { ch; rd; pair = false })
  let pop ?(nowait = false) rd ch = k (B.Pop { rd; ch; pair = false; nowait })

  (* ports *)
  let out ?(f = B.tx_flags) ?(msb = false) ?nr p r n =
    k (B.Out { p; r; n = (match nr with Some rs -> B.Nr rs | None -> B.N n); f; msb })
  ;;

  let in_ ?(al = B.Lsb) ?nr r p n = k (B.In { r; p; n = (match nr with Some rs -> B.Nr rs | None -> B.N n); al })
  let at p = k (B.At { p })
  let drv p level = k (B.Drv { p; level })
  let pcfg ?(sub = 0) p reg r = k (B.Pcfg { p; reg; sub; b = B.R r })
  let pcfgi ?(sub = 0) p reg imm = k (B.Pcfg { p; reg; sub; b = B.I imm })
  let pstat r p = k (B.Pstat { r; p })
  let pabort p = k (B.Pabort { p })
  let inc ?(al = B.Lsb) ch p n = k (B.Inc { ch; p; n; al })

  (* the condition unit: CIN, and a cond command (PCFGI 24 + e, aux) *)
  let cin ?(cnt = false) r e = k (B.Cin { r; k = e; cnt })
  let ccmd e aux imm = k (B.Pcfg { p = B.cond_port e; reg = aux; sub = 0; b = B.I imm })
  let ccmdr e aux r = k (B.Pcfg { p = B.cond_port e; reg = aux; sub = 0; b = B.R r })

  (* time *)
  let time rd = k (B.Time { rd })
  let sett ra = k (B.Sett { ra })
  let addt ?(now = false) imm = k (B.Addt { b = B.I imm; base = Bool.to_int now })
  let addtr ?(now = false) rb = k (B.Addt { b = B.R rb; base = Bool.to_int now })
  let rdp rd p = k (B.Rdp { rd; p })
  let evt rd src = k (B.Evt { rd; src })

  (* control *)
  let b ?(cc = B.Always) l = I (fun f -> B.B { cc; target = f l })
  let jmp l = I (fun f -> B.Jmp { target = f l })
  let bz l = b ~cc:B.Z l
  let bnz l = b ~cc:B.NZ l
  let bc l = b ~cc:B.C l
  let bnc l = b ~cc:B.NC l
  let bi kind ra imm l = I (fun f -> B.Bi { kind; ra; imm; target = f l })
  let beqi ra imm l = bi B.Beq ra imm l
  let bnei ra imm l = bi B.Bne ra imm l
  let bltui ra imm l = bi B.Bltu ra imm l
  let dbnz ra l = I (fun f -> B.Dbnz { ra; target = f l })
  let call l = I (fun f -> B.Call { target = f l })
  let ret = k B.Ret

  let wait ?(src1 = B.src_none) ?(l = "") src0 =
    I (fun f -> B.Wait { src0; src1; target = (if String.is_empty l then 0 else f l) })
  ;;

  let on entry src l = I (fun f -> B.On { entry; src; target = f l })
  let off mask = k (B.Off { mask })
  let done_ = k B.Done
  let fail e = k (B.Fail { e })
  let nop = k B.Nop

  (* the ops, labels resolved; [org]: the address of the first word *)
  let ops ?(org = 0) items =
    let tbl = Hashtbl.create (module String) in
    let _ =
      List.fold items ~init:org ~f:(fun pc -> function
        | Label s ->
          Hashtbl.set tbl ~key:s ~data:pc;
          pc
        | I _ -> pc + 1)
    in
    let find s =
      match Hashtbl.find tbl s with
      | Some a -> a
      | None -> failwith ("Asm: unknown label " ^ s)
    in
    List.filter_map items ~f:(function
      | Label _ -> None
      | I f -> Some (f find))
  ;;

  let assemble ?org items = List.map (ops ?org items) ~f:B.encode_a
end
