(* The barrel engine's instruction sets: ISA A (32-bit words, one op each)
   and ISA B (64-bit words, two ops each). The one source of truth for both
   encodings: the RTL decoder (bdecode.ml) and the compiler (compile/
   barrel_*.ml) take every field from here. Plain OCaml, like isa.ml.

   =====================================================================
   1. Machine (docs/studies/barrel-study.md sections 1-2)
   =====================================================================
   8 threads share one 4-stage pipeline (F D X W) through an 8-entry slot
   table; a thread owning k slots issues k ops (A) or words (B) per 8
   cycles, at most ceil(8/k) cycles apart. Depth 4: no hazards between a
   thread's own instructions when k <= 2; at k > 2 a result is visible to
   the instruction 4 cycles later (bdecode's job: interlock or forward;
   the compiler assumes it is visible to the next instruction).
   Per thread: PC/LR (12 bits, one CALL level), flags Z C N P, the timer
   compare T (16 bits, against the 16-bit time base), r0..r7 (16 bits;
   pairs r0:r1 .. r6:r7 for CRC-32), a data page (LD/ST [page + imm]), up
   to 4 ~on entries, a 2-entry timed-drive queue, 8 watch slots, 8 soft
   flags.

   Event sources (6 bits), as one thread sees them:
   | 0x00-0x1F | port p (0..7) x 4: 4p+0 tx room, +1 rx data, +2 event   |
   |           | (sticky: bit error, lost arbitration, hunt timeout),    |
   |           | +3 end (rx ended by its end condition)                  |
   | 0x20-0x2F | channel c (0..7) x 2: 0x20+2c data >= threshold, +1 room|
   | 0x30-0x37 | the thread's watch slot w (a LUT over <= 4 inputs: pin  |
   |           | levels/edges, other slots, soft flags; optional "held   |
   |           | for t cycles" counter on its output: the DSL's stable)  |
   | 0x38      | T reached (time base == T)                              |
   | 0x39      | host stop                                               |
   | 0x3F      | none                                                    |

   =====================================================================
   2. Ports (timed, one per line's pins; the minimal port)
   =====================================================================
   Kept in the port only what an instruction cannot react to in time:
   - timing: period (bit counter, sample point, hard sync, SJW resync),
     clocked (one of 4 clock blocks: t_low, t_high, t_hold, idle; pauses
     while it has no bits; open-drain stretch), clocked_by (synced pin,
     sample edge, t_hold); up to 4 lanes;
   - coding: NRZ or Manchester; MSB- or LSB-first (of the n bits of an
     OUT/IN word); push-pull, open-drain, tri-state;
   - readback: mon (compare each bit read with the bit sent: sticky bit
     error) and arb (a 1 sent and a 0 read: lost; tx releases, rx keeps
     going); the sample delay for our clock (round trip 3);
   - hunt: a <= 16-bit pattern on the rx shift register, with a bit-count
     limit (~within) that sets the event;
   - end: rx ends on a watch slot (stream ~until) or an idle time; IN
     then returns the partial word (P = 1, rd = bits, PSTAT = count).
   Not in the port (software, more slots): bit stuffing, NRZI, character
   framing (start, parity, stop), pulse symbols (timed drives / samples).
   Buffers: a 32-bit TX bit FIFO (shift register + one word) and a 32-bit
   RX bit FIFO. OUT p, ra, n appends n (1..16) bits (blocks while < n
   free); IN rd, p, n takes n bits (blocks until n are there, or rx ends).
   A send starts shifting once its TX FIFO holds 16 bits, or at an OUT
   with last, or when the thread blocks on anything else (assumed: lets
   software prefill before the first deadline).
   The port shifts while it has bits; a period line that runs dry
   releases tx (an underrun: the frame is broken: the checker's due rule),
   our clock pauses. A port command (PSTART) queues one deep, so a
   character receive re-arms on the next start bit without a gap.
   Assumptions added to the study (marked (assumed) below): the bit FIFOs,
   the queued PSTART, the cap flag (reads of sent bits go to the RX FIFO:
   by_receiver slots and arbitration), IN's partial end word, per-thread
   watch slots, the 2-entry drive queue, TSMP, soft flags, the send's
   16-bit start threshold.

   =====================================================================
   3. ISA A: 32-bit words, one op
   =====================================================================
   | fmt | 31:26 | 25:23 | 22:20 | 19:17 | 16 | 15:0                     |
   |-----|-------|-------|-------|-------|----|--------------------------|
   | R   | op    | rd    | ra    | rb    | 0  | aux                      |
   | I   | op    | rd    | ra    | -     | 1  | imm16                    |
   | M   | op    | rd    | ra    | ch    | 0  | imm16 (offset / flags)   |
   | B   | op    | ra    | cc    | imm8 (19:12) | target (11:0)       |
   | P   | op    | r     | port  | n (19:15) | flags (14:10) | rs (9:7) | aux (6:0) |
   | W   | op    | src0 (25:20) | src1 (19:14) | entry (13:12) | target (11:0) |
   ALU (R or I): rd := ra f b, b = rb (R) or imm16 (I). ADD ADDC SUB SUBC
   set Z C N (C = carry; SUB: C = borrow); AND OR XOR ANDN MOV set Z N;
   SHL SHR by b (0..16; C = the last bit out, Z N); CMP CMPC: flags of
   ra - b (CMPC chains: Z only if Z was set); SEL rd := (aux0 ? C : Z) ?
   ra : b; SET rd := cc(aux 2:0) ? 1 : 0; EXT rd := ra[pos +: len]; INS
   rd[pos +: len] := ra[len-1:0] (aux: pos 3:0, len-1 7:4); BREV rd :=
   ra's low n bits reversed (aux 3:0 = n-1); PAR rd := xor of ra's bits
   (Z = even). LDI rd := imm16.
   CRC (R): rd (rd:rd+1 if the poly's width > 16) steps over n = aux 2:0
   + 1 bits of rb's low byte (aux 4: high byte), wire order lsb first if
   aux 3, MSB-aligned register, poly = chip table entry aux 6:5.
   Memory (M): LD rd, [page + imm]; ST rd, [page + imm]; LDX rd, [ra +
   imm]. Channels: PUSH ch, rd (imm0: two bytes, low first; P := dropped);
   POP rd, ch (imm0: two bytes; imm1: no wait, rd := 0 and P := 1 when
   empty); CHK ch: Z := no data (from-host) / no room (to-host).
   Ports (P): OUT p, r, n (n = 0: count from rs; flags: oe (drive; else
   release), mon, arb, cap, last (release after these bits)); IN r, p, n
   (P := ended, partial); PSTART p, aux (0 now, 1 at T, 2 on watch rs, 3
   hunt; a receive); PCFG p, aux field, r (run-time period, hunt pattern,
   within, select config set aux 6:4); PSTAT r, p, aux (0 stamp, 1 count
   of the partial word, 2 events); PABORT p (a cut: drop both FIFOs,
   release).
   Time: TIME rd; SETT ra (T := ra); ADDT b (R/I; T := base + b, base
   (rd field) 0 T, 1 now, 2 the stamp: the cycle the last WAIT's source
   fired); DRV pin(19:15), level(14:13: 0 low, 1 high, 2 released), at-T(12)
   (queues; blocks while 2 are pending); TSMP rd, pin (blocks until T,
   rd := the pin); RDP rd, pin; EVT rd, src (rd := the source's level);
   SFLG k, ra (soft flag k := ra != 0, for watch slots).
   Control (B): B cc, L (cc 0 always, 1 Z, 2 NZ, 3 C, 4 NC, 5 N, 6 NP, 7
   P); BEQI BNEI BLTUI ra, #imm8, L; JMP L; CALL L (LR := PC + 1; one
   level); RET; DONE (ends the transaction: ports and drives rest); FAIL
   #imm8. WAIT src0, src1 (blocks until either; Z := src1 fired); ON
   entry, src, L (arm ~on entry: on a 0 -> 1 of src the thread jumps to
   L, cutting the blocking op); OFF mask (target 3:0). NOP = all zeros.

   =====================================================================
   4. ISA B: 64-bit words, two ops
   =====================================================================
   | 63:32: slot X, an A word of the compute class | 31:0: slot Y, any A word |
   Compute class: ALU, LDI, SET, CRC, LD, ST, LDX, TIME, EVT, RDP, NOP.
   Both slots read registers and flags as the word starts; rules:
   - X and Y write different registers;
   - Y reads no register X writes; a Y branch (B cc) may read the flags X
     sets (compare and branch in one word); otherwise Y sets the flags;
   - at most one data-SRAM access (LD ST LDX PUSH POP) per word;
   - only Y may block (port, channel, WAIT, DRV, TSMP) or jump; X
     retires with Y (a blocked Y holds the whole word, X writes once).
   Branch targets are B word addresses.
   B's cost: 2 ALUs, an RF with 4 reads and 2 writes, a 64-bit program
   macro. *)

(* Interface version (docs/flow.md): bump with any encoding change; the
   image (hw/src/bhost.ml) holds words of this encoding. *)
let version = 1

(* ---------------- Ops ---------------- *)

type reg = int (* 0..7 *)

type alu = ADD | ADDC | SUB | SUBC | AND | OR | XOR | ANDN | SHL | SHR | CMP | CMPC | MOV | SEL | SET | EXT | INS | BREV | PAR

type src = R of reg | I of int (* imm16 *)

type cc = Always | Z | NZ | C | NC | N | NP | P

type count = N of int (* 1..16 *) | Nr of reg

type pflags = { oe : bool; mon : bool; arb : bool; cap : bool; last : bool }

let no_flags = { oe = true; mon = false; arb = false; cap = false; last = false }

type bi = Beq | Bne | Bltu

type op =
  | Nop
  | Alu of { f : alu; rd : reg; ra : reg; b : src; aux : int }
  | Ldi of { rd : reg; imm : int }
  | Crc of { rd : reg; rb : reg; n : int; lsb : bool; hi : bool; poly : int }
  | Ld of { rd : reg; off : int }
  | St of { rd : reg; off : int }
  | Ldx of { rd : reg; ra : reg; off : int }
  | Push of { ch : int; rd : reg; pair : bool }
  | Pop of { rd : reg; ch : int; pair : bool; nowait : bool }
  | Chk of { ch : int }
  | Out of { p : int; r : reg; n : count; fl : pflags }
  | In of { r : reg; p : int; n : count }
  | Pstart of { p : int; mode : int; rs : reg }
  | Pcfg of { p : int; field : int; r : reg }
  | Pstat of { r : reg; p : int; what : int }
  | Pabort of { p : int }
  | Time of { rd : reg }
  | Sett of { ra : reg }
  | Addt of { b : src; base : int (* 0 T, 1 now, 2 stamp: the cycle the last WAIT's source fired *) }
  | Drv of { pin : int; level : int; at_t : bool }
  | Tsmp of { rd : reg; pin : int }
  | Rdp of { rd : reg; pin : int }
  | Evt of { rd : reg; src : int }
  | Sflg of { k : int; ra : reg }
  | B of { cc : cc; target : int }
  | Bi of { kind : bi; ra : reg; imm : int; target : int }
  | Jmp of { target : int }
  | Call of { target : int }
  | Ret
  | Done
  | Fail of { e : int }
  | Wait of { src0 : int; src1 : int }
  | On of { entry : int; src : int; target : int }
  | Off of { mask : int }

let src_none = 0x3F
let src_t = 0x38
let src_stop = 0x39
let src_port p k = (4 * p) + k
let src_chan c k = 0x20 + (2 * c) + k
let src_watch w = 0x30 + w

(* ---------------- Opcodes ---------------- *)

let alu_ops = [ ADD; ADDC; SUB; SUBC; AND; OR; XOR; ANDN; SHL; SHR; CMP; CMPC; MOV; SEL; SET; EXT; INS; BREV; PAR ]

let alu_code f =
  let rec ix i = function [] -> assert false | g :: r -> if g = f then i else ix (i + 1) r in
  1 + ix 0 alu_ops

(* 1..19 ALU; then the rest *)
let op_ldi = 20
and op_crc = 21
and op_ld = 22
and op_st = 23
and op_ldx = 24
and op_push = 25
and op_pop = 26
and op_chk = 27
and op_out = 28
and op_in = 29
and op_pstart = 30
and op_pcfg = 31
and op_pstat = 32
and op_pabort = 33
and op_time = 34
and op_sett = 35
and op_addt = 36
and op_drv = 37
and op_tsmp = 38
and op_rdp = 39
and op_evt = 40
and op_sflg = 41
and op_b = 42
and op_bi = 43 (* +0 eq, +1 ne, +2 ltu *)
and op_jmp = 46
and op_call = 47
and op_ret = 48
and op_done = 49
and op_fail = 50
and op_wait = 51
and op_on = 52
and op_off = 53

let cc_code = function Always -> 0 | Z -> 1 | NZ -> 2 | C -> 3 | NC -> 4 | N -> 5 | NP -> 6 | P -> 7
let cc_of = function 0 -> Always | 1 -> Z | 2 -> NZ | 3 -> C | 4 -> NC | 5 -> N | 6 -> NP | _ -> P

(* ---------------- A encoding ---------------- *)

let bad fmt = Printf.ksprintf invalid_arg fmt
let chk what v bits = if v < 0 || v >= 1 lsl bits then bad "Bisa: %s = %d does not fit %d bits" what v bits
let fld v lo = v lsl lo
let get w lo bits = (w lsr lo) land ((1 lsl bits) - 1)

let r_word op rd ra rb aux =
  chk "rd" rd 3;
  chk "ra" ra 3;
  chk "rb" rb 3;
  chk "aux" aux 16;
  fld op 26 lor fld rd 23 lor fld ra 20 lor fld rb 17 lor aux

let i_word op rd ra imm =
  chk "rd" rd 3;
  chk "ra" ra 3;
  let imm = imm land 0xFFFF in
  fld op 26 lor fld rd 23 lor fld ra 20 lor fld 1 16 lor imm

let m_word op rd ra ch imm =
  chk "ch" ch 3;
  chk "imm" imm 16;
  fld op 26 lor fld rd 23 lor fld ra 20 lor fld ch 17 lor imm

let b_word op ra cc imm8 target =
  chk "ra" ra 3;
  chk "imm8" imm8 8;
  chk "target" target 12;
  fld op 26 lor fld ra 23 lor fld cc 20 lor fld imm8 12 lor target

let p_word op r port n flags rs aux =
  chk "r" r 3;
  chk "port" port 3;
  chk "n" n 5;
  chk "flags" flags 5;
  chk "rs" rs 3;
  chk "aux" aux 7;
  fld op 26 lor fld r 23 lor fld port 20 lor fld n 15 lor fld flags 10 lor fld rs 7 lor aux

let w_word op src0 src1 entry target =
  chk "src0" src0 6;
  chk "src1" src1 6;
  chk "entry" entry 2;
  chk "target" target 12;
  fld op 26 lor fld src0 20 lor fld src1 14 lor fld entry 12 lor target

let flags_bits f = (if f.oe then 1 else 0) lor (if f.mon then 2 else 0) lor (if f.arb then 4 else 0) lor (if f.cap then 8 else 0) lor if f.last then 16 else 0
let flags_of b = { oe = b land 1 <> 0; mon = b land 2 <> 0; arb = b land 4 <> 0; cap = b land 8 <> 0; last = b land 16 <> 0 }
let count_bits = function N n -> chk "n" (n - 1) 4; (n, 0) | Nr r -> (0, r)

(* An ALU op's aux field for R; I takes imm16. *)
let encode_a (o : op) =
  match o with
  | Nop -> 0
  | Alu { f; rd; ra; b = R rb; aux } -> r_word (alu_code f) rd ra rb aux
  | Alu { f; rd; ra; b = I imm; aux } ->
      if aux <> 0 then bad "Bisa: %s with an immediate takes no aux" (match f with SEL -> "SEL" | SET -> "SET" | _ -> "ALU");
      i_word (alu_code f) rd ra imm
  | Ldi { rd; imm } -> i_word op_ldi rd 0 imm
  | Crc { rd; rb; n; lsb; hi; poly } ->
      chk "crc n" (n - 1) 3;
      chk "poly" poly 2;
      r_word op_crc rd 0 rb ((n - 1) lor (if lsb then 8 else 0) lor (if hi then 16 else 0) lor (poly lsl 5))
  | Ld { rd; off } -> m_word op_ld rd 0 0 off
  | St { rd; off } -> m_word op_st rd 0 0 off
  | Ldx { rd; ra; off } -> m_word op_ldx rd ra 0 off
  | Push { ch; rd; pair } -> m_word op_push rd 0 ch (if pair then 1 else 0)
  | Pop { rd; ch; pair; nowait } -> m_word op_pop rd 0 ch ((if pair then 1 else 0) lor if nowait then 2 else 0)
  | Chk { ch } -> m_word op_chk 0 0 ch 0
  | Out { p; r; n; fl } ->
      let n, rs = count_bits n in
      p_word op_out r p n (flags_bits fl) rs 0
  | In { r; p; n } ->
      let n, rs = count_bits n in
      p_word op_in r p n 0 rs 0
  | Pstart { p; mode; rs } -> p_word op_pstart 0 p 0 0 rs mode
  | Pcfg { p; field; r } -> p_word op_pcfg r p 0 0 0 field
  | Pstat { r; p; what } -> p_word op_pstat r p 0 0 0 what
  | Pabort { p } -> p_word op_pabort 0 p 0 0 0 0
  | Time { rd } -> r_word op_time rd 0 0 0
  | Sett { ra } -> r_word op_sett 0 ra 0 0
  | Addt { b = R rb; base } -> r_word op_addt base 0 rb 0
  | Addt { b = I imm; base } -> i_word op_addt base 0 imm
  | Drv { pin; level; at_t } ->
      chk "pin" pin 5;
      chk "level" level 2;
      fld op_drv 26 lor fld pin 15 lor fld level 13 lor if at_t then fld 1 12 else 0
  | Tsmp { rd; pin } -> chk "pin" pin 5; fld op_tsmp 26 lor fld rd 23 lor fld pin 15
  | Rdp { rd; pin } -> chk "pin" pin 5; fld op_rdp 26 lor fld rd 23 lor fld pin 15
  | Evt { rd; src } -> r_word op_evt rd 0 0 src
  | Sflg { k; ra } -> r_word op_sflg k ra 0 0
  | B { cc; target } -> b_word op_b 0 (cc_code cc) 0 target
  | Bi { kind; ra; imm; target } -> b_word (op_bi + match kind with Beq -> 0 | Bne -> 1 | Bltu -> 2) ra 0 imm target
  | Jmp { target } -> b_word op_jmp 0 0 0 target
  | Call { target } -> b_word op_call 0 0 0 target
  | Ret -> b_word op_ret 0 0 0 0
  | Done -> b_word op_done 0 0 0 0
  | Fail { e } -> b_word op_fail 0 0 e 0
  | Wait { src0; src1 } -> w_word op_wait src0 src1 0 0
  | On { entry; src; target } -> w_word op_on src 0 entry target
  | Off { mask } -> chk "mask" mask 4; w_word op_off 0 0 0 mask

let decode_a w : op =
  let op = get w 26 6 and rd = get w 23 3 and ra = get w 20 3 and rb = get w 17 3 and ib = get w 16 1 and lo = get w 0 16 in
  let target = get w 0 12 in
  if w = 0 then Nop
  else if op >= 1 && op <= 19 then
    let f = List.nth alu_ops (op - 1) in
    if ib = 1 then Alu { f; rd; ra; b = I lo; aux = 0 } else Alu { f; rd; ra; b = R rb; aux = lo }
  else if op = op_ldi then Ldi { rd; imm = lo }
  else if op = op_crc then Crc { rd; rb; n = (lo land 7) + 1; lsb = lo land 8 <> 0; hi = lo land 16 <> 0; poly = (lo lsr 5) land 3 }
  else if op = op_ld then Ld { rd; off = lo }
  else if op = op_st then St { rd; off = lo }
  else if op = op_ldx then Ldx { rd; ra; off = lo }
  else if op = op_push then Push { ch = rb; rd; pair = lo land 1 <> 0 }
  else if op = op_pop then Pop { rd; ch = rb; pair = lo land 1 <> 0; nowait = lo land 2 <> 0 }
  else if op = op_chk then Chk { ch = rb }
  else
    let pn = get w 15 5 and pf = get w 10 5 and prs = get w 7 3 and paux = get w 0 7 in
    let cnt = if pn = 0 then Nr prs else N pn in
    if op = op_out then Out { p = ra; r = rd; n = cnt; fl = flags_of pf }
    else if op = op_in then In { r = rd; p = ra; n = cnt }
    else if op = op_pstart then Pstart { p = ra; mode = paux; rs = prs }
    else if op = op_pcfg then Pcfg { p = ra; field = paux; r = rd }
    else if op = op_pstat then Pstat { r = rd; p = ra; what = paux }
    else if op = op_pabort then Pabort { p = ra }
    else if op = op_time then Time { rd }
    else if op = op_sett then Sett { ra }
    else if op = op_addt then Addt { b = (if ib = 1 then I lo else R rb); base = rd land 3 }
    else if op = op_drv then Drv { pin = pn; level = get w 13 2; at_t = get w 12 1 = 1 }
    else if op = op_tsmp then Tsmp { rd; pin = pn }
    else if op = op_rdp then Rdp { rd; pin = pn }
    else if op = op_evt then Evt { rd; src = lo }
    else if op = op_sflg then Sflg { k = rd; ra }
    else if op = op_b then B { cc = cc_of (get w 20 3); target }
    else if op >= op_bi && op <= op_bi + 2 then
      Bi { kind = (match op - op_bi with 0 -> Beq | 1 -> Bne | _ -> Bltu); ra = rd; imm = get w 12 8; target }
    else if op = op_jmp then Jmp { target }
    else if op = op_call then Call { target }
    else if op = op_ret then Ret
    else if op = op_done then Done
    else if op = op_fail then Fail { e = get w 12 8 }
    else if op = op_wait then Wait { src0 = get w 20 6; src1 = get w 14 6 }
    else if op = op_on then On { entry = get w 12 2; src = get w 20 6; target }
    else if op = op_off then Off { mask = get w 0 4 }
    else bad "Bisa.decode_a: opcode %d" op

(* ---------------- Effects (pairing rules; the compiler's scheduler) ---------------- *)

type cls = Compute | Control

let cls = function
  | Nop | Alu _ | Ldi _ | Crc _ | Ld _ | St _ | Ldx _ | Time _ | Evt _ | Rdp _ -> Compute
  | _ -> Control

let blocks = function Pop { nowait = false; _ } | Out _ | In _ | Wait _ | Drv _ | Tsmp _ | Push _ -> true | _ -> false
let jumps = function B _ | Bi _ | Jmp _ | Call _ | Ret | Done | Fail _ -> true | _ -> false
let memory = function Ld _ | St _ | Ldx _ | Push _ | Pop _ -> true | _ -> false

type effects = { r : reg list; w : reg list; rf : bool (* reads flags *); wf : bool (* writes flags *) }

let none = { r = []; w = []; rf = false; wf = false }

(* [crc_wide poly]: the chip's CRC table entry is over 16 bits wide (the
   op then works on rd:rd+1). *)
let effects ?(crc_wide = fun (_ : int) -> false) (o : op) =
  match o with
  | Nop -> none
  | Alu { f; rd; ra; b; _ } ->
      let rb = match b with R r -> [ r ] | I _ -> [] in
      let carry = match f with ADDC | SUBC | CMPC | SEL | SET -> true | _ -> false in
      let writes = match f with CMP | CMPC -> [] | _ -> [ rd ] in
      let reads = match f with MOV -> [ ra ] | INS -> [ rd; ra ] | EXT | BREV | PAR -> [ ra ] | SET -> [] | _ -> ra :: rb in
      { r = reads; w = writes; rf = carry; wf = (match f with SEL | SET -> false | _ -> true) }
  | Ldi { rd; _ } -> { none with w = [ rd ] }
  | Crc { rd; rb; poly; _ } ->
      let acc = if crc_wide poly then [ rd; rd + 1 ] else [ rd ] in
      { none with r = rb :: acc; w = acc }
  | Ld { rd; _ } -> { none with w = [ rd ] }
  | St { rd; _ } -> { none with r = [ rd ] }
  | Ldx { rd; ra; _ } -> { none with r = [ ra ]; w = [ rd ] }
  | Push { rd; _ } -> { none with r = [ rd ]; wf = true }
  | Pop { rd; _ } -> { none with w = [ rd ]; wf = true }
  | Chk _ -> { none with wf = true }
  | Out { r; n; _ } -> { none with r = (r :: match n with Nr x -> [ x ] | N _ -> []) }
  | In { r; n; _ } -> { r = (match n with Nr x -> [ x ] | N _ -> []); w = [ r ]; rf = false; wf = true }
  | Pstart _ -> none
  | Pcfg { r; _ } -> { none with r = [ r ] }
  | Pstat { r; _ } | Time { rd = r } | Tsmp { rd = r; _ } | Rdp { rd = r; _ } | Evt { rd = r; _ } -> { none with w = [ r ] }
  | Sett { ra } | Sflg { ra; _ } -> { none with r = [ ra ] }
  | Addt { b = R rb; _ } -> { none with r = [ rb ] }
  | Addt _ | Drv _ | Pabort _ | Jmp _ | Call _ | Ret | Done | Fail _ | On _ | Off _ -> none
  | B { cc; _ } -> { none with rf = cc <> Always }
  | Bi { ra; _ } -> { none with r = [ ra ] }
  | Wait _ -> { none with wf = true }

(* ---------------- B: pairing and encoding ---------------- *)

type pair = { x : op; y : op }

let pair_error ?crc_wide { x; y } =
  let ex = effects ?crc_wide x and ey = effects ?crc_wide y in
  let inter a b = List.exists (fun r -> List.mem r b) a in
  if cls x <> Compute then Some "slot X takes a compute op"
  else if inter ex.w ey.w then Some "both slots write one register"
  else if inter ex.w ey.r then Some "slot Y reads a register slot X writes"
  else if ex.wf && ey.wf then Some "both slots write the flags"
  else if ex.wf && ey.rf && (match y with B _ -> false | _ -> true) then Some "slot Y reads the flags slot X writes (only a branch may)"
  else if memory x && memory y then Some "two data-SRAM accesses"
  else None

let encode_b ?crc_wide ({ x; y } as p) =
  (match pair_error ?crc_wide p with Some m -> bad "Bisa.encode_b: %s" m | None -> ());
  Int64.logor (Int64.shift_left (Int64.of_int (encode_a x)) 32) (Int64.of_int (encode_a y))

let decode_b (w : int64) =
  let x = decode_a (Int64.to_int (Int64.shift_right_logical w 32) land 0xFFFFFFFF) in
  let y = decode_a (Int64.to_int w land 0xFFFFFFFF) in
  { x; y }

(* ---------------- Printing ---------------- *)

let alu_name f =
  match f with
  | ADD -> "ADD" | ADDC -> "ADDC" | SUB -> "SUB" | SUBC -> "SUBC" | AND -> "AND" | OR -> "OR" | XOR -> "XOR" | ANDN -> "ANDN"
  | SHL -> "SHL" | SHR -> "SHR" | CMP -> "CMP" | CMPC -> "CMPC" | MOV -> "MOV" | SEL -> "SEL" | SET -> "SET" | EXT -> "EXT"
  | INS -> "INS" | BREV -> "BREV" | PAR -> "PAR"

let cc_name = function Always -> "" | Z -> "Z" | NZ -> "NZ" | C -> "C" | NC -> "NC" | N -> "N" | NP -> "NP" | P -> "P"
let sb = function R r -> Printf.sprintf "r%d" r | I i -> Printf.sprintf "#%d" i
let sn = function N n -> string_of_int n | Nr r -> Printf.sprintf "r%d" r

let show (o : op) =
  let p = Printf.sprintf in
  match o with
  | Nop -> "NOP"
  | Alu { f = (CMP | CMPC) as f; ra; b; _ } -> p "%s r%d, %s" (alu_name f) ra (sb b)
  | Alu { f = (MOV | PAR) as f; rd; ra; _ } -> p "%s r%d, r%d" (alu_name f) rd ra
  | Alu { f = SET; rd; aux; _ } -> p "SET%s r%d" (cc_name (cc_of aux)) rd
  | Alu { f = (EXT | INS) as f; rd; ra; aux; _ } -> p "%s r%d, r%d, %d, %d" (alu_name f) rd ra (aux land 15) ((aux lsr 4) + 1)
  | Alu { f = BREV; rd; ra; aux; _ } -> p "BREV r%d, r%d, %d" rd ra ((aux land 15) + 1)
  | Alu { f; rd; ra; b; aux } -> p "%s r%d, r%d, %s%s" (alu_name f) rd ra (sb b) (if aux <> 0 then p " [%d]" aux else "")
  | Ldi { rd; imm } -> p "LDI r%d, #%d" rd imm
  | Crc { rd; rb; n; lsb; hi; poly } -> p "CRC r%d, r%d, %d%s%s, poly%d" rd rb n (if lsb then " lsb" else "") (if hi then " hi" else "") poly
  | Ld { rd; off } -> p "LD r%d, [%d]" rd off
  | St { rd; off } -> p "ST r%d, [%d]" rd off
  | Ldx { rd; ra; off } -> p "LDX r%d, [r%d+%d]" rd ra off
  | Push { ch; rd; pair } -> p "PUSH%s ch%d, r%d" (if pair then "2" else "") ch rd
  | Pop { rd; ch; pair; nowait } -> p "POP%s%s r%d, ch%d" (if pair then "2" else "") (if nowait then "?" else "") rd ch
  | Chk { ch } -> p "CHK ch%d" ch
  | Out { p = pt; r; n; fl } ->
      p "OUT p%d, r%d, %s%s%s%s%s%s" pt r (sn n) (if fl.oe then "" else " noe") (if fl.mon then " mon" else "") (if fl.arb then " arb" else "")
        (if fl.cap then " cap" else "") (if fl.last then " last" else "")
  | In { r; p = pt; n } -> p "IN r%d, p%d, %s" r pt (sn n)
  | Pstart { p = pt; mode; rs } -> p "PSTART p%d, %s" pt (match mode with 0 -> "now" | 1 -> "@T" | 2 -> p "watch%d" rs | _ -> "hunt")
  | Pcfg { p = pt; field; r } -> p "PCFG p%d, %d, r%d" pt field r
  | Pstat { r; p = pt; what } -> p "PSTAT r%d, p%d, %d" r pt what
  | Pabort { p = pt } -> p "PABORT p%d" pt
  | Time { rd } -> p "TIME r%d" rd
  | Sett { ra } -> p "SETT r%d" ra
  | Addt { b; base } -> p "ADDT %s%s" (match base with 0 -> "T+" | 1 -> "now+" | _ -> "stamp+") (sb b)
  | Drv { pin; level; at_t } -> p "DRV pin%d, %s%s" pin (match level with 0 -> "low" | 1 -> "high" | _ -> "rel") (if at_t then " @T" else "")
  | Tsmp { rd; pin } -> p "TSMP r%d, pin%d" rd pin
  | Rdp { rd; pin } -> p "RDP r%d, pin%d" rd pin
  | Evt { rd; src } -> p "EVT r%d, %d" rd src
  | Sflg { k; ra } -> p "SFLG %d, r%d" k ra
  | B { cc; target } -> p "B%s %d" (cc_name cc) target
  | Bi { kind; ra; imm; target } -> p "%s r%d, #%d, %d" (match kind with Beq -> "BEQI" | Bne -> "BNEI" | Bltu -> "BLTUI") ra imm target
  | Jmp { target } -> p "JMP %d" target
  | Call { target } -> p "CALL %d" target
  | Ret -> "RET"
  | Done -> "DONE"
  | Fail { e } -> p "FAIL #%d" e
  | Wait { src0; src1 } -> p "WAIT %d, %d" src0 src1
  | On { entry; src; target } -> p "ON %d, %d, %d" entry src target
  | Off { mask } -> p "OFF %d" mask

let show_pair { x; y } = Printf.sprintf "%-28s | %s" (show x) (show y)

(* Words of each ISA. *)
let a_bits = 32
let b_bits = 64
