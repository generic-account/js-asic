(* The barrel engine's instruction set, ISA A (32-bit words, one op each;
   ISA B, a 64-bit two-op study never built, was deleted in round 4:
   docs/studies/barrel-isa-ab.md). The one source of truth for the
   encoding: the RTL decoder (bdecode.ml, from the opcode and field
   constants here) and the compiler (compile/barrel_*.ml) take every field
   from this file. Plain OCaml, like isa.ml. Revision 2: the port ops are
   tport.ml's bus (ITEM, CFG, STOP, CLR), the formats and event sources are
   the RTL's, and DBNZ and the fused port-channel ops are in.

   =====================================================================
   1. Machine (docs/barrel-rtl.md; docs/studies/barrel-study.md 1-2)
   =====================================================================
   8 threads share one 4-stage pipeline (F D X W) through an 8-entry slot
   table. Every op sees the writes of the ones before (barrel.ml's hazard
   checks and forwarding); the issue rate is fixed by
   the table (barrel.ml's top comment).
   Per thread: PC/LR (12 bits, one CALL level), flags Z C N P, the timer
   compare T (16 bits, against the 16-bit time base), r0..r7 (16 bits;
   pairs r0:r1 .. r6:r7 for CRC-32, the odd register the high half), a data
   page (LD/ST [page*16 + imm]), 4 ~on entries.

   Event sources (7 bits: kind 6:5, index 4:0), as one thread sees them:
   | 0..19    | port p's txr (an item is accepted)       | 24..31   | channel c has data [3] |
   | 32..51   | port p's rxv (a result is held)          | 56..63   | channel c has room |
   | 64..83   | port p's event (a sticky flag is set)    | 88 T reached [2], 89 always, 95 never |
   | 84..87   | cond entry 0..3 fired [1]                | 116..119 | cond entry 4..7 fired [1] |
   | 96..115  | pin p is low (its synchronised level)    | 120..127 | cond entry k's level [1] |
   | 20..21   | channel 2 + j's room threshold [4]       |          |                         |
   Free: 22..23 (kind 0 index 22-23: no such ports), 52..55, 90..94.
   [1] the chip-wide condition unit (hw/src/cond.ml, the spec of record;
   bchip.ml wires it): 8 entries of glue logic over the synchronised pins,
   the 8 soft flags and each other's outputs. level k = entry k's out
   (cond.ml section 2 for its exact latency), fired k = its sticky rise
   (set the cycle after out rises, cleared by CLR: PSTAT, IN, PABORT and
   PCFG CLR on pseudo-port 24 + k, below). Src_level / src_fired.
   [2] sticky: set when the 16-bit time reaches T (time - T >= 0 as a
   signed 16-bit difference), held until the thread writes T again (SETT,
   ADDT). A T must be set less than 2^15 cycles ahead (the checker's rule:
   < 2^15 - g); a stale T stays reached however long ago it was.
   A port's sticky flags (tport.ml): under, over, mis, lost and late (the
   AT guard below); the port event (64 + p), IN's P flag and PSTAT see all
   five.
   [3] the thread's view: on a channel in take mode (section 3, CHK) the
   words after the take cursor; else count > 0.
   [4] version 6, the chip's thresh token (hw/pkg/pkg.ml; bchan.ml, the
   spec of record): channel 2 + j's count < thr_j, thr_j host-written
   (Hostmap.chan_thr_base + 2j; the image builder writes depth - words
   + 1 entries for [has_room ~words]); 0 without the token. Also cond
   sources 40 + j (cond.ml).

   Pseudo-ports 24..31: cond entry k = port - 24 (the P format's port
   field; no tport). The port ops on them:
   - PCFG 24 + k, aux, r / PCFGI 24 + k, aux, #imm: a cond command with
     wd = r (imm16): aux 0 src, 1 lut, 2 ctl (mode, filter, the
     counter's tick select ts 6:5: u = 1, 16, 256), 3 thr (CFG of entry
     k's field, cond.ml section 3), 7 SFLG (wd = set mask | clear mask << 8;
     k ignored), 8 PAD (wd = the pad word), 9 CLR (wd = fired mask | cnt
     mask << 8; k ignored). Other aux: nothing. Never blocks. Encoding:
     P format aux 3:0 = aux; PCFGI reg 25:24 = aux 1:0, sub 17:16 = aux
     3:2.
   - PSTAT r, 24 + k: r := {busy 6 = 0, rxv 5 = fired k, txr 4 = level k,
     flags 3:0 = 0}; a CLR of fired k if it read 1 (as a port's PSTAT
     clears what it read: a rise in X's cycle or later is kept).
   - CIN r, 24 + k (opcode IN, P format; pf keep bit 8 = cnt): blocks
     until fired k, r := entry k's stamp (tbase of out's rise; 0 on
     entries without a stamp), CLR of fired k in W. With cnt (keep): r :=
     entry k's counter, no wait, no clear. P := 0.
   - PABORT 24 + k: CLR of fired k and of counter k.
   Every other port op on 24..31 (OUT, AT, DRV, IN, OUTC, INC, RDP) does
   not encode. A command leaves in W (the cycle after X), so it is seen
   from the cycle after W, as a port's.

   Ports: one timed port per pin (tport.ml, the spec of record; its top
   comment section 2 is the bus these ops write). Chip port numbers:
   uio[k] = k (0..7), uo[k] = 8 + k (0..6), ui[k] = 15 + k (0..4)
   ([port_of_pin]); ui[5..7] and uo[7] are the host SPI.

   =====================================================================
   2. The port ops (tport.ml section 2, "Barrel side")
   =====================================================================
   A port holds one item (a word of 1..16 bits, or a segment) and one item
   ahead. An item op blocks in X until txr; if txr falls between X and W
   (a keep word reached its last bit) the op replays.
   - OUT p, r, n, f: one ITEM. f = tport's item flags: tx (drive the pin),
     keep (return the word read: an RX word without tx, readback with tx),
     last (nothing follows: no underrun), rep (repeat while nothing is
     queued, with this n), seg (a segment: level keep, driven tx, count r),
     mon (readback compare: sticky mis), arb (arbitration: a 1 sent and a 0
     read is lost). The word: the low n bits of r, LSB first; with msb, the
     low n bits MSB first (W reverses them on the way: wd = brev_n r). n
     from the n field, or (nr) from register rs: n = rs (1..16; W sends
     f[3:0] = rs[3:0] - 1).
   - AT p: a delay segment holding the pin's level and drive until T: the
     port's next item starts at exactly T (write AT by T - 5, the item by
     T - 3). Guarded in W (w: AT's W cycle): exact for 5 <= T - w <= 4098
     on an idle port; otherwise the port's flag late is set (a T past or
     too near: the next item starts at once; too far: 4095 cycles; a busy
     port: queued as is). The delay counts cycles on a port with a tick
     select.
   - IN r, p, n: blocks until rxv; takes the result. The port's word sits
     in q[15:16-n] (first bit at q[16-n]); IN returns it aligned: lsb
     r = q >> (16 - n); msb r = the n bits MSB first (reverse q, masked to
     n); raw r = q (lanes, which shift MSB first into the low nibbles).
     P := the port's event flag.
   - DRV p, level: a held segment: count 1, last, level 0 low, 1 high, 2
     released (the DSL's drive).
   - PCFG p, reg, r / #imm: CFG while the port is idle (blocks while busy:
     a wait for idle): reg 0 mode, 1 a, 2 b, 3 the extended registers,
     number sub (tport.ml section 2); wd = r, or (PCFGI) imm16 with sub
     0..3 for reg 3.
   - PSTAT r, p: r := {late 7, busy 6, rxv 5, txr 4, flags 3:0 (lost
     mis over under)}; CLR of the flags it read.
   - PABORT p: STOP (current and pending items, a held result).
   - OUTC p, ch, n, f: POP + OUT in one op: the channel's head word goes
     from the data SRAM to the port in W, no register (blocks until the
     channel has data and txr).
   - INC ch, p, n: IN + PUSH: the aligned result goes to the channel's
     tail word (blocks until rxv and room).

   =====================================================================
   3. ISA A: 32-bit words, one op
   =====================================================================
   | fmt | 31:26 | 25:23 | 22:20 | 19:17 | 16 | 15:0                     |
   |-----|-------|-------|-------|-------|----|--------------------------|
   | R   | op    | rd    | ra    | rb    | 0  | aux                      |
   | I   | op    | rd    | ra    | -     | 1  | imm16                    |
   | M   | op    | rd    | ra    | ch    | 0  | imm16 (offset / flags)   |
   | B   | op    | ra    | cc    | imm8 (19:12) | target (11:0)       |
   | P   | op    | r/ch  | port (22:18) | n-1 (17:14) | f (13:7) | rs (6:4) | aux (3:0) |
   | W   | op    | src0 (25:19) | src1 (18:12) | target (11:0)       |
   | ON  | op    | k (25:24) | src (23:17) | - | target (11:0); OFF: mask 3:0 |
   | CI  | op    | reg (25:24) | - | port (22:18) | sub (17:16) | imm16 (15:0) | (PCFGI)
   P's f: tx 7, keep 8, last 9, rep 10, seg 11, mon 12, arb 13 (tport's
   f[10:4]); PCFG: sub (f's 7 bits), reg = aux 1:0. aux: OUT 0 at (AT), 1
   nr, 2 msb; IN 1 nr, 2 msb, 3 raw; DRV level = aux 1:0.
   ALU (R or I): rd := ra f b, b = rb (R) or imm16 (I). ADD ADDC SUB SUBC
   set Z C N (C = carry; SUB: C = borrow); ADDC SUBC CMPC chain Z (Z only
   if Z was set); AND OR XOR ANDN MOV set Z N; TST: the flags of AND only;
   SHL SHR SAR by b (0..15, the low 4 bits; C = the last bit out, Z N);
   CMP CMPC: the flags of ra - b; SEL rd := (aux0 ? C : Z) ? ra : b; SET
   rd := cc(aux 2:0) ? 1 : 0; EXT rd := ra[pos +: len]; INS rd[pos +: len]
   := ra[len-1:0] (aux: pos 3:0, len-1 7:4; Z N); BREV rd := ra's low n
   bits reversed (aux 3:0 = n-1; Z N); PAR rd := xor of ra's bits (Z: even).
   SEL SET write no flags. aux is bits 15:0 in both forms: in the I form
   of SEL SET EXT INS BREV it is imm16 itself ([takes_aux]; decode_a
   gives aux = imm there, encode_a requires it). LDI rd := imm16.
   The executable form of this paragraph and of CRC, B cc, BxxI, DBNZ,
   OUT's word and IN's alignment is bisa_sem.ml (one definition for the
   interpreters, TV and the RTL proofs).
   CRC (R): rd (rd+1:rd, rd even, rd+1 the high half, if wide: aux 7) steps over n = aux 2:0 +
   1 bits of rb's low byte (aux 4: high byte); lsb (aux 3): the reflected
   form (state LSB-aligned, the byte's low n bits LSB first), else the
   state MSB-aligned in the register(s), the top n bits MSB first; poly =
   chip table entry aux 6:5 (32 bits, MSB-aligned).
   Memory (M): LD rd, [page + imm]; ST rd, [page + imm]; LDX rd, [ra +
   imm]; STX rd, [ra + imm] (10-bit word addresses). Channels: PUSH ch, rd
   (blocks while full); POP rd, ch (blocks while empty; imm1 nowait: rd :=
   0 and P := 1 if empty, else P := 0; imm0 pair: the word holds two bytes,
   low first: a hint, the same in hardware); CHK ch: Z := empty (the
   thread's view, [3]), C := has room, before the op.
   Channel cursor (version 6; the chip's cursor token: channels 0 and 1;
   bchan.ml the spec of record). CHK's imm 1:0 is a sub-op [chk_sub]:
   0 CHK, 1 MARK, 2 COMMIT, 3 REWIND (imm 15:2 ignored); each sets the
   flags as CHK, then, on a channel with a cursor:
   - MARK: take mode on, cursor := head (nothing taken);
   - in take mode a thread POP (POP?, OUTC) reads the word at the cursor
     and moves the cursor, not the head: the word stays in the ring
     (room counts from the head; the host cannot pop it: a host pop of a
     channel in take mode, or in MARK's cycle, is refused); the thread's
     has data ([3], CHK's Z, POP's block / P) counts the words after the
     cursor;
   - COMMIT: in take mode, head := cursor (the taken words go), take
     mode off; else nothing;
   - REWIND: take mode off, cursor := head (the taken words are there
     again, in order).
   A write of base, size or the channel's reset register ends take mode.
   On a channel without a cursor the three are CHK. So take / rewind is
   MARK, POPs, then COMMIT (sent) or REWIND (cut); peek i is MARK, i + 1
   POPs, REWIND (the last POP's word).
   Byte rings (version 6; the bytes token, 1P packages): a channel whose
   bytes bit is set (host size high, bit 7) holds bytes, two to a data
   SRAM word (the even one low): head, tail and count count bytes, the
   ring holds 2 * size. A thread POP (OUTC) of it gets the byte (the
   word's high bits 0), a PUSH (INC) puts rd's low byte (through the
   SRAM's bit mask); the host window's even byte reads the head byte, the
   odd one 0 (and pops one byte), a write pushes the even byte. So the
   host's words of an 8-bit FIFO are unchanged, and so is the code.
   Ports (P): section 2.
   Time: TIME rd; SETT ra (T := ra); ADDT b (R/I; T := base + b, base (rd
   field) 0 T, 1 now); RDP rd, p (rd := pin p's synchronised level); EVT
   rd, src (rd := the source's level). Soft flags are the cond unit's
   (PCFG 24, aux 7, above).
   Control (B): B cc, L (cc 0 always, 1 Z, 2 NZ, 3 C, 4 NC, 5 N, 6 P, 7
   NP); BEQI BNEI BLTUI ra, #imm8, L; DBNZ ra, L (ra := ra - 1; jump if the
   result is not 0; no flags); JMP L; CALL L (LR := PC + 1; one level);
   RET; DONE (ends the transaction); FAIL #imm8 (255 is reserved: an
   undefined opcode, below). WAIT src0, src1, L (src0:
   go on; else src1: jump to L; else wait); ON k, src, L (arm ~on entry k:
   when src is 1 at an issue, the thread jumps to L, cutting the blocking
   op); OFF mask. NOP = all zeros. Undefined opcodes (not in [opcodes]:
   31, 45, 47, 61..63, and opcode 0 in a word that is not all zeros) stop
   the thread as FAIL #255 does (host status: failed, code 255). *)

(* Interface version (docs/flow.md): bump with any encoding change; the
   image (hw/src/bhost.ml) holds words of this encoding. *)
let version = 6
(* 2: undefined opcodes FAIL #255 (reserved); PSTAT bit 7 late; T reached
   sticky; AT guarded (flag late). 3: the condition unit (sources 84-87,
   116-127, pseudo-ports 24-31, CIN; cond counters' tick select), SFLG gone
   (opcode 45 undefined). 4: an RX OUT (keep) reads its register (the
   hunt pattern under the port's mode hs): a RAW for B / C's hazards and
   the compiler's liveness; no encoding change. Round 4: ISA B deleted
   (never built), A unchanged, so no bump. 5: AT's exact window starts at
   T - w = 5 (4 is late: rev-tport 5); no encoding change. 6 (the package
   tokens cursor, bytes, thresh; package C): CHK's sub-ops MARK, COMMIT,
   REWIND (imm 1:0; 0 is CHK, the only encoding before), the take mode
   of POP / OUTC, byte rings, sources 20..21 (room thresholds); a chip
   without the tokens runs every version-5 word as before *)

(* ---------------- Ops ---------------- *)

type reg = int (* 0..7 *)

type alu = ADD | ADDC | SUB | SUBC | AND | OR | XOR | ANDN | SHL | SHR | SAR | CMP | CMPC | TST | MOV | SEL | SET | EXT | INS | BREV | PAR

type src = R of reg | I of int (* imm16 *)

type cc = Always | Z | NZ | C | NC | N | P | NP

type count = N of int (* 1..16 *) | Nr of reg

(* tport's item flags *)
type pf = { tx : bool; keep : bool; last : bool; rep : bool; seg : bool; mon : bool; arb : bool }

let no_flags = { tx = false; keep = false; last = false; rep = false; seg = false; mon = false; arb = false }
let tx_flags = { no_flags with tx = true }
let rx_flags = { no_flags with keep = true }

(* CHK's sub-op (imm 1:0; section 3, "Channel cursor") *)
type chk_sub = Check | Mark | Commit | Rewind

let chk_sub_code = function Check -> 0 | Mark -> 1 | Commit -> 2 | Rewind -> 3
let chk_sub_of k = match k land 3 with 0 -> Check | 1 -> Mark | 2 -> Commit | _ -> Rewind

(* how IN returns the port's word *)
type align = Lsb | Msb | Raw

type bi = Beq | Bne | Bltu

type op =
  | Nop
  | Alu of { f : alu; rd : reg; ra : reg; b : src; aux : int }
  | Ldi of { rd : reg; imm : int }
  | Crc of { rd : reg; rb : reg; n : int; lsb : bool; hi : bool; poly : int; wide : bool }
  | Ld of { rd : reg; off : int }
  | St of { rd : reg; off : int }
  | Ldx of { rd : reg; ra : reg; off : int }
  | Stx of { rd : reg; ra : reg; off : int }
  | Push of { ch : int; rd : reg; pair : bool }
  | Pop of { rd : reg; ch : int; pair : bool; nowait : bool }
  | Chk of { ch : int; sub : chk_sub }
  | Out of { p : int; r : reg; n : count; f : pf; msb : bool }
  | At of { p : int }
  | In of { r : reg; p : int; n : count; al : align }
  | Drv of { p : int; level : int (* 0 low, 1 high, 2 released *) }
  | Pcfg of { p : int; reg : int (* 0 mode, 1 a, 2 b, 3 extended *); sub : int; b : src (* I: PCFGI, sub < 4 *) }
  | Pstat of { r : reg; p : int }
  | Pabort of { p : int }
  | Cin of { r : reg; k : int (* cond entry *); cnt : bool (* the counter: no wait, no clear *) }
  | Outc of { p : int; ch : int; n : int; f : pf; msb : bool }
  | Inc of { ch : int; p : int; n : int; al : align }
  | Time of { rd : reg }
  | Sett of { ra : reg }
  | Addt of { b : src; base : int (* 0 T, 1 now *) }
  | Rdp of { rd : reg; p : int }
  | Evt of { rd : reg; src : int }
  | B of { cc : cc; target : int }
  | Bi of { kind : bi; ra : reg; imm : int; target : int }
  | Dbnz of { ra : reg; target : int }
  | Jmp of { target : int }
  | Call of { target : int }
  | Ret
  | Done
  | Fail of { e : int }
  | Wait of { src0 : int; src1 : int; target : int }
  | On of { entry : int; src : int; target : int }
  | Off of { mask : int }

(* event sources *)
let src_port p k = (32 * k) + p (* k: 0 txr, 1 rxv, 2 event *)
let src_chan c k = (32 * k) + 24 + c (* k: 0 has data, 1 has room *)
let src_pin_low p = 96 + p
let src_level k = 120 + k (* cond entry k's out *)
let src_fired k = if k < 4 then 84 + k else 112 + k (* cond entry k's sticky rise *)
let src_thr j = 20 + j (* channel thr_first + j's room threshold (thresh token) *)
let thr_first = 2 (* the threshold channels: thr_first, thr_first + 1 *)
let thr_channels = 2
let cursor_channels = 2 (* the cursor channels: 0, 1 (cursor token) *)
let src_t = 88
let src_always = 89
let src_none = 95

(* the inverse of the src_* encoders above: what a 7-bit source is *)
type source =
  | S_txr of int (* port *)
  | S_rxv of int
  | S_event of int
  | S_data of int (* channel *)
  | S_room of int
  | S_thr of int (* threshold j: channel thr_first + j *)
  | S_pin_low of int (* port *)
  | S_level of int (* cond entry *)
  | S_fired of int
  | S_t
  | S_always
  | S_never
  | S_free (* no source: reads 0 *)

let decode_src s =
  let k = s lsr 5 and i = s land 31 in
  if s = src_t then S_t
  else if s = src_always then S_always
  else if s = src_none then S_never
  else if s >= 120 && s < 128 then S_level (s - 120)
  else if s >= 84 && s < 88 then S_fired (s - 84)
  else if s >= 116 && s < 120 then S_fired (s - 112)
  else if s >= 96 && s < 96 + 20 then S_pin_low (s - 96)
  else if s >= src_thr 0 && s < src_thr thr_channels then S_thr (s - src_thr 0)
  else if k <= 2 && i >= 24 then (if k = 0 then S_data (i - 24) else if k = 1 then S_room (i - 24) else S_free)
  else if k <= 2 && i < 20 then (match k with 0 -> S_txr i | 1 -> S_rxv i | _ -> S_event i)
  else S_free

(* chip port of a pin: bank 0 ui, 1 uo, 2 uio *)
let ports = Chip_pkg.Pkg.pins (* the pin-numbered port space; a package uses Barrel.ports of it *)

(* the condition unit: pseudo-port 24 + k is entry k (section 1) *)
let cond_entries = 8
let cond_port k = 24 + k
let is_cond_port p = p >= 24 && p < 32

(* PCFG aux on a pseudo-port (cond.ml section 3's ops and fields) *)
let ca_src = 0
let ca_lut = 1
let ca_ctl = 2
let ca_thr = 3
let ca_sflg = 7
let ca_pad = 8
let ca_clr = 9
let ca_valid a = (a >= 0 && a <= 3) || a = ca_sflg || a = ca_pad || a = ca_clr
let port_of_pin ~bank i =
  match bank with
  | 2 when i >= 0 && i < 8 -> i
  | 1 when i >= 0 && i < 7 -> 8 + i
  | 0 when i >= 0 && i < 5 -> 15 + i
  | _ -> invalid_arg (Printf.sprintf "Bisa.port_of_pin: bank %d pin %d has no port" bank i)

(* ---------------- Opcodes ---------------- *)

(* the ALU ops that read aux (bits 15:0): in the I form it is the same
   field as imm16, so [aux] = the immediate there (the RTL's reading:
   Bdecode's imm is "imm16, or aux"); the other ops' aux is 0 *)
let takes_aux = function SEL | SET | EXT | INS | BREV -> true | _ -> false

let alu_ops = [ ADD; ADDC; SUB; SUBC; AND; OR; XOR; ANDN; SHL; SHR; SAR; CMP; CMPC; TST; MOV; SEL; SET; EXT; INS; BREV; PAR ]

let alu_code f =
  let rec ix i = function [] -> assert false | g :: r -> if g = f then i else ix (i + 1) r in
  1 + ix 0 alu_ops

let alu_of_code k = List.nth alu_ops (k - 1)
let op_alu_last = List.length alu_ops (* 1..21 *)

let op_ldi = 22
and op_crc = 23
and op_ld = 24
and op_st = 25
and op_ldx = 26
and op_stx = 27
and op_push = 28
and op_pop = 29
and op_chk = 30
and op_out = 32
and op_in = 33
and op_pcfg = 34
and op_pstat = 35
and op_pabort = 36
and op_drv = 37
and op_outc = 38
and op_inc = 39
and op_time = 40
and op_sett = 41
and op_addt = 42
and op_rdp = 43
and op_evt = 44
and op_pcfgi = 46
and op_b = 48
and op_beqi = 49
and op_bnei = 50
and op_bltui = 51
and op_dbnz = 52
and op_jmp = 53
and op_call = 54
and op_ret = 55
and op_done = 56
and op_fail = 57
and op_wait = 58
and op_on = 59
and op_off = 60

(* The assigned opcodes. Every other opcode (31, 45, 47, 61, 62, 63), and
   opcode 0 in any word but the all-zero NOP, is undefined: it runs as
   FAIL #[fail_undef] (the thread stops, failed, with that code). The one
   definition: [defined_opcode]; decode_a gives such a word as that FAIL,
   and bdecode.ml's RTL decodes it so. *)
let opcodes =
  List.init op_alu_last (fun k -> k + 1)
  @ [ op_ldi; op_crc; op_ld; op_st; op_ldx; op_stx; op_push; op_pop; op_chk; op_out; op_in; op_pcfg; op_pstat; op_pabort; op_drv; op_outc; op_inc; op_time; op_sett;
      op_addt; op_rdp; op_evt; op_pcfgi; op_b; op_beqi; op_bnei; op_bltui; op_dbnz; op_jmp; op_call; op_ret; op_done; op_fail; op_wait; op_on; op_off ]

let defined_opcode k = List.mem k opcodes

(* the FAIL code of an undefined opcode (reserved: FAIL #255 does not encode) *)
let fail_undef = 255

(* field positions, for bdecode.ml *)
module F = struct
  let op = (31, 26)
  let rd = (25, 23)
  let ra = (22, 20)
  let rb = (19, 17)
  let imm_bit = 16
  let imm = (15, 0)
  let cc = (22, 20)
  let imm8 = (19, 12)
  let target = (11, 0)
  let port = (22, 18)
  let n = (17, 14)
  let pf = (13, 7)
  let rs = (6, 4)
  let aux = (3, 0)
  let src0 = (25, 19)
  let src1 = (18, 12)
  let on_k = (25, 24)
  let on_src = (23, 17)
  let off_mask = (3, 0)

  (* PCFGI: reg 25:24, port, sub 17:16, imm16 *)
  let ci_reg = (25, 24)
  let ci_sub = (17, 16)

  (* P aux bits *)
  let a_at = 0
  let a_nr = 1
  let a_msb = 2
  let a_raw = 3

  (* M imm bits (POP) *)
  let m_pair = 0
  let m_nowait = 1

  (* CRC aux bits *)
  let c_lsb = 3
  let c_hi = 4
  let c_wide = 7
end

let cc_code = function Always -> 0 | Z -> 1 | NZ -> 2 | C -> 3 | NC -> 4 | N -> 5 | P -> 6 | NP -> 7
let cc_of = function 0 -> Always | 1 -> Z | 2 -> NZ | 3 -> C | 4 -> NC | 5 -> N | 6 -> P | _ -> NP

(* ---------------- A encoding ---------------- *)

let bad fmt = Printf.ksprintf invalid_arg fmt
let chk what v bits = if v < 0 || v >= 1 lsl bits then bad "Bisa: %s = %d does not fit %d bits" what v bits
let fld v (hi, lo) = chk "field" v (hi - lo + 1); v lsl lo
let get w (hi, lo) = (w lsr lo) land ((1 lsl (hi - lo + 1)) - 1)
let bit w k = (w lsr k) land 1 = 1
let b2i b = if b then 1 else 0

let r_word op rd ra rb aux =
  chk "rd" rd 3;
  chk "ra" ra 3;
  chk "rb" rb 3;
  chk "aux" aux 16;
  fld op F.op lor fld rd F.rd lor fld ra F.ra lor fld rb F.rb lor aux

let i_word op rd ra imm =
  chk "rd" rd 3;
  chk "ra" ra 3;
  let imm = imm land 0xFFFF in
  fld op F.op lor fld rd F.rd lor fld ra F.ra lor (1 lsl F.imm_bit) lor imm

let m_word op rd ra ch imm =
  chk "ch" ch 3;
  chk "imm" imm 16;
  fld op F.op lor fld rd F.rd lor fld ra F.ra lor fld ch F.rb lor imm

let b_word op ra cc imm8 target =
  chk "ra" ra 3;
  chk "imm8" imm8 8;
  chk "target" target 12;
  fld op F.op lor fld ra F.rd lor fld cc F.cc lor fld imm8 F.imm8 lor fld target F.target

let pf_bits f =
  b2i f.tx lor (b2i f.keep lsl 1) lor (b2i f.last lsl 2) lor (b2i f.rep lsl 3) lor (b2i f.seg lsl 4) lor (b2i f.mon lsl 5) lor (b2i f.arb lsl 6)

let pf_of b =
  { tx = bit b 0; keep = bit b 1; last = bit b 2; rep = bit b 3; seg = bit b 4; mon = bit b 5; arb = bit b 6 }

let p_word ?(cond = false) op ~r ~port ~n ~pf ~rs ~aux =
  chk "r" r 3;
  chk "port" port 5;
  if port >= ports && not (cond && is_cond_port port) then
    bad "Bisa: port %d (the chip has %d%s)" port ports (if cond then " and pseudo-ports 24-31" else "; 24-31 take PCFG, PSTAT, CIN, PABORT only");
  chk "n-1" n 4;
  chk "rs" rs 3;
  chk "aux" aux 4;
  fld op F.op lor fld r F.rd lor fld port F.port lor fld n F.n lor fld pf F.pf lor fld rs F.rs lor fld aux F.aux

let count_bits = function N n -> chk "n-1" (n - 1) 4; (n - 1, 0, false) | Nr r -> (0, r, true)
let align_aux = function Lsb -> 0 | Msb -> 1 lsl F.a_msb | Raw -> 1 lsl F.a_raw

let w_word op src0 src1 target =
  chk "src0" src0 7;
  chk "src1" src1 7;
  chk "target" target 12;
  fld op F.op lor fld src0 F.src0 lor fld src1 F.src1 lor fld target F.target

let encode_a (o : op) =
  match o with
  | Nop -> 0
  | Alu { f; rd; ra; b = R rb; aux } -> r_word (alu_code f) rd ra rb aux
  | Alu { f; rd; ra; b = I imm; aux } ->
      if aux <> (if takes_aux f then imm land 0xFFFF else 0) then
        bad "Bisa: an ALU op with an immediate: aux is the immediate (bits 15:0) for SEL SET EXT INS BREV, else 0";
      i_word (alu_code f) rd ra imm
  | Ldi { rd; imm } -> i_word op_ldi rd 0 imm
  | Crc { rd; rb; n; lsb; hi; poly; wide } ->
      chk "crc n" (n - 1) 3;
      chk "poly" poly 2;
      if wide && rd land 1 = 1 then bad "Bisa: a wide CRC works on an even register";
      r_word op_crc rd 0 rb ((n - 1) lor (b2i lsb lsl F.c_lsb) lor (b2i hi lsl F.c_hi) lor (poly lsl 5) lor (b2i wide lsl F.c_wide))
  | Ld { rd; off } -> m_word op_ld rd 0 0 off
  | St { rd; off } -> m_word op_st rd 0 0 off
  | Ldx { rd; ra; off } -> m_word op_ldx rd ra 0 off
  | Stx { rd; ra; off } -> m_word op_stx rd ra 0 off
  | Push { ch; rd; pair } -> m_word op_push rd 0 ch (b2i pair lsl F.m_pair)
  | Pop { rd; ch; pair; nowait } -> m_word op_pop rd 0 ch ((b2i pair lsl F.m_pair) lor (b2i nowait lsl F.m_nowait))
  | Chk { ch; sub } -> m_word op_chk 0 0 ch (chk_sub_code sub)
  | Out { p; r; n; f; msb } ->
      let n, rs, nr = count_bits n in
      p_word op_out ~r ~port:p ~n ~pf:(pf_bits f) ~rs ~aux:((b2i nr lsl F.a_nr) lor (b2i msb lsl F.a_msb))
  | At { p } -> p_word op_out ~r:0 ~port:p ~n:0 ~pf:0 ~rs:0 ~aux:(1 lsl F.a_at)
  | In { r; p; n; al } ->
      let n, rs, nr = count_bits n in
      p_word op_in ~r ~port:p ~n ~pf:0 ~rs ~aux:((b2i nr lsl F.a_nr) lor align_aux al)
  | Drv { p; level } -> chk "level" level 2; p_word op_drv ~r:0 ~port:p ~n:0 ~pf:0 ~rs:0 ~aux:level
  | Pcfg { p; reg; sub; b } when is_cond_port p ->
      if not (ca_valid reg) then bad "Bisa: cond aux %d" reg;
      if sub <> 0 then bad "Bisa: a cond PCFG takes no sub";
      (match b with
      | R r -> p_word ~cond:true op_pcfg ~r ~port:p ~n:0 ~pf:0 ~rs:0 ~aux:reg
      | I imm -> fld op_pcfgi F.op lor fld (reg land 3) F.ci_reg lor fld p F.port lor fld (reg lsr 2) F.ci_sub lor (imm land 0xFFFF))
  | Pcfg { p; reg; sub; b = R r } -> chk "reg" reg 2; p_word op_pcfg ~r ~port:p ~n:0 ~pf:sub ~rs:0 ~aux:reg
  | Pcfg { p; reg; sub; b = I imm } ->
      chk "reg" reg 2;
      chk "port" p 5;
      if p >= ports then bad "Bisa: port %d (the chip has %d)" p ports;
      chk "PCFGI sub" (if reg = 3 then sub else 0) 2;
      fld op_pcfgi F.op lor fld reg F.ci_reg lor fld p F.port lor fld (if reg = 3 then sub else 0) F.ci_sub lor (imm land 0xFFFF)
  | Pstat { r; p } -> p_word ~cond:true op_pstat ~r ~port:p ~n:0 ~pf:0 ~rs:0 ~aux:0
  | Pabort { p } -> p_word ~cond:true op_pabort ~r:0 ~port:p ~n:0 ~pf:0 ~rs:0 ~aux:0
  | Cin { r; k; cnt } ->
      chk "cond entry" k 3;
      p_word ~cond:true op_in ~r ~port:(cond_port k) ~n:15 ~pf:(pf_bits { no_flags with keep = cnt }) ~rs:0 ~aux:(1 lsl F.a_raw)
  | Outc { p; ch; n; f; msb } -> chk "n-1" (n - 1) 4; p_word op_outc ~r:ch ~port:p ~n:(n - 1) ~pf:(pf_bits f) ~rs:0 ~aux:(b2i msb lsl F.a_msb)
  | Inc { ch; p; n; al } -> chk "n-1" (n - 1) 4; p_word op_inc ~r:ch ~port:p ~n:(n - 1) ~pf:0 ~rs:0 ~aux:(align_aux al)
  | Time { rd } -> r_word op_time rd 0 0 0
  | Sett { ra } -> r_word op_sett 0 ra 0 0
  | Addt { b = R rb; base } -> chk "base" base 1; r_word op_addt base 0 rb 0
  | Addt { b = I imm; base } -> chk "base" base 1; i_word op_addt base 0 imm
  | Rdp { rd; p } -> p_word op_rdp ~r:rd ~port:p ~n:0 ~pf:0 ~rs:0 ~aux:0
  | Evt { rd; src } -> chk "src" src 7; r_word op_evt rd 0 0 src
  | B { cc; target } -> b_word op_b 0 (cc_code cc) 0 target
  | Bi { kind; ra; imm; target } -> b_word (match kind with Beq -> op_beqi | Bne -> op_bnei | Bltu -> op_bltui) ra 0 imm target
  | Dbnz { ra; target } -> b_word op_dbnz ra 0 0 target
  | Jmp { target } -> b_word op_jmp 0 0 0 target
  | Call { target } -> b_word op_call 0 0 0 target
  | Ret -> b_word op_ret 0 0 0 0
  | Done -> b_word op_done 0 0 0 0
  | Fail { e } -> if e = fail_undef then bad "Bisa: FAIL #%d is reserved (an undefined opcode)" e; b_word op_fail 0 0 e 0
  | Wait { src0; src1; target } -> w_word op_wait src0 src1 target
  | On { entry; src; target } ->
      chk "entry" entry 2;
      chk "src" src 7;
      chk "target" target 12;
      fld op_on F.op lor fld entry F.on_k lor fld src F.on_src lor fld target F.target
  | Off { mask } -> chk "mask" mask 4; fld op_off F.op lor mask

let decode_a w : op =
  let op = get w F.op and rd = get w F.rd and ra = get w F.ra and rb = get w F.rb and ib = get w (F.imm_bit, F.imm_bit) and lo = get w F.imm in
  let target = get w F.target in
  let port = get w F.port and pn = get w F.n + 1 and pf = pf_of (get w F.pf) and rs = get w F.rs and aux = get w F.aux in
  let cnt = if bit aux F.a_nr then Nr rs else N pn in
  let al = if bit aux F.a_raw then Raw else if bit aux F.a_msb then Msb else Lsb in
  if w = 0 then Nop
    (* an undefined word: what the RTL runs (bdecode.ml's undef, from the
       same [defined_opcode]) *)
  else if op = 0 || not (defined_opcode op) then Fail { e = fail_undef }
  else if op >= 1 && op <= op_alu_last then
    let f = alu_of_code op in
    if ib = 1 then Alu { f; rd; ra; b = I lo; aux = (if takes_aux f then lo else 0) } else Alu { f; rd; ra; b = R rb; aux = lo }
  else if op = op_ldi then Ldi { rd; imm = lo }
  else if op = op_crc then
    Crc { rd; rb; n = (lo land 7) + 1; lsb = bit lo F.c_lsb; hi = bit lo F.c_hi; poly = (lo lsr 5) land 3; wide = bit lo F.c_wide }
  else if op = op_ld then Ld { rd; off = lo }
  else if op = op_st then St { rd; off = lo }
  else if op = op_ldx then Ldx { rd; ra; off = lo }
  else if op = op_stx then Stx { rd; ra; off = lo }
  else if op = op_push then Push { ch = rb; rd; pair = bit lo F.m_pair }
  else if op = op_pop then Pop { rd; ch = rb; pair = bit lo F.m_pair; nowait = bit lo F.m_nowait }
  else if op = op_chk then Chk { ch = rb; sub = chk_sub_of lo }
  else if op = op_out then if bit aux F.a_at then At { p = port } else Out { p = port; r = rd; n = cnt; f = pf; msb = bit aux F.a_msb }
  else if op = op_in && is_cond_port port then Cin { r = rd; k = port - 24; cnt = (pf_of (get w F.pf)).keep }
  else if op = op_in then In { r = rd; p = port; n = cnt; al }
  else if op = op_drv then Drv { p = port; level = aux land 3 }
  else if op = op_pcfg && is_cond_port port then Pcfg { p = port; reg = aux; sub = 0; b = R rd }
  else if op = op_pcfg then Pcfg { p = port; reg = aux land 3; sub = get w F.pf; b = R rd }
  else if op = op_pcfgi && is_cond_port port then Pcfg { p = port; reg = get w F.ci_reg lor (get w F.ci_sub lsl 2); sub = 0; b = I lo }
  else if op = op_pcfgi then
    let reg = get w F.ci_reg in
    Pcfg { p = port; reg; sub = (if reg = 3 then get w F.ci_sub else 0); b = I lo }
  else if op = op_pstat then Pstat { r = rd; p = port }
  else if op = op_pabort then Pabort { p = port }
  else if op = op_outc then Outc { p = port; ch = rd; n = pn; f = pf; msb = bit aux F.a_msb }
  else if op = op_inc then Inc { ch = rd; p = port; n = pn; al }
  else if op = op_time then Time { rd }
  else if op = op_sett then Sett { ra }
  else if op = op_addt then Addt { b = (if ib = 1 then I lo else R rb); base = rd land 1 }
  else if op = op_rdp then Rdp { rd; p = port }
  else if op = op_evt then Evt { rd; src = lo land 127 }
  else if op = op_b then B { cc = cc_of (get w F.cc); target }
  else if op = op_beqi || op = op_bnei || op = op_bltui then
    Bi { kind = (if op = op_beqi then Beq else if op = op_bnei then Bne else Bltu); ra = rd; imm = get w F.imm8; target }
  else if op = op_dbnz then Dbnz { ra = rd; target }
  else if op = op_jmp then Jmp { target }
  else if op = op_call then Call { target }
  else if op = op_ret then Ret
  else if op = op_done then Done
  else if op = op_fail then Fail { e = get w F.imm8 }
  else if op = op_wait then Wait { src0 = get w F.src0; src1 = get w F.src1; target }
  else if op = op_on then On { entry = get w F.on_k; src = get w F.on_src; target }
  else if op = op_off then Off { mask = get w F.off_mask }
  else bad "Bisa.decode_a: opcode %d is in [opcodes] but has no decoding" op

(* ---------------- Effects (registers read and written: the issue rule's facts, liveness) ---------------- *)

let blocks = function
  | Pop { nowait = false; _ } | Push _ | Out _ | At _ | In _ | Drv _ | Outc _ | Inc _ | Wait _ -> true
  | Pcfg { p; _ } -> not (is_cond_port p)
  | Cin { cnt; _ } -> not cnt
  | _ -> false

let jumps = function
  | B _ | Bi _ | Dbnz _ | Jmp _ | Call _ | Ret | Done | Fail _ -> true
  | Wait { src1; _ } -> src1 <> src_none
  | _ -> false

(* a port item (txr-gated, replayed if refused in W) *)
let port_item = function Out _ | At _ | Drv _ | Outc _ -> true | _ -> false

type effects = { r : reg list; w : reg list; rf : bool (* reads flags *); wf : bool (* writes flags *) }

let none = { r = []; w = []; rf = false; wf = false }

(* [crc_wide poly]: the chip's CRC table entry is over 16 bits wide (the
   op then works on rd:rd+1); the op's own [wide] says the same. *)
let effects ?(crc_wide = fun (_ : int) -> false) (o : op) =
  match o with
  | Nop -> none
  | Alu { f; rd; ra; b; _ } ->
      let rb = match b with R r -> [ r ] | I _ -> [] in
      let carry = match f with ADDC | SUBC | CMPC | SEL | SET -> true | _ -> false in
      let writes = match f with CMP | CMPC | TST -> [] | _ -> [ rd ] in
      let reads = match f with MOV -> [ ra ] | INS -> [ rd; ra ] | EXT | BREV | PAR -> [ ra ] | SET -> [] | _ -> ra :: rb in
      { r = reads; w = writes; rf = carry; wf = (match f with SEL | SET -> false | _ -> true) }
  | Ldi { rd; _ } -> { none with w = [ rd ] }
  | Crc { rd; rb; poly; wide; _ } ->
      let acc = if wide || crc_wide poly then [ rd; rd + 1 ] else [ rd ] in
      { none with r = rb :: acc; w = acc }
  | Ld { rd; _ } -> { none with w = [ rd ] }
  | St { rd; _ } -> { none with r = [ rd ] }
  | Ldx { rd; ra; _ } -> { none with r = [ ra ]; w = [ rd ] }
  | Stx { rd; ra; _ } -> { none with r = [ rd; ra ] }
  | Push { rd; _ } -> { none with r = [ rd ] }
  | Pop { rd; nowait; _ } -> { none with w = [ rd ]; wf = nowait }
  | Chk _ -> { none with wf = true }
  (* an RX word (keep) reads its word too: with the port's hunt (mode hs)
     it is the pattern (version 4) *)
  | Out { r; n; f; _ } -> { none with r = ((if f.seg || f.tx || f.keep then [ r ] else []) @ match n with Nr x -> [ x ] | N _ -> []) }
  | In { r; n; _ } -> { r = (match n with Nr x -> [ x ] | N _ -> []); w = [ r ]; rf = false; wf = true }
  | Cin { r; _ } -> { r = []; w = [ r ]; rf = false; wf = true }
  | Pcfg { b = R r; _ } -> { none with r = [ r ] }
  | Pcfg { b = I _; _ } -> none
  | Pstat { r; _ } | Time { rd = r } | Rdp { rd = r; _ } | Evt { rd = r; _ } -> { none with w = [ r ] }
  | Sett { ra } -> { none with r = [ ra ] }
  | Addt { b = R rb; _ } -> { none with r = [ rb ] }
  | Inc _ -> { none with wf = true }
  | Addt _ | At _ | Drv _ | Outc _ | Pabort _ | Jmp _ | Call _ | Ret | Done | Fail _ | On _ | Off _ -> none
  | B { cc; _ } -> { none with rf = cc <> Always }
  | Bi { ra; _ } -> { none with r = [ ra ] }
  | Dbnz { ra; _ } -> { none with r = [ ra ]; w = [ ra ] }
  | Wait _ -> none

(* ---------------- Printing ---------------- *)

let alu_name f =
  match f with
  | ADD -> "ADD" | ADDC -> "ADDC" | SUB -> "SUB" | SUBC -> "SUBC" | AND -> "AND" | OR -> "OR" | XOR -> "XOR" | ANDN -> "ANDN"
  | SHL -> "SHL" | SHR -> "SHR" | SAR -> "SAR" | CMP -> "CMP" | CMPC -> "CMPC" | TST -> "TST" | MOV -> "MOV" | SEL -> "SEL"
  | SET -> "SET" | EXT -> "EXT" | INS -> "INS" | BREV -> "BREV" | PAR -> "PAR"

let cc_name = function Always -> "" | Z -> "Z" | NZ -> "NZ" | C -> "C" | NC -> "NC" | N -> "N" | NP -> "NP" | P -> "P"
let sb = function R r -> Printf.sprintf "r%d" r | I i -> Printf.sprintf "#%d" i
let sn = function N n -> string_of_int n | Nr r -> Printf.sprintf "r%d" r

let show_pf f =
  String.concat ""
    (List.filter_map
       (fun (b, s) -> if b then Some (" " ^ s) else None)
       [ (f.tx, "tx"); (f.keep, "keep"); (f.last, "last"); (f.rep, "rep"); (f.seg, "seg"); (f.mon, "mon"); (f.arb, "arb") ])

let show_al = function Lsb -> "" | Msb -> " msb" | Raw -> " raw"

let show (o : op) =
  let p = Printf.sprintf in
  match o with
  | Nop -> "NOP"
  | Alu { f = (CMP | CMPC | TST) as f; ra; b; _ } -> p "%s r%d, %s" (alu_name f) ra (sb b)
  | Alu { f = (MOV | PAR) as f; rd; ra; _ } -> p "%s r%d, r%d" (alu_name f) rd ra
  | Alu { f = SET; rd; aux; _ } -> p "SET%s r%d" (cc_name (cc_of aux)) rd
  | Alu { f = (EXT | INS) as f; rd; ra; aux; _ } -> p "%s r%d, r%d, %d, %d" (alu_name f) rd ra (aux land 15) ((aux lsr 4) + 1)
  | Alu { f = BREV; rd; ra; aux; _ } -> p "BREV r%d, r%d, %d" rd ra ((aux land 15) + 1)
  | Alu { f; rd; ra; b; aux } -> p "%s r%d, r%d, %s%s" (alu_name f) rd ra (sb b) (if aux <> 0 then p " [%d]" aux else "")
  | Ldi { rd; imm } -> p "LDI r%d, #%d" rd imm
  | Crc { rd; rb; n; lsb; hi; poly; wide } ->
      p "CRC r%d%s, r%d, %d%s%s, poly%d" rd (if wide then p ":r%d" (rd + 1) else "") rb n (if lsb then " lsb" else "") (if hi then " hi" else "") poly
  | Ld { rd; off } -> p "LD r%d, [%d]" rd off
  | St { rd; off } -> p "ST r%d, [%d]" rd off
  | Ldx { rd; ra; off } -> p "LDX r%d, [r%d+%d]" rd ra off
  | Stx { rd; ra; off } -> p "STX r%d, [r%d+%d]" rd ra off
  | Push { ch; rd; pair } -> p "PUSH%s ch%d, r%d" (if pair then "2" else "") ch rd
  | Pop { rd; ch; pair; nowait } -> p "POP%s%s r%d, ch%d" (if pair then "2" else "") (if nowait then "?" else "") rd ch
  | Chk { ch; sub } -> p "%s ch%d" (match sub with Check -> "CHK" | Mark -> "MARK" | Commit -> "COMMIT" | Rewind -> "REWIND") ch
  | Out { p = pt; r; n; f; msb } -> p "OUT p%d, r%d, %s%s%s" pt r (sn n) (show_pf f) (if msb then " msb" else "")
  | At { p = pt } -> p "AT p%d" pt
  | In { r; p = pt; n; al } -> p "IN r%d, p%d, %s%s" r pt (sn n) (show_al al)
  | Drv { p = pt; level } -> p "DRV p%d, %s" pt (match level with 0 -> "low" | 1 -> "high" | _ -> "rel")
  | Pcfg { p = pt; reg; sub; b } -> p "PCFG p%d, %s, %s" pt (match reg with 0 -> "mode" | 1 -> "a" | 2 -> "b" | _ -> p "x%d" sub) (sb b)
  | Pstat { r; p = pt } -> p "PSTAT r%d, p%d" r pt
  | Pabort { p = pt } -> p "PABORT p%d" pt
  | Cin { r; k; cnt } -> p "CIN r%d, c%d%s" r k (if cnt then " cnt" else "")
  | Outc { p = pt; ch; n; f; msb } -> p "OUTC p%d, ch%d, %d%s%s" pt ch n (show_pf f) (if msb then " msb" else "")
  | Inc { ch; p = pt; n; al } -> p "INC ch%d, p%d, %d%s" ch pt n (show_al al)
  | Time { rd } -> p "TIME r%d" rd
  | Sett { ra } -> p "SETT r%d" ra
  | Addt { b; base } -> p "ADDT %s%s" (match base with 0 -> "T+" | _ -> "now+") (sb b)
  | Rdp { rd; p = pt } -> p "RDP r%d, p%d" rd pt
  | Evt { rd; src } -> p "EVT r%d, %d" rd src
  | B { cc; target } -> p "B%s %d" (cc_name cc) target
  | Bi { kind; ra; imm; target } -> p "%s r%d, #%d, %d" (match kind with Beq -> "BEQI" | Bne -> "BNEI" | Bltu -> "BLTUI") ra imm target
  | Dbnz { ra; target } -> p "DBNZ r%d, %d" ra target
  | Jmp { target } -> p "JMP %d" target
  | Call { target } -> p "CALL %d" target
  | Ret -> "RET"
  | Done -> "DONE"
  | Fail { e } -> p "FAIL #%d" e
  | Wait { src0; src1; target } -> p "WAIT %d, %d, %d" src0 src1 target
  | On { entry; src; target } -> p "ON %d, %d, %d" entry src target
  | Off { mask } -> p "OFF %d" mask


(* Words of each ISA. *)
let a_bits = 32
