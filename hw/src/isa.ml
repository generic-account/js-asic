(* The engine instruction set: ISA A, 64-bit horizontal words.

   One module for the RTL and the microcode compiler. Plain OCaml (no
   Hardcaml): the RTL takes field positions from [layout] and [field], the
   compiler builds [word]s and [encode]s them, and both are generated from
   one [params] record ([default] is the engine the DSL's limits ask for).

   This comment is the engine's specification: the RTL is built to it and
   the compiler is checked against it. "The DSL" is dsl/src/proto.mli
   (v15). The DSL defines bit timing (Lines, Timings, pin time); this spec
   defines the program store, sequencer, ALU and condition unit, and what
   the sequencer asks of the bit unit. Bit positions of every field, for
   [default], are printed by hw/test/test_isa.ml.

   =====================================================================
   1. Conventions and state
   =====================================================================
   A cycle is one 60 MHz clock. The program store is a synchronous SRAM:
   word w "issues" in cycle t when it is the sequencer's current word in t
   (its address was chosen in t-1). The next PC is chosen combinationally
   in a word's last cycle, so a jump, branch, call, return, event vector or
   ~on target issues in the next cycle: no bubbles. E is the last cycle of
   a timed step; the run after it starts at E+1 (DSL: Time).

   | State   | Width           | Meaning                                                    |
   |---------|-----------------|------------------------------------------------------------|
   | PC, LR  | pc_bits         | program counter; link register (one level)                 |
   | AM      | on_entries      | armed ~on entries (from the current word, section 6)       |
   | RF      | rf_words x 16   | vars, params, results, temps; 2 read ports A, B, 1 write;  |
   |         | + 1 zero tag    | a tagged word reads 0 until written (DATA, section 5)      |
   | ZERO    | 16              | register: reads 0, writes are dropped; "none" in fields    |
   | PR      | 16              | register: selector of MUX (Pr_ge) and FSHP (amount)        |
   | ELV     | 32 (2 regs)     | register pair: the ~elapsed var wider than 16 bits         |
   | CRCV    | 32 (2 regs)     | register pair: the crc ~reg var (copy of the CRC register) |
   | FL      | flags           | flags: 1-bit vars, 1-bit params and results, temps         |
   | ACC     | 16              | the value the last word with a 16-bit result wrote         |
   | CY, CS  | 1, 1            | carry of ADD; chain state of CMP                           |
   | PD      | pins x (lvl,v)  | pending drives of the run                                  |
   | THR     | channels x 16   | has_thr thresholds, in words (config, or THR)              |
   | SL      | stables x 32    | stable lengths, in cycles (config, or SLD)                 |
   | EC      | elapsed_bits    | cycles since the last timed step ended (saturates)         |
   Every RF word holds its value zero-extended: an op that writes a word
   masks its result to W bits (W = 0 means 16). ACC, CY, CS and PR are only
   read by the word right after the one that set them (PR: after the last
   write in the same step); the compiler never carries them across steps.

   =====================================================================
   2. Words
   =====================================================================
   Head (top bits, every word):
   | Field | Meaning                                                            |
   |-------|--------------------------------------------------------------------|
   | U     | format: 0 RUN, 1 IMM, 2 TIMED, 3 ITEM                              |
   | NX    | 0 SEQ: PC+1, the step goes on. 1 NEXT: PC+1, the step ends here.   |
   |       | 2 JMP T. 3 BR (RUN only): C ? T : PC+1. 4 CALL T: LR := PC+1.      |
   |       | 5 RET: LR. 6 DONE, 7 FAIL T[7:0] (RUN and IMM only): the           |
   |       | transaction ends (section 6). Every NX but SEQ ends a step.        |
   | T     | target; FAIL's error index; an ITEM's leaf ~else_ target           |
   | AM    | the ~on entries armed while this word is current                   |
   | AI    | 1: keep the AM of the word before (code shared by CALL)            |
   Bodies:
   | U     | Common fields               | Then                                  |
   |-------|-----------------------------|---------------------------------------|
   | RUN   | OP, C, DL, INF              | OP's fields (B is a register)         |
   | IMM   | OP, DL, INF                 | OP's fields (imm16 in B's place)      |
   | TIMED | -                           | C, TS, TO, E, EW, CONT                |
   | ITEM  | KIND, RC, RX, HS, ST        | KIND's fields                         |
   C (and every condition field) is INV:1 + SRC (section 7). DL: the word
   lasts 1 + DL cycles. INF = 1: frame work (the word runs inside a
   transfer); INF = 0: a run word. NX per format: RUN all; IMM all but BR;
   TIMED SEQ, NEXT, JMP, RET; ITEM SEQ, NEXT, JMP, CALL, RET (JMP and CALL
   only if the item has no leaf ~else_, which owns T).

   =====================================================================
   3. Sequencer: cycles, stalls, next PC
   =====================================================================
   A RUN or IMM word executes its op in its first cycle (the result is
   written at that cycle's end, visible from the next) and lasts 1 + DL
   cycles. Its NX acts in its last cycle; BR samples C there, so a BR on a
   flag the same word writes needs DL >= 1. A word may first stall (stay
   current without acting):
   | Stall | Word                                   | Until                              |
   |-------|----------------------------------------|------------------------------------|
   | S1    | RUN/IMM with INF=0, TIMED, a START     | the active transfer ends (E); it   |
   |       | ITEM that does not continue the grid   | then acts at E+1 at the earliest   |
   | S2    | the first word of a timed step or end, | the bit unit releases its lines;   |
   |       | when drives are pending                | the drives commit as it starts     |
   | S3    | ITEM                                   | the queue has room                 |
   | S4    | the word after an ITEM with HS=1       | that item completes in cycle r;    |
   |       |                                        | the word issues at r+1             |
   | S5    | POP with WAIT=1                        | the channel holds a whole word     |
   An ITEM word that does not stall takes 1 cycle, then the next word
   issues. A pure end word (RUN, OP=NOP, DL=0, INF=0, NX=DONE/FAIL) takes
   no cycle: the transaction ends in the cycle it issues.

   The engine is in a run in a cycle where a RUN/IMM word with INF=0
   executes (not stalled); otherwise it is in a timed step (TIMED, ITEM,
   INF=1, any stall). In each cycle the first of these that applies picks
   the next PC (DSL: In one cycle):
   | # | What                                  | Next                              |
   |---|---------------------------------------|-----------------------------------|
   | 1 | host stop pending, and cuttable       | the end (stopped)                 |
   | 2 | ~on fired (pending), and cuttable     | the target of the first such entry|
   | 3 | a bit unit event (section 5)          | its vector                        |
   | 4 | the word completes (TIMED: condition) | by NX                             |
   | 5 | TIMED timeout                         | T                                 |
   "Cuttable": at once in a timed step; in a run, in the last cycle of a
   word whose NX is not SEQ (the current step's end). A stop or an ~on seen
   in cycle t stays pending until then. The cut cycle is E for the step
   cut; the target issues at E+1, pending drives commit then, the bit unit
   releases tx and our clock and drops the grid, a TIMED word stores no
   ~elapsed, and every other pending ~on is dropped.

   =====================================================================
   4. Timed steps
   =====================================================================
   TIMED word, issued (after S1, S2) at S. L = TO (TS=0; 0: no timeout),
   or (TS=1) L = max(reg[R], FLOOR, 1) with R, R+1 read at S through ports
   A, B if TWO (TO = FLOOR:TWO:R). C is checked in every cycle t from S
   (a source or slot as the condition unit sees it in t; DSL: Watched
   conditions): the first t <= S+L-1 where it holds is E; if none, E =
   S+L-1, a timeout (#4 beats #5 in cycle S+L-1). C = FALSE is a hold of
   exactly L cycles. Next: SEQ/NEXT: PC+1 on the condition, T on a timeout
   (a wait's else_); JMP: T and RET: LR on either (a hold, or a wait whose
   timeout goes on after it). ~elapsed: E <>
   ZERO, then in cycle E (also on timeout, not if cut) the destination :=
   min(EC, 2^w - 1), w = EW+1 (an RF word) or EW+17 (E = ELV0: the ELV
   pair). CONT = 1: the word is entered from the timeout of the TIMED word
   before it and continues its step (no S2, no drive commit, EC and the
   condition go on): a constant longer than 2^24 - 1 is a chain.
   POP wait (S5) from S: E = the first cycle the channel holds a whole
   word; the POP then executes at E+1. A transfer: section 5.
   EC: 1 in the cycle after a timed step's last cycle (cut or not), and in
   the transaction's first cycle; +1 per cycle, saturating. Drives: DRV
   sets PD; PD commits (the engine's outputs change; pin_share puts them on
   the pin a cycle later) in the first cycle of the next timed step, of
   the end, or of an ~on target (after S2), and clears.

   =====================================================================
   5. Transfers and the bit unit
   =====================================================================
   ST <> 0 starts a transfer (1 send, 2 receive) on the line slot of its
   context RC. If the bit unit's grid on that line is live (the last timed
   step was a transfer on it, not cut off, and only a run since) it
   continues the grid: the word goes into the queue at once, even before
   the transfer before has ended (that one's E is its last read; this
   step's S is E+1). Otherwise it stalls (S1, S2) and the transfer starts
   fresh in the cycle it issues (S). The transfer is active until it ends.
   The bit unit holds a queue of [queue] items, the first current. An item
   word enters the queue as it issues; the next item becomes current when
   the current one completes, at its last bit's read r (DSL: change, read,
   pin time), or as it becomes current if it has no bits (count 0). An
   item sends or reads its bits exactly as the DSL says; it is due at its
   first bit's change (ours) or read (theirs) and must be in the queue by
   then: the compiler's due check guarantees it (section 8).
   This side drives an item iff RX = (the transfer is a receive); losing an
   arbitration makes the transfer a receive from that bit (no event).
   HS = 1: the next word waits (S4) for this item to complete: frame work
   (INF = 1 words: tests, ~bits, ~words, sent values) runs from r+1 and the
   item after it issues at the latest in its due cycle (an ITEM is usable
   in the cycle it issues). The transfer ends when its last item completes
   (E = r), the last item being the last one issued before a word S1 holds
   (INF = 0 RUN/IMM, TIMED, a fresh START, a pure end word); that word acts
   at max(its issue, E+1). An until-ended UNTIL: E = the cycle UNTIL is
   seen. An event: E = its read.
   Events, at a read r of the current item (or, for an underrun, at the
   read of the bit before it; the first bit of a transfer: at S):
   | Event                                       | Vector to            |
   |---------------------------------------------|----------------------|
   | leaf: EXPECT differs; STREAM/UNTIL with ELSE | T of the item's word |
   |   over/underruns; HUNT not found by X       |                      |
   | reg: stuffing error; chars error            | context H_REG        |
   | mon: monitored bit differs                  | context H_MON        |
   Several at once: leaf, then mon before reg if the context's MON_IN,
   else reg before mon. E = r, the queue and any stall are dropped, the
   vector issues at r+1 (its steps are a run, INF = 0).
   RF ports: the bit unit reads through A, B and writes through the write
   port, only in cycles where no RUN/IMM word executes (frame work runs
   only after an HS item, when the queue is empty; the bit unit writes
   only at reads): line lengths (<= 2 registers) as a START issues, X as
   an item becomes current, a sent word as its first bit is due, a read
   word as its last bit is read.
   | KIND   | Fields                 | Bits                         | Reader                     | Sender                    |
   |--------|------------------------|------------------------------|----------------------------|---------------------------|
   | DATA   | R FL LEN X CT INTO     | n = min(LEN, count): count = | writes each word as its    | sends; INTO <> none: reads|
   |        |                        | all (X=ZERO), reg[X], or (CT)| last bit is read; words not| rx at each read into INTO |
   |        |                        | what the DATA before left; R | reached: zero tag, bits not|                           |
   |        |                        | words from bit 0 (FL: flag R)| reached: 0                 |                           |
   | CONST  | VALUE LEN REPS EXPECT  | LEN bits of VALUE, REPS times| EXPECT: compares (leaf)    | sends                     |
   | SKIP   | X N                    | reg[X] (or N), nobody drives | -                          | - (our clock runs)        |
   | STREAM | CH ELSE X N INTO       | reg[X] (or N) words of CH's  | pushes CH as a word's last | takes a word from CH as   |
   |        |                        | width                        | bit is read                | its first bit is due; INTO|
   |        |                        |                              |                            | as the DSL says           |
   | UNTIL  | CH ELSE UNTIL COUNT OK | words until UNTIL (watched   | pushes; at E: COUNT :=     | (reader only)             |
   |        |                        | from the transfer's start)   | words, OK := crc match     |                           |
   | CHECK  | PAR OK                 | the CRC (PAR: parity) bits   | compares; OK := match      | sends                     |
   | HUNT   | PATTERN LEN X          | until the last LEN read equal| X <> ZERO: leaf event at   | (reader only)             |
   |        |                        | PATTERN                      | the reg[X]-th bit read     |                           |
   Bit order: a value's bit LEN-1 goes first on an MSB-first line, bit 0
   first on LSB-first (VALUE, PATTERN, and a DATA's R words read as one
   LEN-bit value). OK, COUNT, INTO and the dests below are "none" as all
   1s (flags) or ZERO (registers).
   Context RC (config table [contexts], type [context]): the line slot, the
   arbitration's won flag, the regions its items are inside (CRC config
   index, PAR init/xor_out, STF after/value, CHR parity/stop/ok flag, MON,
   ARB, CRCV copy) and the handlers H_REG, H_MON. A region of a kind starts
   at an item whose context has it after one whose context has not (or has
   other parameters for it) and ends likewise; a CHECK ends its CRC/PAR.
   Chars OK is stored as its region ends; won := 1 (send) / 0 (receive) as
   a transfer with ARB starts, 0 at the losing bit.

   =====================================================================
   6. Machines, ~on, calls, the end
   =====================================================================
   ~on table (config, [on_entries] entries of [on_entry]: a condition and
   a target), in priority order: an outer machine's entries first, then
   each machine's in listed order. AM (or, with AI, the AM before) is the
   set armed in a cycle. An armed entry fires in cycle t when its
   condition holds in t and did not in t-1 while armed (a disarmed entry's
   "before" is 0, so one true as its machine starts fires at once). The
   compiler sets AM on every word to its machine's entries and those of
   the machines around it; an ~on target's word has its own AM.
   CALL T: LR := PC+1 (the word after the CALL word), go to T. RET: go to
   LR. One level; both take no cycle (they are NX). Shared code uses AI=1.
   The end: DONE/FAIL on a RUN/IMM word ends the transaction in the cycle
   after the word; a pure end word ends it in its own cycle. The end
   cycle X: PD commits, then every pin rests (DSL: Pins), the bit unit
   stops, AM := 0, the host sees done / error T[7:0] / stopped (#1).
   Host start of transaction k: PC := entry[k]; its first word issues in
   cycle X0, where EC := 1. Registers and flags keep their values.

   =====================================================================
   7. Operands and ops
   =====================================================================
   Registers (A, B, D, R, X, E fields: reg_bits): 0 .. rf_words-1 the RF;
   then from the top 2^reg_bits-1 down: ZERO, PR, ELV0, ELV1, CRCV0, CRCV1
   (ELVx/CRCVx: low/high word). Flag fields: 0 .. flags-1, all 1s = none.
   Condition sources (SRC), in this order from 0: flags; Level (the pin's
   synchronised level, as the engine sees it), Rises, Falls of each local
   pin; slots (4 inputs and a LUT16, config); stables; Has (has_data of a
   from_host channel, has_room of a to_host one: 1 whole word); Has_thr
   (THR[ch] words); FALSE; TRUE. INV complements.
   | OP    | RUN (B: register)                       | IMM (B: imm16)            |
   |-------|-----------------------------------------|---------------------------|
   | NOP   | -                                       | -                         |
   | ADD   | D := (A' + B' + cin) & W; CY := carry;  | same                      |
   |       | A' = INV_A ? ~A : A (B' alike);         |                           |
   |       | cin: 0, 1, CY                           |                           |
   | LOGIC | D := LUT(A, B) per bit & W; LUT bit 2a+b| same (move/load: LUT = B) |
   | CMP   | flag F := KIND (A, B) over CHAIN (below)| same                      |
   | FSH   | D := (ACCUM ? ACC : 0) | ((B:A) >> K) & W | -                       |
   | FSHP  | BYB=0: q = PR[4], s = PR[3:0]; right:   | -                         |
   |       | ((q ? 0:B : B:A) >> s), left: ((q ? B:0 |                           |
   |       | : A:B) << s)[31:16]. BYB=1: s = B[3:0], |                           |
   |       | A >> s or A << s. & W                   |                           |
   | MUX   | D := sel ? A : B; sel = SRC (By) or     | D := sel ? imm : A        |
   |       | PR >= K (Pr_ge)                         |                           |
   | BSET  | D := A with bit K := V (a condition)    | -                         |
   | BTST  | flag F := A[K]                          | -                         |
   | SEL   | PR := A; D := B                         | PR := A; D := imm         |
   | FOP   | flag F := LUT8 bit 4z+2x+y; x, y SRC, z | -                         |
   |       | the word's C                            |                           |
   | POP   | entry J of the oldest whole word of CH; | -                         |
   |       | D := (entry >> K) & W (FL: flag D :=    |                           |
   |       | entry[K]); WAIT: S5 first; LAST: remove |                           |
   | PUSH  | entry J of the word into CH := A (FL:   | := imm                    |
   |       | flag); J=0 with no room for a whole     |                           |
   |       | word: the word is dropped (overflow);   |                           |
   |       | LAST: the word is complete              |                           |
   | THR   | THR[CH] := A                            | -                         |
   | SLD   | SL[I] := B:A                            | -                         |
   | DRV   | PD[PIN] := LEVEL (0 low, 1 high, 2 rel.)| -                         |
   ACC := the D value of ADD, LOGIC, FSH, FSHP, MUX, BSET, SEL, POP (not FL).
   CMP, lowest word first: EQ/NE: CS := (CHAIN ? CS : 1) & A = B; LT/GE:
   CS := A < B | (A = B & CHAIN & CS); GT/LE: CS := A > B | (A = B & CHAIN
   & CS); F := CS (EQ, LT, GT) or ~CS (NE, GE, LE); unsigned.

   =====================================================================
   8. From the IR: words and cycles
   =====================================================================
   The compiler emits, for each step, words whose cycles (sum of 1 + DL)
   are exactly the DSL's cost: never more words than the cost, then DL or
   NOP padding. Per operator (ops, DSL: Timed steps; per result word):
   | IR                         | DSL ops                 | Words                              |
   |----------------------------|-------------------------|------------------------------------|
   | &: |: ^: (1-bit: FOP)      | 1 per word              | LOGIC (IMM LOGIC with a constant)  |
   | +: -:                      | 1 per word              | ADD, low word first, cin CY        |
   | ==: <: (with ~: around)    | 1 per word              | CMP chain, the last gives F        |
   | ~:                         | 0                       | INV_A/INV_B, LUT, C's INV, swap    |
   | concat                     | 1 per piece             | FSH (a word's first piece), FSH    |
   |                            |                         | ACCUM (the next), BSET (a flag),   |
   |                            |                         | IMM LOGIC (a constant); 0s free    |
   | select                     | 1 per word selected     | FSH (BTST: one bit into a flag)    |
   | mux2, 1-bit var selector   | 1 per word              | MUX By                             |
   | mux n, other selector      | (n-1) per word + 1      | the +1 writes PR (SEL; IMM SEL     |
   |                            |                         | also loads a constant first case), |
   |                            |                         | then n-1 MUX Pr_ge k per word      |
   | log_shift (srl/sll)        | 1 per word              | FSHP BYB=1 (1 word), else PR + FSHP|
   Steps:
   | IR                    | DSL cycles          | Words                                         |
   |-----------------------|---------------------|-----------------------------------------------|
   | x := e                | stores x + ops e    | e's ops, each word's last op writing x; no op:|
   |                       |                     | 1 move per word; into a concatenation: 1 FSH  |
   |                       |                     | (BTST) per var word                           |
   | push ch e             | chunks e + ops e    | e's ops, then 1 PUSH per entry, LAST on the   |
   |                       |                     | last                                          |
   | pop ch ~into:x        | stores x            | 1 POP per var word / flag, WAIT on the first, |
   |                       |                     | LAST on the last (a wait: S5, a timed step)   |
   | branch c a b          | 1 + ops c           | c's ops (into a flag), BR on it (a NOP word,  |
   |                       |                     | or the last op word with DL >= 1); one arm at |
   |                       |                     | PC+1, one at T; an arm not ending at the join |
   |                       |                     | ends with NX=JMP (no cycle)                   |
   | drive p l             | 1                   | DRV                                           |
   | goto s                | 1                   | NX=JMP on a run word with DL+1, or NOP+JMP    |
   | fail e                | 0                   | NX=FAIL on the run's last word, or a pure end |
   | machine ~on           | ~on timer_ops       | AM on its words; SLD/THR for its run-time     |
   |                       |                     | stable lengths and ~words                     |
   | hold t                | t                   | TIMED C=FALSE (TS=1 for cycles_of)            |
   | wait c ~timeout ...   | the wait            | TIMED (C: c's source or slot; T: else_, or the|
   |                       |                     | continuation with NX=JMP); ~elapsed: E, EW    |
   | send / receive        | the transfer        | items; the first with ST; HUNT first for      |
   |                       |                     | ~hunt (X: within)                             |
   | (end of a run)        | setup of the step   | its run-time lengths into registers (or read  |
   |                       |                     | in place), SLD/THR, the first item's work     |
   Frames: field: DATA (a part or <= 240-bit piece each, the first with X,
   the rest CT); expect/reserved: CONST (REPS repeats); skip: SKIP; stream
   ~words: STREAM; stream ~count: UNTIL; crc: the CRC (PAR) region and a
   CHECK after its items (UNTIL's OK if they end in one); stuffed, chars,
   monitored, arbitration: contexts; by_receiver: RX=1; a branch or other
   test: HS on the item before, its words with INF=1 (tests in one bit run
   one after the other), arms as in a run. Compiler rules: INF=1 words
   only after an HS item or another INF word; every item that work follows
   has HS; the work between two bits, plus 1 per item word after the first
   issued there, is less than the DSL's room.
*)

(* ------------------------------------------------------------------ *)
(* Parameters                                                          *)
(* ------------------------------------------------------------------ *)

type params = {
  reg_bits : int; (* register address width: RF words and specials *)
  rf_words : int; (* RF words: vars, params, results (32 by the DSL's limit) and temps *)
  pc_bits : int; (* program address width (at least 8: FAIL's error index) *)
  flags : int; (* flags: 1-bit vars (32 by the DSL), 1-bit params/results, temps *)
  pins : int; (* local pins of a process *)
  lines : int; (* line slots *)
  slots : int; (* condition slots (watched conditions that combine inputs) *)
  stables : int; (* stable timers *)
  on_entries : int; (* ~on entries *)
  channels : int; (* host FIFO ports *)
  contexts : int; (* region contexts *)
  transactions : int; (* entry table *)
  crc_configs : int; (* CRC configurations wider than 1 bit *)
  queue : int; (* bit unit item queue *)
  timer_bits : int; (* step timer *)
  elapsed_bits : int; (* EC *)
  stable_bits : int; (* stable timer counters and SL *)
}

let default =
  {
    reg_bits = 6;
    rf_words = 40;
    pc_bits = 9;
    flags = 40;
    pins = 8;
    lines = 3;
    slots = 8;
    stables = 6;
    on_entries = 4;
    channels = 6;
    contexts = 8;
    transactions = 8;
    crc_configs = 2;
    queue = 2;
    timer_bits = 32;
    elapsed_bits = 24;
    stable_bits = 32;
  }

let err fmt = Printf.ksprintf invalid_arg fmt

(* Bits to hold 0 .. n-1 (at least 1). *)
let clog2 n =
  let rec go k = if 1 lsl k >= n then k else go (k + 1) in
  max 1 (go 0)

let word_bits = 64

(* ------------------------------------------------------------------ *)
(* Operands                                                            *)
(* ------------------------------------------------------------------ *)

type reg =
  | R of int (* RF word *)
  | Zero
  | Pr
  | Elv of int (* 0 low, 1 high *)
  | Crcv of int (* 0 low, 1 high *)

let specials = 6
let top p = (1 lsl p.reg_bits) - 1

let reg_index p = function
  | R i ->
      if i < 0 || i >= p.rf_words then err "register r%d: the RF has %d words" i p.rf_words;
      i
  | Zero -> top p
  | Pr -> top p - 1
  | Elv i when i = 0 || i = 1 -> top p - 2 - i
  | Crcv i when i = 0 || i = 1 -> top p - 4 - i
  | Elv i | Crcv i -> err "special register word %d: 0 or 1" i

let reg_of_index p i =
  let t = top p in
  if i = t then Zero
  else if i = t - 1 then Pr
  else if i = t - 2 || i = t - 3 then Elv (t - 2 - i)
  else if i = t - 4 || i = t - 5 then Crcv (t - 4 - i)
  else if i < p.rf_words then R i
  else err "register index %d: not an RF word (%d) or a special" i p.rf_words

(* A flag field: an index, or none (all 1s). *)
let flag_index p = function
  | None -> top p
  | Some f ->
      if f < 0 || f >= p.flags then err "flag f%d: there are %d flags" f p.flags;
      f

let flag_of_index p i =
  if i = top p then None else if i < p.flags then Some i else err "flag index %d: there are %d flags" i p.flags

type source =
  | Flag of int
  | Level of int (* a local pin *)
  | Rises of int
  | Falls of int
  | Slot of int
  | Stable of int
  | Has of int (* channel: has_data (from_host) / has_room (to_host), 1 word *)
  | Has_thr of int (* channel: THR[ch] words *)
  | False
  | True

type cond = { inv : bool; src : source }

(* The source groups, in index order. *)
let groups p =
  [
    ("flag", p.flags, fun i -> Flag i);
    ("level", p.pins, fun i -> Level i);
    ("rises", p.pins, fun i -> Rises i);
    ("falls", p.pins, fun i -> Falls i);
    ("slot", p.slots, fun i -> Slot i);
    ("stable", p.stables, fun i -> Stable i);
    ("has", p.channels, fun i -> Has i);
    ("has_thr", p.channels, fun i -> Has_thr i);
    ("false", 1, fun _ -> False);
    ("true", 1, fun _ -> True);
  ]

let source_count p = List.fold_left (fun n (_, k, _) -> n + k) 0 (groups p)
let src_bits p = clog2 (source_count p)
let cond_bits p = src_bits p + 1

let source_index p s =
  let group, i =
    match s with
    | Flag i -> ("flag", i)
    | Level i -> ("level", i)
    | Rises i -> ("rises", i)
    | Falls i -> ("falls", i)
    | Slot i -> ("slot", i)
    | Stable i -> ("stable", i)
    | Has i -> ("has", i)
    | Has_thr i -> ("has_thr", i)
    | False -> ("false", 0)
    | True -> ("true", 0)
  in
  let rec find base = function
    | [] -> assert false
    | (g, k, _) :: rest ->
        if g = group then (
          if i < 0 || i >= k then err "condition source %s %d: there are %d" g i k;
          base + i)
        else find (base + k) rest
  in
  find 0 (groups p)

let source_of_index p n =
  let rec find base = function
    | [] -> err "condition source index %d: there are %d" n (source_count p)
    | (_, k, make) :: rest -> if n < base + k then make (n - base) else find (base + k) rest
  in
  find 0 (groups p)

let cond_value p c = (if c.inv then 1 lsl src_bits p else 0) lor source_index p c.src
let cond_of_value p v = { inv = (v lsr src_bits p) land 1 = 1; src = source_of_index p (v land ((1 lsl src_bits p) - 1)) }

(* A DATA operand, a POP destination, a PUSH source: a register or a flag. *)
type loc = Reg of reg | Flg of int

(* ------------------------------------------------------------------ *)
(* Words                                                               *)
(* ------------------------------------------------------------------ *)

type nx = Seq | Next | Jmp | Br | Call | Ret | Done | Fail

type head = {
  nx : nx;
  t : int; (* target, error index, or an item's leaf ~else_ target *)
  am : int; (* armed ~on entries, one bit each *)
  ai : bool; (* keep the AM before *)
}

type cin = C0 | C1 | Cy
type cmp = Eq | Ne | Lt | Ge | Gt | Le
type level = Low | High | Released
type msel = By of source | Pr_ge of int

(* RUN ops; B is a register. W: result width 1..16 (16 is encoded 0). *)
type op =
  | Nop
  | Add of { d : reg; a : reg; b : reg; w : int; cin : cin; inv_a : bool; inv_b : bool }
  | Logic of { d : reg; a : reg; b : reg; w : int; lut : int }
  | Cmp of { f : int; a : reg; b : reg; kind : cmp; chain : bool }
  | Fsh of { d : reg; a : reg; b : reg; w : int; k : int; accum : bool }
  | Fshp of { d : reg; a : reg; b : reg; w : int; left : bool; byb : bool }
  | Mux of { d : reg; a : reg; b : reg; sel : msel }
  | Bset of { d : reg; a : reg; k : int; c : cond }
  | Btst of { f : int; a : reg; k : int }
  | Sel of { d : reg; a : reg; b : reg }
  | Fop of { f : int; x : source; y : source; lut : int }
  | Pop of { d : loc; ch : int; j : int; last : bool; wait : bool; k : int; w : int }
  | Push of { a : loc; ch : int; j : int; last : bool }
  | Thr of { a : reg; ch : int }
  | Sld of { a : reg; b : reg; i : int }
  | Drv of { pin : int; level : level }

(* IMM ops; imm16 in B's place. *)
type iop =
  | Iadd of { d : reg; a : reg; imm : int; w : int; cin : cin; inv_a : bool; inv_b : bool }
  | Ilogic of { d : reg; a : reg; imm : int; w : int; lut : int }
  | Icmp of { f : int; a : reg; imm : int; kind : cmp; chain : bool }
  | Imux of { d : reg; a : reg; imm : int; sel : msel }
  | Isel of { d : reg; a : reg; imm : int }
  | Ipush of { imm : int; ch : int; j : int; last : bool }

(* A TIMED word's length: TS=0 cycles (0: none), or TS=1 from registers. *)
type length = Cycles of int | From of { r : reg; two : bool; floor : int }

type timed = {
  c : cond; (* FALSE: hold *)
  len : length;
  elapsed : (reg * int) option; (* destination (an RF word or Elv 0) and its width *)
  cont : bool;
}

type amount = N of int | In of reg (* an immediate, or a register *)
type count = All | Upto of reg | Rest
type start = Send | Receive

type payload =
  | Data of { src : loc; len : int; count : count; into : loc option }
  | Const of { value : int; len : int; reps : int; expect : bool }
  | Skip of amount
  | Stream of { ch : int; has_else : bool; words : amount; into : int option }
  | Until of { ch : int; has_else : bool; until : cond; count_to : reg; ok : int option }
  | Check of { parity : bool; ok : int option }
  | Hunt of { pattern : int; len : int; within : reg option }

type item = {
  rc : int; (* region context *)
  rx : bool; (* the receiver's item (by_receiver) *)
  hs : bool; (* the next word waits for this item to complete *)
  st : start option; (* starts a transfer *)
  payload : payload;
}

type body = Run of { c : cond; dl : int; inf : bool; op : op } | Imm of { dl : int; inf : bool; op : iop } | Timed of timed | Item of item

type word = { head : head; body : body }

(* Configuration the words refer to (loaded by the host while idle). *)
type context = {
  line : int;
  won : int option; (* arbitration's won flag *)
  crc : int option; (* CRC config index: inside a crc wider than 1 bit *)
  crc_reg : bool; (* copy the CRC register into CRCV after each bit *)
  parity : (bool * bool) option; (* inside a parity: init, xor_out *)
  stuff : (int * bool option) option; (* inside a stuffed: after, value *)
  chars : ([ `Even | `Odd ] option * int * int option) option; (* parity, stop bits, ok flag *)
  mon : bool;
  arb : bool;
  mon_in : bool; (* the monitored is inside the stuffed/chars: a mon event goes first *)
  h_reg : int option; (* stuffing / chars error target *)
  h_mon : int option; (* monitor mismatch target *)
}

type on_entry = { on_cond : cond; target : int }

(* ------------------------------------------------------------------ *)
(* Codes                                                               *)
(* ------------------------------------------------------------------ *)

let nx_codes = [ (Seq, 0); (Next, 1); (Jmp, 2); (Br, 3); (Call, 4); (Ret, 5); (Done, 6); (Fail, 7) ]
let cin_codes = [ (C0, 0); (C1, 1); (Cy, 2) ]
let cmp_codes = [ (Eq, 0); (Ne, 1); (Lt, 2); (Ge, 3); (Gt, 4); (Le, 5) ]
let level_codes = [ (Low, 0); (High, 1); (Released, 2) ]
let start_codes = [ (None, 0); (Some Send, 1); (Some Receive, 2) ]
let code table x = List.assoc x table

let of_code what table n =
  match List.find_opt (fun (_, c) -> c = n) table with Some (x, _) -> x | None -> err "%s code %d" what n

let u_run = 0
let u_imm = 1
let u_timed = 2
let u_item = 3

let op_names =
  [| "nop"; "add"; "logic"; "cmp"; "fsh"; "fshp"; "mux"; "bset"; "btst"; "sel"; "fop"; "pop"; "push"; "thr"; "sld"; "drv" |]

let op_code = function
  | Nop -> 0
  | Add _ -> 1
  | Logic _ -> 2
  | Cmp _ -> 3
  | Fsh _ -> 4
  | Fshp _ -> 5
  | Mux _ -> 6
  | Bset _ -> 7
  | Btst _ -> 8
  | Sel _ -> 9
  | Fop _ -> 10
  | Pop _ -> 11
  | Push _ -> 12
  | Thr _ -> 13
  | Sld _ -> 14
  | Drv _ -> 15

let iop_code = function Iadd _ -> 1 | Ilogic _ -> 2 | Icmp _ -> 3 | Imux _ -> 6 | Isel _ -> 9 | Ipush _ -> 12
let imm_ops = [ 1; 2; 3; 6; 9; 12 ]
let kind_names = [| "data"; "const"; "skip"; "stream"; "until"; "check"; "hunt" |]

let kind_code = function
  | Data _ -> 0
  | Const _ -> 1
  | Skip _ -> 2
  | Stream _ -> 3
  | Until _ -> 4
  | Check _ -> 5
  | Hunt _ -> 6

(* ------------------------------------------------------------------ *)
(* Layout                                                              *)
(* ------------------------------------------------------------------ *)

type field = { name : string; lo : int; width : int; doc : string }

(* The variant a word's fields depend on: format and op or kind. *)
type shape = Run_op of int | Imm_op of int | Timed_word | Item_kind of int

let shape_name = function
  | Run_op o -> "RUN " ^ op_names.(o)
  | Imm_op o -> "IMM " ^ op_names.(o)
  | Timed_word -> "TIMED"
  | Item_kind k -> "ITEM " ^ kind_names.(k)

let all_shapes =
  List.init 16 (fun o -> Run_op o)
  @ List.map (fun o -> Imm_op o) imm_ops
  @ [ Timed_word ]
  @ List.init (Array.length kind_names) (fun k -> Item_kind k)

let head_spec p =
  [
    ("u", 2, "format: 0 RUN, 1 IMM, 2 TIMED, 3 ITEM");
    ("nx", 3, "next: SEQ NEXT JMP BR CALL RET DONE FAIL");
    ("t", p.pc_bits, "target / error index / leaf else_ target");
    ("am", p.on_entries, "armed ~on entries");
    ("ai", 1, "keep the AM before");
  ]

let common_spec p = function
  | Run_op _ ->
      [
        ("op", 4, "op");
        ("c", cond_bits p, "BR condition (FOP: input z)");
        ("dl", 3, "extra cycles");
        ("inf", 1, "frame work");
      ]
  | Imm_op _ -> [ ("op", 4, "op"); ("dl", 3, "extra cycles"); ("inf", 1, "frame work") ]
  | Timed_word -> []
  | Item_kind _ ->
      [
        ("kind", 3, "item kind");
        ("rc", clog2 p.contexts, "region context");
        ("rx", 1, "the receiver's item");
        ("hs", 1, "the next word waits for this item");
        ("st", 2, "starts a transfer: 1 send, 2 receive");
      ]

let specific_spec p shape =
  let rb = p.reg_bits and cb = cond_bits p and sb = src_bits p and chb = clog2 p.channels in
  let d = ("d", rb, "destination register") and a = ("a", rb, "operand A") and b = ("b", rb, "operand B") in
  let f = ("f", rb, "destination flag") and w = ("w", 4, "result width (0: 16)") in
  let imm = ("imm", 16, "operand B: immediate") in
  let pad n = ("pad", n, "0") in
  match shape with
  | Run_op 0 -> []
  | Run_op 1 -> [ d; a; b; w; ("cin", 2, "carry in: 0, 1, CY"); ("inv_a", 1, "complement A"); ("inv_b", 1, "complement B") ]
  | Run_op 2 -> [ d; a; b; w; ("lut", 4, "bit 2a+b") ]
  | Run_op 3 -> [ f; a; b; ("kind", 3, "EQ NE LT GE GT LE"); ("chain", 1, "continue CS") ]
  | Run_op 4 -> [ d; a; b; w; ("k", 4, "right shift of B:A"); ("accum", 1, "OR into ACC") ]
  | Run_op 5 -> [ d; a; b; w; ("left", 1, "shift left"); ("byb", 1, "amount B[3:0], one word (else PR)") ]
  | Run_op 6 -> [ d; a; b; ("sel", cb, "top 0: source (A if true); top 1: PR >= low bits") ]
  | Run_op 7 -> [ d; a; ("k", 4, "bit"); ("v", cb, "the bit's value") ]
  | Run_op 8 -> [ f; a; ("k", 4, "bit") ]
  | Run_op 9 -> [ d; a; b ]
  | Run_op 10 -> [ f; ("x", sb, "source x"); ("y", sb, "source y"); ("lut", 8, "bit 4z+2x+y") ]
  | Run_op 11 ->
      [
        ("d", rb, "destination (FL: flag)");
        ("fl", 1, "d is a flag: entry bit k");
        ("ch", chb, "from_host channel");
        ("j", 3, "entry of the word");
        ("last", 1, "remove the word");
        ("wait", 1, "stall until a whole word");
        ("k", 4, "right shift");
        w;
      ]
  | Run_op 12 ->
      [
        ("a", rb, "source (FL: flag)");
        ("fl", 1, "a is a flag");
        ("ch", chb, "to_host channel");
        ("j", 3, "entry of the word");
        ("last", 1, "the word is complete");
      ]
  | Run_op 13 -> [ a; ("ch", chb, "channel") ]
  | Run_op 14 -> [ a; b; ("i", clog2 p.stables, "stable") ]
  | Run_op 15 -> [ ("pin", clog2 p.pins, "local pin"); ("level", 2, "0 low, 1 high, 2 released") ]
  | Imm_op 1 -> [ d; a; imm; w; ("cin", 2, "carry in: 0, 1, CY"); ("inv_a", 1, "complement A"); ("inv_b", 1, "complement imm") ]
  | Imm_op 2 -> [ d; a; imm; w; ("lut", 4, "bit 2a+b") ]
  | Imm_op 3 -> [ f; a; imm; ("kind", 3, "EQ NE LT GE GT LE"); ("chain", 1, "continue CS") ]
  | Imm_op 6 -> [ d; a; imm; ("sel", cb, "top 0: source (imm if true); top 1: PR >= low bits") ]
  | Imm_op 9 -> [ d; a; imm ]
  | Imm_op 12 -> [ pad (2 * rb); imm; ("ch", chb, "to_host channel"); ("j", 3, "entry of the word"); ("last", 1, "the word is complete") ]
  | Timed_word ->
      [
        ("c", cb, "condition (FALSE: hold)");
        ("ts", 1, "length from registers");
        ("to", 24, "TS=0: cycles (0 none); TS=1: floor:two:r");
        ("e", rb, "elapsed destination (ZERO: none)");
        ("ew", 4, "elapsed width - 1 (ELV: - 17)");
        ("cont", 1, "continues the TIMED word before");
      ]
  | Item_kind 0 ->
      [
        ("r", rb, "register (FL: flag)");
        ("fl", 1, "r and into are flags");
        ("len", 8, "bits");
        ("x", rb, "count register (ZERO: all)");
        ("ct", 1, "count: what the DATA before left");
        ("into", rb, "readback destination (none: all 1s)");
      ]
  | Item_kind 1 -> [ ("value", 16, "pattern"); ("len", 4, "bits - 1"); ("reps", 8, "repeats - 1"); ("expect", 1, "compare") ]
  | Item_kind 2 -> [ ("x", rb, "count register (ZERO: n)"); ("n", 12, "bits") ]
  | Item_kind 3 ->
      [
        ("ch", chb, "channel");
        ("else", 1, "over/underrun is a leaf event");
        ("x", rb, "words register (ZERO: n)");
        ("n", 12, "words");
        ("into_en", 1, "push what a loser reads");
        ("into", chb, "to_host channel for that");
      ]
  | Item_kind 4 ->
      [
        ("ch", chb, "to_host channel");
        ("else", 1, "overrun is a leaf event");
        ("until", cb, "ends the stream");
        ("count", rb, "words read: register");
        ("ok", rb, "crc ok flag (all 1s: none)");
      ]
  | Item_kind 5 -> [ ("par", 1, "parity, not the CRC"); ("ok", rb, "match flag (all 1s: none)") ]
  | Item_kind 6 -> [ ("pattern", 16, "pattern"); ("len", 4, "bits - 1"); ("x", rb, "within register (ZERO: none)") ]
  | Run_op o | Imm_op o -> err "op %d: none" o
  | Item_kind k -> err "item kind %d: none" k

let head_bits p = List.fold_left (fun n (_, w, _) -> n + w) 0 (head_spec p)
let body_bits p = word_bits - head_bits p

(* Pack from [hi] down, or from [lo] up. *)
let pack_down hi l =
  List.rev (snd (List.fold_left (fun (hi, acc) (name, width, doc) -> (hi - width, { name; lo = hi - width; width; doc } :: acc)) (hi, []) l))

let pack_up lo l =
  List.rev (snd (List.fold_left (fun (lo, acc) (name, width, doc) -> (lo + width, { name; lo; width; doc } :: acc)) (lo, []) l))

(* Every field of a shape: head, common body fields (from the body's top
   down) and the op's or kind's fields (from bit 0 up). *)
let layout p shape =
  pack_down word_bits (head_spec p) @ pack_down (body_bits p) (common_spec p shape) @ pack_up 0 (specific_spec p shape)

let field p shape name =
  match List.find_opt (fun f -> f.name = name) (layout p shape) with
  | Some f -> f
  | None -> err "%s has no field %s" (shape_name shape) name

(* Fields that overlap, leave the word or share a name: the problems. *)
let overlaps p shape =
  let l = layout p shape in
  let outside = List.filter_map (fun f -> if f.lo < 0 || f.lo + f.width > word_bits || f.width < 1 then Some (f.name ^ " outside the word") else None) l in
  let names = List.map (fun f -> f.name) l in
  let twice = List.filter (fun n -> List.length (List.filter (( = ) n) names) > 1) (List.sort_uniq compare names) in
  let outside = outside @ List.map (fun n -> n ^ " named twice") twice in
  let rec pairs = function
    | [] -> []
    | f :: rest ->
        List.filter_map
          (fun g -> if f.lo < g.lo + g.width && g.lo < f.lo + f.width then Some (Printf.sprintf "%s overlaps %s" f.name g.name) else None)
          rest
        @ pairs rest
  in
  List.map (fun s -> shape_name shape ^ ": " ^ s) (outside @ pairs l)

let check_params p =
  if p.rf_words < 1 || p.rf_words > (1 lsl p.reg_bits) - specials then
    err "rf_words %d: 1 .. %d with %d-bit registers" p.rf_words ((1 lsl p.reg_bits) - specials) p.reg_bits;
  if p.flags < 1 || p.flags > top p then err "flags %d: 1 .. %d" p.flags (top p);
  if p.pc_bits < 8 then err "pc_bits %d: at least 8 (FAIL's error index)" p.pc_bits;
  if p.on_entries < 1 then err "on_entries %d: at least 1" p.on_entries;
  List.iter (fun c -> if c < 1 then err "a count of %d in params" c) [ p.pins; p.lines; p.slots; p.stables; p.channels; p.contexts; p.transactions; p.queue ];
  match List.concat_map (overlaps p) all_shapes with [] -> () | problems -> err "layout: %s" (String.concat "; " problems)

let shape_of = function
  | Run { op; _ } -> Run_op (op_code op)
  | Imm { op; _ } -> Imm_op (iop_code op)
  | Timed _ -> Timed_word
  | Item i -> Item_kind (kind_code i.payload)

(* ------------------------------------------------------------------ *)
(* Encode                                                              *)
(* ------------------------------------------------------------------ *)

let b2i b = if b then 1 else 0
let w4 what w = if w < 1 || w > 16 then err "%s: width %d, 1..16" what w else w land 15

let msel_value p = function
  | By s -> source_index p s
  | Pr_ge k ->
      if k < 0 || k >= 1 lsl src_bits p then err "Pr_ge %d" k;
      (1 lsl src_bits p) lor k

let msel_of p v = if (v lsr src_bits p) land 1 = 1 then Pr_ge (v land ((1 lsl src_bits p) - 1)) else By (source_of_index p v)

let loc_values p = function Reg r -> (reg_index p r, 0) | Flg f -> (flag_index p (Some f), 1)
let amount_values p = function N n -> (top p, n) | In Zero -> err "a count in ZERO: use N 0" | In r -> (reg_index p r, 0)

let head_values p h =
  if h.am < 0 || h.am >= 1 lsl p.on_entries then err "am %d: %d entries" h.am p.on_entries;
  [ ("nx", code nx_codes h.nx); ("t", h.t); ("am", h.am); ("ai", b2i h.ai) ]

let op_values p op =
  let r = reg_index p in
  match op with
  | Nop -> []
  | Add { d; a; b; w; cin; inv_a; inv_b } ->
      [ ("d", r d); ("a", r a); ("b", r b); ("w", w4 "add" w); ("cin", code cin_codes cin); ("inv_a", b2i inv_a); ("inv_b", b2i inv_b) ]
  | Logic { d; a; b; w; lut } -> [ ("d", r d); ("a", r a); ("b", r b); ("w", w4 "logic" w); ("lut", lut) ]
  | Cmp { f; a; b; kind; chain } -> [ ("f", flag_index p (Some f)); ("a", r a); ("b", r b); ("kind", code cmp_codes kind); ("chain", b2i chain) ]
  | Fsh { d; a; b; w; k; accum } -> [ ("d", r d); ("a", r a); ("b", r b); ("w", w4 "fsh" w); ("k", k); ("accum", b2i accum) ]
  | Fshp { d; a; b; w; left; byb } -> [ ("d", r d); ("a", r a); ("b", r b); ("w", w4 "fshp" w); ("left", b2i left); ("byb", b2i byb) ]
  | Mux { d; a; b; sel } -> [ ("d", r d); ("a", r a); ("b", r b); ("sel", msel_value p sel) ]
  | Bset { d; a; k; c } -> [ ("d", r d); ("a", r a); ("k", k); ("v", cond_value p c) ]
  | Btst { f; a; k } -> [ ("f", flag_index p (Some f)); ("a", r a); ("k", k) ]
  | Sel { d; a; b } -> [ ("d", r d); ("a", r a); ("b", r b) ]
  | Fop { f; x; y; lut } -> [ ("f", flag_index p (Some f)); ("x", source_index p x); ("y", source_index p y); ("lut", lut) ]
  | Pop { d; ch; j; last; wait; k; w } ->
      let d, fl = loc_values p d in
      [ ("d", d); ("fl", fl); ("ch", ch); ("j", j); ("last", b2i last); ("wait", b2i wait); ("k", k); ("w", w4 "pop" w) ]
  | Push { a; ch; j; last } ->
      let a, fl = loc_values p a in
      [ ("a", a); ("fl", fl); ("ch", ch); ("j", j); ("last", b2i last) ]
  | Thr { a; ch } -> [ ("a", r a); ("ch", ch) ]
  | Sld { a; b; i } -> [ ("a", r a); ("b", r b); ("i", i) ]
  | Drv { pin; level } -> [ ("pin", pin); ("level", code level_codes level) ]

let iop_values p op =
  let r = reg_index p in
  match op with
  | Iadd { d; a; imm; w; cin; inv_a; inv_b } ->
      [ ("d", r d); ("a", r a); ("imm", imm); ("w", w4 "add" w); ("cin", code cin_codes cin); ("inv_a", b2i inv_a); ("inv_b", b2i inv_b) ]
  | Ilogic { d; a; imm; w; lut } -> [ ("d", r d); ("a", r a); ("imm", imm); ("w", w4 "logic" w); ("lut", lut) ]
  | Icmp { f; a; imm; kind; chain } -> [ ("f", flag_index p (Some f)); ("a", r a); ("imm", imm); ("kind", code cmp_codes kind); ("chain", b2i chain) ]
  | Imux { d; a; imm; sel } -> [ ("d", r d); ("a", r a); ("imm", imm); ("sel", msel_value p sel) ]
  | Isel { d; a; imm } -> [ ("d", r d); ("a", r a); ("imm", imm) ]
  | Ipush { imm; ch; j; last } -> [ ("pad", 0); ("imm", imm); ("ch", ch); ("j", j); ("last", b2i last) ]

let timed_values p { c; len; elapsed; cont } =
  let ts, to_ =
    match len with
    | Cycles n -> (0, n)
    | From { r; two; floor } ->
        let rb = p.reg_bits in
        if floor < 0 || floor >= 1 lsl (24 - rb - 1) then err "TIMED floor %d: %d bits" floor (24 - rb - 1);
        (1, reg_index p r lor (b2i two lsl rb) lor (floor lsl (rb + 1)))
  in
  let e, ew =
    match elapsed with
    | None -> (top p, 0)
    | Some (Elv 0, w) ->
        if w < 17 || w > 32 then err "~elapsed into ELV: width %d, 17..32" w;
        (reg_index p (Elv 0), w - 17)
    | Some ((R _ as r), w) ->
        if w < 1 || w > 16 then err "~elapsed into a register: width %d, 1..16" w;
        (reg_index p r, w - 1)
    | Some _ -> err "~elapsed: an RF word or Elv 0"
  in
  [ ("c", cond_value p c); ("ts", ts); ("to", to_); ("e", e); ("ew", ew); ("cont", b2i cont) ]

let item_values p { rc; rx; hs; st; payload } =
  let common = [ ("kind", kind_code payload); ("rc", rc); ("rx", b2i rx); ("hs", b2i hs); ("st", code start_codes st) ] in
  let flag_opt = flag_index p in
  let specific =
    match payload with
    | Data { src; len; count; into } ->
        let r, fl = loc_values p src in
        let into =
          match into, src with
          | None, _ -> top p
          | Some (Flg f), Flg _ -> flag_index p (Some f)
          | Some (Reg x), Reg _ -> reg_index p x
          | Some _, _ -> err "DATA ~into: a flag for a flag, a register for a register"
        in
        if fl = 1 && len <> 1 then err "DATA of a flag: 1 bit, not %d" len;
        let x, ct = match count with All -> (top p, 0) | Upto Zero -> err "DATA count in ZERO" | Upto x -> (reg_index p x, 0) | Rest -> (top p, 1) in
        [ ("r", r); ("fl", fl); ("len", len); ("x", x); ("ct", ct); ("into", into) ]
    | Const { value; len; reps; expect } ->
        if len < 1 || len > 16 then err "CONST: %d bits, 1..16" len;
        if reps < 1 || reps > 256 then err "CONST: %d repeats, 1..256" reps;
        [ ("value", value); ("len", len - 1); ("reps", reps - 1); ("expect", b2i expect) ]
    | Skip n ->
        let x, n = amount_values p n in
        [ ("x", x); ("n", n) ]
    | Stream { ch; has_else; words; into } ->
        let x, n = amount_values p words in
        [ ("ch", ch); ("else", b2i has_else); ("x", x); ("n", n); ("into_en", b2i (into <> None)); ("into", Option.value into ~default:0) ]
    | Until { ch; has_else; until; count_to; ok } ->
        [ ("ch", ch); ("else", b2i has_else); ("until", cond_value p until); ("count", reg_index p count_to); ("ok", flag_opt ok) ]
    | Check { parity; ok } -> [ ("par", b2i parity); ("ok", flag_opt ok) ]
    | Hunt { pattern; len; within } ->
        if len < 1 || len > 16 then err "HUNT: %d bits, 1..16" len;
        let x = match within with None -> top p | Some Zero -> err "HUNT within ZERO: use None" | Some r -> reg_index p r in
        [ ("pattern", pattern); ("len", len - 1); ("x", x) ]
  in
  common @ specific

let body_values p = function
  | Run { c; dl; inf; op } -> [ ("op", op_code op); ("c", cond_value p c); ("dl", dl); ("inf", b2i inf) ] @ op_values p op
  | Imm { dl; inf; op } -> [ ("op", iop_code op); ("dl", dl); ("inf", b2i inf) ] @ iop_values p op
  | Timed t -> timed_values p t
  | Item i -> item_values p i

let leaf_else = function
  | Item { payload = Const { expect = true; _ } | Stream { has_else = true; _ } | Until { has_else = true; _ } | Hunt { within = Some _; _ }; _ }
    ->
      true
  | _ -> false

(* What NX each format allows (section 2). *)
let check_nx w =
  let ok =
    match w.body, w.head.nx with
    | Run _, _ -> true
    | Imm _, nx -> nx <> Br
    | Timed _, (Seq | Next | Jmp | Ret) -> true
    | Item _, (Seq | Next | Ret) -> true
    | Item _, (Jmp | Call) -> not (leaf_else w.body)
    | _ -> false
  in
  if not ok then err "NX %d not allowed on this word" (code nx_codes w.head.nx)

let u_of = function Run _ -> u_run | Imm _ -> u_imm | Timed _ -> u_timed | Item _ -> u_item

let encode p w =
  check_nx w;
  let shape = shape_of w.body in
  let values = (("u", u_of w.body) :: head_values p w.head) @ body_values p w.body in
  let l = layout p shape in
  if List.length values <> List.length l then err "%s: %d values for %d fields" (shape_name shape) (List.length values) (List.length l);
  List.fold_left
    (fun acc f ->
      let v = match List.assoc_opt f.name values with Some v -> v | None -> err "%s: no value for %s" (shape_name shape) f.name in
      if v < 0 || v >= 1 lsl f.width then err "%s: %s = %d does not fit %d bits" (shape_name shape) f.name v f.width;
      Int64.logor acc (Int64.shift_left (Int64.of_int v) f.lo))
    0L l

(* ------------------------------------------------------------------ *)
(* Decode                                                              *)
(* ------------------------------------------------------------------ *)

let slice x lo width = Int64.to_int (Int64.logand (Int64.shift_right_logical x lo) (Int64.sub (Int64.shift_left 1L width) 1L))
let read x f = slice x f.lo f.width
let width16 w = if w = 0 then 16 else w

let decode p x =
  let head = pack_down word_bits (head_spec p) in
  let hget name = read x (List.find (fun f -> f.name = name) head) in
  let u = hget "u" in
  let shape_probe = match u with 0 -> Run_op 0 | 1 -> Imm_op 1 | 2 -> Timed_word | _ -> Item_kind 0 in
  let selector = List.find_opt (fun f -> f.name = "op" || f.name = "kind") (pack_down (body_bits p) (common_spec p shape_probe)) in
  let sel = Option.fold ~none:0 ~some:(read x) selector in
  let shape =
    match u with
    | 0 -> Run_op sel
    | 1 -> if List.mem sel imm_ops then Imm_op sel else err "IMM op %d" sel
    | 2 -> Timed_word
    | _ -> if sel < Array.length kind_names then Item_kind sel else err "item kind %d" sel
  in
  let l = layout p shape in
  let get name = read x (List.find (fun f -> f.name = name) l) in
  let reg name = reg_of_index p (get name) in
  let bool name = get name = 1 in
  let flag name = Option.get (flag_of_index p (get name)) in
  let head = { nx = of_code "nx" nx_codes (get "nx"); t = get "t"; am = get "am"; ai = bool "ai" } in
  let loc name = if bool "fl" then Flg (flag name) else Reg (reg name) in
  let amount () = if get "x" = top p then N (get "n") else In (reg "x") in
  let body =
    match shape with
    | Run_op o ->
        let d () = reg "d" and a () = reg "a" and b () = reg "b" and w () = width16 (get "w") in
        let op =
          match o with
          | 0 -> Nop
          | 1 ->
              Add { d = d (); a = a (); b = b (); w = w (); cin = of_code "cin" cin_codes (get "cin"); inv_a = bool "inv_a"; inv_b = bool "inv_b" }
          | 2 -> Logic { d = d (); a = a (); b = b (); w = w (); lut = get "lut" }
          | 3 -> Cmp { f = flag "f"; a = a (); b = b (); kind = of_code "cmp" cmp_codes (get "kind"); chain = bool "chain" }
          | 4 -> Fsh { d = d (); a = a (); b = b (); w = w (); k = get "k"; accum = bool "accum" }
          | 5 -> Fshp { d = d (); a = a (); b = b (); w = w (); left = bool "left"; byb = bool "byb" }
          | 6 -> Mux { d = d (); a = a (); b = b (); sel = msel_of p (get "sel") }
          | 7 -> Bset { d = d (); a = a (); k = get "k"; c = cond_of_value p (get "v") }
          | 8 -> Btst { f = flag "f"; a = a (); k = get "k" }
          | 9 -> Sel { d = d (); a = a (); b = b () }
          | 10 -> Fop { f = flag "f"; x = source_of_index p (get "x"); y = source_of_index p (get "y"); lut = get "lut" }
          | 11 -> Pop { d = loc "d"; ch = get "ch"; j = get "j"; last = bool "last"; wait = bool "wait"; k = get "k"; w = w () }
          | 12 -> Push { a = loc "a"; ch = get "ch"; j = get "j"; last = bool "last" }
          | 13 -> Thr { a = a (); ch = get "ch" }
          | 14 -> Sld { a = a (); b = b (); i = get "i" }
          | _ -> Drv { pin = get "pin"; level = of_code "level" level_codes (get "level") }
        in
        Run { c = cond_of_value p (get "c"); dl = get "dl"; inf = bool "inf"; op }
    | Imm_op o ->
        let d () = reg "d" and a () = reg "a" and imm = get "imm" in
        let w () = width16 (get "w") in
        let op =
          match o with
          | 1 -> Iadd { d = d (); a = a (); imm; w = w (); cin = of_code "cin" cin_codes (get "cin"); inv_a = bool "inv_a"; inv_b = bool "inv_b" }
          | 2 -> Ilogic { d = d (); a = a (); imm; w = w (); lut = get "lut" }
          | 3 -> Icmp { f = flag "f"; a = a (); imm; kind = of_code "cmp" cmp_codes (get "kind"); chain = bool "chain" }
          | 6 -> Imux { d = d (); a = a (); imm; sel = msel_of p (get "sel") }
          | 9 -> Isel { d = d (); a = a (); imm }
          | _ ->
              if get "pad" <> 0 then err "IMM push: pad not 0";
              Ipush { imm; ch = get "ch"; j = get "j"; last = bool "last" }
        in
        Imm { dl = get "dl"; inf = bool "inf"; op }
    | Timed_word ->
        let rb = p.reg_bits in
        let v = get "to" in
        let len =
          if bool "ts" then From { r = reg_of_index p (v land ((1 lsl rb) - 1)); two = (v lsr rb) land 1 = 1; floor = v lsr (rb + 1) }
          else Cycles v
        in
        let elapsed =
          match reg "e" with
          | Zero -> None
          | Elv 0 -> Some (Elv 0, get "ew" + 17)
          | R _ as r -> Some (r, get "ew" + 1)
          | _ -> err "TIMED elapsed into register %d: an RF word or ELV0" (get "e")
        in
        Timed { c = cond_of_value p (get "c"); len; elapsed; cont = bool "cont" }
    | Item_kind k ->
        let ok () = flag_of_index p (get "ok") in
        let payload =
          match k with
          | 0 ->
              let fl = bool "fl" in
              let into = if get "into" = top p then None else if fl then Some (Flg (flag "into")) else Some (Reg (reg "into")) in
              let count = if bool "ct" then Rest else if get "x" = top p then All else Upto (reg "x") in
              Data { src = loc "r"; len = get "len"; count; into }
          | 1 -> Const { value = get "value"; len = get "len" + 1; reps = get "reps" + 1; expect = bool "expect" }
          | 2 -> Skip (amount ())
          | 3 -> Stream { ch = get "ch"; has_else = bool "else"; words = amount (); into = (if bool "into_en" then Some (get "into") else None) }
          | 4 -> Until { ch = get "ch"; has_else = bool "else"; until = cond_of_value p (get "until"); count_to = reg "count"; ok = ok () }
          | 5 -> Check { parity = bool "par"; ok = ok () }
          | _ -> Hunt { pattern = get "pattern"; len = get "len" + 1; within = (if get "x" = top p then None else Some (reg "x")) }
        in
        Item { rc = get "rc"; rx = bool "rx"; hs = bool "hs"; st = of_code "st" start_codes (get "st"); payload }
  in
  let w = { head; body } in
  check_nx w;
  w

(* ------------------------------------------------------------------ *)
(* Printing                                                            *)
(* ------------------------------------------------------------------ *)

let sp = Printf.sprintf

let show_reg = function
  | R i -> sp "r%d" i
  | Zero -> "zero"
  | Pr -> "pr"
  | Elv i -> sp "elv%d" i
  | Crcv i -> sp "crcv%d" i

let show_src = function
  | Flag i -> sp "f%d" i
  | Level i -> sp "pin%d" i
  | Rises i -> sp "rises%d" i
  | Falls i -> sp "falls%d" i
  | Slot i -> sp "slot%d" i
  | Stable i -> sp "stable%d" i
  | Has i -> sp "has%d" i
  | Has_thr i -> sp "has_thr%d" i
  | False -> "false"
  | True -> "true"

let show_cond c = (if c.inv then "~" else "") ^ show_src c.src
let show_loc = function Reg r -> show_reg r | Flg f -> sp "f%d" f
let show_msel = function By s -> show_src s | Pr_ge k -> sp "pr>=%d" k
let name table x = List.assoc x table
let nx_name = name [ (Seq, "seq"); (Next, "next"); (Jmp, "jmp"); (Br, "br"); (Call, "call"); (Ret, "ret"); (Done, "done"); (Fail, "fail") ]
let cin_name = name [ (C0, "0"); (C1, "1"); (Cy, "cy") ]
let cmp_name = name [ (Eq, "eq"); (Ne, "ne"); (Lt, "lt"); (Ge, "ge"); (Gt, "gt"); (Le, "le") ]
let level_name = name [ (Low, "low"); (High, "high"); (Released, "released") ]
let show_amount = function N n -> string_of_int n | In r -> show_reg r
let show_opt f = function None -> "-" | Some x -> f x
let flagname f = sp "f%d" f

let show_op = function
  | Nop -> "nop"
  | Add { d; a; b; w; cin; inv_a; inv_b } ->
      sp "add %s := %s%s + %s%s + %s /%d" (show_reg d) (if inv_a then "~" else "") (show_reg a) (if inv_b then "~" else "") (show_reg b) (cin_name cin) w
  | Logic { d; a; b; w; lut } -> sp "logic %s := lut%x(%s, %s) /%d" (show_reg d) lut (show_reg a) (show_reg b) w
  | Cmp { f; a; b; kind; chain } -> sp "cmp f%d := %s %s %s%s" f (show_reg a) (cmp_name kind) (show_reg b) (if chain then " chain" else "")
  | Fsh { d; a; b; w; k; accum } -> sp "fsh %s := %s(%s:%s) >> %d /%d" (show_reg d) (if accum then "acc | " else "") (show_reg b) (show_reg a) k w
  | Fshp { d; a; b; w; left; byb } ->
      sp "fshp %s := %s %s %s by %s /%d" (show_reg d) (show_reg a) (show_reg b) (if left then "<<" else ">>") (if byb then "b" else "pr") w
  | Mux { d; a; b; sel } -> sp "mux %s := %s ? %s : %s" (show_reg d) (show_msel sel) (show_reg a) (show_reg b)
  | Bset { d; a; k; c } -> sp "bset %s := %s[%d] <- %s" (show_reg d) (show_reg a) k (show_cond c)
  | Btst { f; a; k } -> sp "btst f%d := %s[%d]" f (show_reg a) k
  | Sel { d; a; b } -> sp "sel pr := %s; %s := %s" (show_reg a) (show_reg d) (show_reg b)
  | Fop { f; x; y; lut } -> sp "fop f%d := lut%02x(%s, %s, c)" f lut (show_src x) (show_src y)
  | Pop { d; ch; j; last; wait; k; w } ->
      sp "pop %s := ch%d[%d] >> %d /%d%s%s" (show_loc d) ch j k w (if wait then " wait" else "") (if last then " last" else "")
  | Push { a; ch; j; last } -> sp "push ch%d[%d] := %s%s" ch j (show_loc a) (if last then " last" else "")
  | Thr { a; ch } -> sp "thr ch%d := %s" ch (show_reg a)
  | Sld { a; b; i } -> sp "sld stable%d := %s:%s" i (show_reg b) (show_reg a)
  | Drv { pin; level } -> sp "drv pin%d %s" pin (level_name level)

let show_iop = function
  | Iadd { d; a; imm; w; cin; inv_a; inv_b } ->
      sp "add %s := %s%s + %s0x%x + %s /%d" (show_reg d) (if inv_a then "~" else "") (show_reg a) (if inv_b then "~" else "") imm (cin_name cin) w
  | Ilogic { d; a; imm; w; lut } -> sp "logic %s := lut%x(%s, 0x%x) /%d" (show_reg d) lut (show_reg a) imm w
  | Icmp { f; a; imm; kind; chain } -> sp "cmp f%d := %s %s 0x%x%s" f (show_reg a) (cmp_name kind) imm (if chain then " chain" else "")
  | Imux { d; a; imm; sel } -> sp "mux %s := %s ? 0x%x : %s" (show_reg d) (show_msel sel) imm (show_reg a)
  | Isel { d; a; imm } -> sp "sel pr := %s; %s := 0x%x" (show_reg a) (show_reg d) imm
  | Ipush { imm; ch; j; last } -> sp "push ch%d[%d] := 0x%x%s" ch j imm (if last then " last" else "")

let show_payload = function
  | Data { src; len; count; into } ->
      sp "data %s /%d%s%s" (show_loc src) len
        (match count with All -> "" | Upto r -> " upto " ^ show_reg r | Rest -> " rest")
        (match into with None -> "" | Some l -> " into " ^ show_loc l)
  | Const { value; len; reps; expect } -> sp "%s 0x%x /%d x%d" (if expect then "expect" else "reserved") value len reps
  | Skip n -> "skip " ^ show_amount n
  | Stream { ch; has_else; words; into } ->
      sp "stream ch%d words %s%s%s" ch (show_amount words) (if has_else then " else" else "") (match into with None -> "" | Some c -> sp " into ch%d" c)
  | Until { ch; has_else; until; count_to; ok } ->
      sp "until ch%d %s count %s ok %s%s" ch (show_cond until) (show_reg count_to) (show_opt flagname ok) (if has_else then " else" else "")
  | Check { parity; ok } -> sp "check %s ok %s" (if parity then "parity" else "crc") (show_opt flagname ok)
  | Hunt { pattern; len; within } -> sp "hunt 0x%x /%d within %s" pattern len (show_opt show_reg within)

let show_body = function
  | Run { c; dl; inf; op } -> sp "RUN %s | c %s dl %d%s" (show_op op) (show_cond c) dl (if inf then " inf" else "")
  | Imm { dl; inf; op } -> sp "IMM %s | dl %d%s" (show_iop op) dl (if inf then " inf" else "")
  | Timed { c; len; elapsed; cont } ->
      sp "TIMED %s %s%s%s" (show_cond c)
        (match len with Cycles n -> sp "len %d" n | From { r; two; floor } -> sp "len %s%s floor %d" (show_reg r) (if two then ":+1" else "") floor)
        (match elapsed with None -> "" | Some (r, w) -> sp " elapsed %s/%d" (show_reg r) w)
        (if cont then " cont" else "")
  | Item { rc; rx; hs; st; payload } ->
      sp "ITEM %s | rc %d%s%s%s" (show_payload payload) rc (if rx then " rx" else "") (if hs then " hs" else "")
        (match st with None -> "" | Some Send -> " send" | Some Receive -> " receive")

let show w = sp "%s | %s t %d am %x%s" (show_body w.body) (nx_name w.head.nx) w.head.t w.head.am (if w.head.ai then " ai" else "")
