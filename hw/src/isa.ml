(* The engine instruction set: ISA A, 64-bit horizontal words.

   One module for the RTL and the microcode compiler. Plain OCaml (no
   Hardcaml): the RTL takes field positions from [layout] and [field], the
   compiler builds [word]s and [encode]s them. Both come from one [params]
   record, made by [of_class] from an engine class ([full], [std], [mid],
   [tiny]: the numbers of dsl/src/chip.ml); [default] is STD.

   This comment is the engine's specification: the RTL is built to it and
   the compiler is checked against it. "The DSL" is dsl/src/proto.mli. It
   defines bit timing (Lines, Timings, Pin time) and every cost; this spec
   defines the words, sequencer, condition unit, ALU, what the bit unit
   does with items, and the configuration. Where the DSL is silent, the
   rule here is the reading chosen, marked (chosen). Field positions of
   every class are printed by hw/test/test_isa.ml.

   =====================================================================
   1. Terms and state
   =====================================================================
   A cycle is one 60 MHz clock. The program store is a synchronous SRAM.
   | Term    | Meaning                                                      |
   |---------|--------------------------------------------------------------|
   | issue   | word w issues in cycle t: it is current from t (its address  |
   |         | was chosen in t-1). The next PC is chosen in a word's last   |
   |         | cycle: a jump, branch, call, return or vector costs no cycle.|
   | stall   | current, not acting (section 3)                              |
   | r       | a bit's read as the engine has it: the cycle it is seen (our |
   |         | own edge times it and this side reads it: the edge's issue + |
   |         | 3); a sent bit nobody here reads: its read point's issue     |
   | D       | a bit's due cycle: its change if ours, its read if theirs; on|
   |         | a line we clock, its first edge                              |
   | seen    | a pin: its synchronised level (DSL: Time); a register or     |
   |         | flag: from the cycle after its write; a channel: its status  |
   |         | as shown in the cycle (channel.ml, fifo.ml outputs)          |
   Retirement: every other rule refers to this table.
   | Point     | Cycle                                                       |
   |-----------|-------------------------------------------------------------|
   | reached   | a word's first cycle current with S1 (section 3) met        |
   | acts      | its first cycle not stalled: RUN/IMM execute, TIMED starts, |
   |           | an ITEM enters the queue (items of a frame enter ahead of   |
   |           | their bits; a cut, an event or an until end drops them)     |
   | MID       | AS = ARM[MID] from the reached cycle on (in it: from the    |
   |           | word, so a watch starting there sees it; registered after); |
   |           | BF updates with it                                          |
   | S         | a timed step's first acting cycle (a START's act, fresh or  |
   |           | continuing)                                                 |
   | E         | a transfer: r of its last bit; an event: the read that set  |
   |           | it off; an until end: the cycle it acts; an underrun: the   |
   |           | read before the word; no bits: S. TIMED: the cycle C acts,  |
   |           | or its timeout. A cut: the cut cycle                        |
   | R         | a transfer retires: its last item completed and its last INF|
   |           | word done (trailing work: E+1 .. R, costed in the run after;|
   |           | none: R = E). Other timed steps: R = E                      |
   | commit    | takes commit at R, unless cut by then, ended by an event or |
   |           | lost arbitration (those rewind)                             |
   | PD        | commits at a timed step's S, as a cut's target acts         |
   | release   | section 5; S2 (section 3) ends in its cycle                 |
   | EC        | := 1 at E+1 of every timed step (cut or not) and in X0      |
   | domain    | timed: from a timed step's first word's first cycle current |
   |           | (S1, S2 included) to its R; else run                        |
   | State | Width             | Meaning                                       |
   |-------|-------------------|-----------------------------------------------|
   | PC,LR | pc_bits           | program counter; link register (one level)    |
   | AS,BF | on_entries each   | armed ~on entries; their before bits (sec. 4) |
   | RF    | rf_words x 16     | params, results, multi-bit vars, 2 temps; read|
   |       | + 1 zero tag each | port A (a window: reg[A] and reg[A+1]), B;    |
   |       |                   | write port W (a word, or an even pair:        |
   |       |                   | ~elapsed); a tagged word reads 0 until written|
   | FL    | flags             | 1-bit vars, params, results, 2 temps (flops;  |
   |       |                   | the ALU, two bit-unit ports and the host write|
   |       |                   | distinct flags in a cycle; two bit-unit writes|
   |       |                   | to one flag write one value)                  |
   | ZERO  | 16                | reads 0, writes dropped; "none" in fields     |
   | PR    | 16                | MUX's PR >= k selector; holds until written   |
   | ACC   | 16                | the D value of the last word with a 16-bit    |
   |       |                   | result                                        |
   | CY,CS | 1, 1              | ADD carry; CMP chain state                    |
   | CP    | copies x 16       | copies of RF words: run-time line lengths,    |
   |       |                   | stable lengths, thresholds (section 4, 6)     |
   | PD    | pins x (lvl, v)   | pending drives of the run                     |
   | UD    | 1 + cond_bits +   | until descriptor: valid, UNTIL, COUNT, CW, OK,|
   |       | reg_bits + 4 +    | T (an UNTIL header loads it, sec. 6)          |
   |       | flag_bits+pc_bits |                                               |
   | AV    | channels          | a word available, latched at each read (sec 6)|
   | EC    | elapsed_bits      | cycles since the last timed step's E          |
   | ST    | timer_bits        | step timer: 1 at a timed step's S, +1 a cycle |
   A register write masks its result to W bits (W = 0, or a word with no W
   field: 16), zero-extended. ACC, CY and CS are read only by the word
   right after the one that set them; none is carried across steps. Every
   value of several words lives in ascending registers, low word first; a
   pair's low word is even. Register indices that name nothing read 0.
   CP[i] loads RF[SRC] when its copy entry is written, then follows every
   write to that RF word (ALU, bit unit, host; each word of a pair; a zero
   tag), seen from the cycle after.

   =====================================================================
   2. Words
   =====================================================================
   Head (top bits, every word):
   | Field | Bits     | Meaning                                            |
   |-------|----------|----------------------------------------------------|
   | U     | 2        | format: 0 RUN, 1 IMM, 2 TIMED, 3 ITEM              |
   | NX    | 3        | next (below)                                       |
   | T     | pc_bits  | target; FAIL's error index is T[7:0]               |
   | MID   | mid_bits | armed set: 0 keep, k: set table entry k (1 ..      |
   |       |          | on_sets)                                           |
   | NX   | RUN / IMM              | TIMED: cond / timeout | ITEM: next / leaf event |
   |------|------------------------|-----------------------|-------------------------|
   | SEQ  | PC+1, the step goes on | PC+1 / T              | PC+1 / T                |
   | NEXT | PC+1, the step ends    | -                     | (UNTIL header only)     |
   | JMP  | T                      | T / T                 | T / - (no leaf event)   |
   | BR   | C ? T : PC+1 (RUN)     | T / PC+1              | T / PC+1 (leaf only)    |
   | CALL | T, LR := PC+1          | T, LR := PC+1 (both)  | T, LR := PC+1 / -       |
   | RET  | LR                     | LR / LR               | LR / T                  |
   | DONE | the end (section 7)    | -                     | -                       |
   | FAIL | the end, error T[7:0]  | -                     | -                       |
   A RUN/IMM word's NX other than SEQ ends its step. A TIMED word (with its
   CONT words) is one step and an ITEM is part of one; their NX only picks
   successors. An ITEM's "next" is the word fetched after it; a leaf event
   (section 6) vectors to the other column. An UNTIL header (HD = 1) takes
   NEXT: PC+1, its T goes into UD, the step ends. MID <> 0 only on a step's
   first word: a RUN/IMM with INF = 0, a TIMED but a CONT one, a START, an
   UNTIL header.
   | U     | Common fields        | Then                                     |
   |-------|----------------------|------------------------------------------|
   | RUN   | OP, C, DL, INF       | OP's fields (B a register)               |
   | IMM   | OP, DL, INF          | OP's fields (imm16 for B)                |
   | TIMED | -                    | C, TS, TO, E, EW, CONT                   |
   | ITEM  | KIND, RC, RX, HS, ST | KIND's fields                            |
   C and every condition field: INV:1 + SRC (section 4). DL: the word lasts
   1 + DL cycles. INF = 1: frame work (inside a transfer); 0: a run word.

   =====================================================================
   3. Sequencer
   =====================================================================
   A RUN or IMM word executes its op as it acts (the result is written at
   that cycle's end) and lasts 1 + DL cycles; nothing happens in the DL
   cycles. NX acts in its last cycle; BR samples C there, so a BR on a flag
   the same word writes needs DL >= 1. An ITEM that does not stall takes 1
   cycle. A pure end word (RUN, OP = NOP, DL = 0, INF = 0, NX = DONE/FAIL)
   takes no cycle: the end is the cycle it acts in.
   | Stall | Word                                | Until; then                    |
   |-------|-------------------------------------|--------------------------------|
   | S1    | RUN/IMM with INF = 0, TIMED, every  | the active transfer's R; acts  |
   |       | START, an UNTIL header, a pure end  | at R+1 at the earliest         |
   |       | word                                |                                |
   | S2    | the first word of a timed step      | the bit unit's release (sec.   |
   |       | (TIMED, a fresh START, a POP found  | 5), drives pending or not      |
   |       | a timed step) or of the end         |                                |
   | S3    | ITEM                                | the queue has room             |
   | S4    | the word after an ITEM with HS = 1  | that item completes (cycle r); |
   |       |                                     | acts at r+1                    |
   | S5    | POP with WAIT = 1 finding no word   | section 5                      |
   An UNTIL header lasts 1 cycle. In each cycle the first that applies
   wins (DSL: In one cycle); the rows below it do not happen in that cycle:
   | # | What                                             | Next               |
   |---|--------------------------------------------------|--------------------|
   | 1 | host stop pending, cuttable                      | the end (stopped)  |
   | 2 | ~on pending, cuttable                            | the target of the  |
   |   |                                                  | first pending entry|
   | 3 | the step's own end: an until end, a bit-unit     | UD's T; the vector;|
   |   | event, the transfer's end; TIMED's condition     | the S1 word; by NX |
   | 4 | TIMED timeout                                    | by NX              |
   Cuttable: in the timed domain (section 1) at once; in a run, in the last
   cycle of a word whose NX is not SEQ (an UNTIL header's NEXT too): that
   word's op happens, only its next PC changes. A stop or ~on that acts in
   cycle t (section 4) stays pending until then; the first pending in the
   ~on table's order wins (chosen). A cut in t: t is the step's last cycle;
   in the timed domain nothing the bit unit would do in t happens (a read,
   push, take, word or flag write, CRC step), an INF word's op in t does
   (it writes temps only), and no ~elapsed is stored; the target issues at
   t+1 and PD commits as it acts (no S1, S2); the bit unit drops its queue
   and UD, rewinds its takes, releases tx and our clock at t+1 (a target's
   fresh START on the line at t+1: its first bit wins); no grid continues;
   other pending ~ons drop.

   =====================================================================
   4. Conditions and ~on
   =====================================================================
   | SRC group | Count    | Value in cycle t                                  |
   |-----------|----------|---------------------------------------------------|
   | flag      | flags    | FL[i] as seen                                     |
   | level     | pins     | the pin's level as seen                           |
   | rises     | pins     | level seen 1 in t, 0 in t-1 (reset: no edge)      |
   | falls     | pins     | level seen 0 in t, 1 in t-1                       |
   | slot      | slots    | LUT16 of its 4 inputs in t                        |
   | stable    | stables  | cnt(t) >= max(L, 1), L = CP (SR enabled) or SL0:  |
   |           |          | cnt(t) = 0 if its input is 0 in t, 1 if a flag of |
   |           |          | its input (or of its slot's or stable's) was      |
   |           |          | written at t-1's end, else cnt(t-1)+1 (saturating;|
   |           |          | 0 at reset)                                       |
   | has       | channels | from_host: level >= 1 (whole words not removed: a |
   |           |          | word an uncommitted stream took counts); to_host: |
   |           |          | room >= 1                                         |
   | has_thr   | channels | likewise, L words: L = CP (TR enabled) or THR0    |
   | false     | 1        | 0                                                 |
   | true      | 1        | 1                                                 |
   Inputs: a slot's are sources but slots, and no stable >= one its value
   feeds; a stable i's input is a source, a slot, or a stable < i. INV
   complements. Direct uses (BR's C, FOP, BSET V, MUX's C) take the
   condition in their cycle. A watched use (TIMED's C, an ~on entry, UD's
   UNTIL) acts in t if v(t): in the cycle its watch starts (TIMED: S;
   UNTIL: its transfer's S; an entry: the cycle AS[i] goes 1, MID's
   reached cycle) the condition in t, afterwards the condition in t-1. So
   one seen in t acts in t+1, one true at the start acts at once, an edge
   before is lost.
   ~on table (config, on_entries entries: COND, TARGET) in priority order:
   an outer machine's entries first, then each machine's as listed (the
   DSL's nesting is acyclic: a machine is its code). Set table (config,
   entries 1 .. on_sets: ARM). Entry i fires in t if AS[i] & v(t) & ~BF[i];
   BF[i] := AS[i] & v(t). An occurrence acts only if AS[i] still holds in
   its cycle. A fired entry is pending (section 3). The compiler puts MID
   on every step's first word whose armed set differs from the one before
   it in time (a machine's first word; an ~on target; the word after an
   inner machine).

   =====================================================================
   5. Timed steps
   =====================================================================
   TIMED, acting (after S1, S2) at S; a CONT word acts as it issues. END,
   the value of ST in the step's last possible cycle: TS = 0: END = ST at
   entry - 1 + TO (TO = 0: none); TS = 1 (TO = FLOOR:TWO:R): END =
   max(reg[R], FLOOR, ST at entry), reg read as the word acts through A
   (TWO: R even, R+1 the high word, A's window). E = the first cycle from
   the step's S where C acts (section 4); if none, the cycle ST = END: a
   timeout (#3 beats #4 there). C = FALSE: a hold of exactly END cycles.
   ~elapsed (E <> ZERO, w = EW + 1): in cycle E, unless cut, reg[E] :=
   min(EC, 2^w - 1); w > 16: E even, the pair E, E+1 in one W write.
   CONT = 1: the word continues the step of the TIMED word before it,
   entered by that word's timeout (NX = BR): no S1, S2, PD commit, EC or
   ST restart, no watch start; C goes on; the chain's words have one E,
   EW. A chain covers a TO beyond the field, and a FLOOR beyond its bits
   (a TS = 0 word of FLOOR - 1 cycles, then a CONT TS = 1 word, FLOOR 0).
   POP with WAIT, reached at t, is classified once: a whole word seen in
   t: it executes at t (a run word). Else the run ends at t-1 and the POP
   is a timed step: S2; then E = the first cycle from S where "has" acts;
   it executes at E+1.
   Drives: DRV sets PD[PIN] := LEVEL. PD commits (the engine's outputs
   change in that cycle; pin_share puts them on the pin a cycle later) and
   clears (section 1); a commit takes PD as it was before the cycle (a DRV
   acting in it sets the new PD). At the end it is dropped (section 7).
   Release: a transfer that drives tx or our clock in its last bit
   releases them where the bit that would follow begins: tx at its change,
   our clock at its first edge (DSL: End); with the other side's clock and
   no change edge to come (SPI modes 1, 3), as the next timed step that
   does not continue its grid, or the end, reaches S2. Our clock makes a
   bit's first edge only if that bit's item is current; else that cycle is
   the release. Any other transfer releases at its E.
   EC: := 1 (section 1), then +1 a cycle, saturating.

   =====================================================================
   6. Transfers and the bit unit
   =====================================================================
   ST <> 0 makes an ITEM a START (1 send, 2 receive) on the line slot of
   its context RC. Reached (after the transfer before has retired), it
   continues the grid if that slot's grid is live (the last timed step was
   a transfer on it with bits, not cut, and only a run since): its S is the
   cycle it acts, and its first bit the one that would follow. Else it is
   fresh: S2; its S is the cycle it acts. At S: the line slot latches its
   run-time L0, L1 from CP; every region begins anew (CRC start, PAR, STF
   run count 0, CHR OK := 1); won := 1 (send) or 0 (receive) if its
   context has WON.
   Queue: [queue] items (the current one, one queued). An ITEM enters as it
   acts; it is current at once if the queue is empty. When the current one
   completes in t, the next queued is current in t; the room it frees shows
   in t+1 (S3). An item with no bits (count 0) completes as it becomes
   current. tx and our clock change only at a bit's change or edge (issue
   time); the current item then gives the value. The bit unit takes tx at
   its first bit's change and the clock at its first edge (it wins a tie
   with a PD commit, not with a release).
   Bits: an item sends or reads its bits as the DSL says. Its last bit is
   the last its regions add after it before the next item's first bit
   (parity, stop bits, a stuff bit); a chars start bit belongs to the item
   with the character's first data bit, and changes at its place in the
   grid, or as that item becomes current if later (the grid restarts
   there; chosen). An item completes at r of its last bit. HS = 1: the
   next word waits (S4); frame work (INF = 1 words) runs from r+1 while
   the queue is empty.
   A transfer's items run from its START to the item before the next START
   or before a run word; E, R (section 1). This side drives an item iff RX
   = (the transfer is a receive).
   Arbitration (an ARB region): the sender reads back each bit; in the
   region the CRC, stuffing and DATA R take every bit as read. At the
   first 1 sent and 0 read the sender has lost: from that bit on the
   transfer is a receive (no event, won := 0): tx idles but in items with
   RX = 1 (by_receiver, which it drives), our clock runs, and every item
   does as a reader does (the current one from its first bit: its bits
   before the loss read back equal sent), a STREAM pushing to INTO
   (INTO_EN).
   RF: the bit unit uses ports A, B and W only in cycles where no RUN/IMM
   word executes: X on A as an item becomes current (HUNT TWO: X+1 on A's
   window), a sent word on B at its first bit's D; it writes a read word
   at the r of its last data bit (an event at that r or not), COUNT at E;
   at an item's completion, a word it read in part by W, later ones by
   their zero tags. A W write is forwarded to an X read in the same cycle.
   Its flags (DATA of a flag, OK, won, chars OK) take FL's two bit-unit
   ports.
   Streams: AV[ch] := a word available at the cursor, at each read r. A
   sender takes the word at its channel's cursor at the word's first bit's
   D iff AV at the read before (the transfer's first word: shown at S).
   Without it, an underrun: with ELSE a leaf event at that read (E; the
   first word: E = S, no bits), the vector issuing at its r+1 if the
   word's item is current by then (a later word of a STREAM, an item
   queued by r), else as the item becomes current; tx releases at the
   word's first change. Without ELSE: the word goes as 0s, UNF sets, and
   no take. A reader pushes a word (one entry) at its last read r; no room
   shown in r is an overrun: with ELSE a leaf event at r, else the word
   drops, OVF sets. Takes commit or rewind (section 1).
   Events, at a read r of the current item (underrun: above):
   | Event                                         | Vector to              |
   |-----------------------------------------------|------------------------|
   | leaf: EXPECT differs; STREAM/UNTIL with ELSE  | the item's leaf column |
   |   under/overruns; HUNT not found by its bound | (section 2)            |
   | reg: stuffing error; chars stop bit 0, or bad | context H_REG          |
   |   parity without an OK flag                   |                        |
   | mon: a monitored bit read back differs        | context H_MON          |
   Several at once: leaf, then mon before reg if MON_IN, else reg before
   mon (the innermost first). E = r; the queue, UD and any stall drop; the
   vector is an ordinary step's first word, of any format.
   Until: an UNTIL header, a run word, loads UD (UNTIL, COUNT, CW, OK, T)
   for the next transfer; a cut or the end drops it. Every counted stream
   has one (UNTIL = FALSE if none). That transfer's UNTIL is watched from
   its S (section 4). Acting in t, it ends the transfer before t's read
   (that read and its events do not happen): E = t, the queue drops, next:
   UD's T; true at S: E = S, no read. COUNT := min(whole words read,
   2^(CW+1) - 1) and OK := OKW at E, also when an event ends the transfer.
   | KIND   | Fields           | Bits                      | Reader                  | Sender                 |
   |--------|------------------|---------------------------|-------------------------|------------------------|
   | DATA   | R FL LEN X N CT  | the first n = min(LEN,    | writes the n bits in    | sends R (INV: ~R);     |
   |        | INTO INV         | count) of R's LEN bits in | place, 0 in the rest;   | INTO <> none: rx into  |
   |        |                  | wire order; count = all   | each 16-bit word of R at| INTO at each read      |
   |        |                  | (X = ZERO, N = 0), reg[X],| its last data bit's r,  | (INTO's words likewise)|
   |        |                  | N - 1, or (CT) what the   | the rest at completion  |                        |
   |        |                  | DATA before left; R from  |                         |                        |
   |        |                  | bit 0 (FL: a flag)        |                         |                        |
   | CONST  | VALUE LEN REPS   | LEN bits of VALUE, REPS   | EXPECT: compares (leaf) | sends                  |
   |        | EXPECT           | times                     |                         |                        |
   | SKIP   | X N              | reg[X] (ZERO: N); nobody  | -                       | - (our clock runs)     |
   |        |                  | drives                    |                         |                        |
   | STREAM | CH ELSE X N      | reg[X] (ZERO: N) words of | pushes each word        | takes (above); INTO_EN:|
   |        | INTO_EN INTO     | CH's width                |                         | after a loss, pushes   |
   |        |                  |                           |                         | the words to INTO      |
   | UNTIL  | HD = 1: UNTIL    | HD = 1: none (a header,   | pushes words; past      | (reader only)          |
   |        | COUNT CW OK; 0:  | not in the queue); 0:     | 2^(CW+1) - 1 read, not  |                        |
   |        | CH ELSE          | words until E             | pushed                  |                        |
   | CHECK  | PAR OK           | the CRC (PAR: parity)     | compares; OK := match,  | sends                  |
   |        |                  |                           | the last bit included   |                        |
   | HUNT   | PATTERN LEN X    | until the last LEN read   | bound: reg[X] (TWO: the | (reader only)          |
   |        | TWO N            | equal PATTERN             | pair), X = ZERO: N - 1  |                        |
   |        |                  |                           | (N = 0: none); a match  |                        |
   |        |                  |                           | at the bound's bit wins;|                        |
   |        |                  |                           | bound 0: at once, E = S,|                        |
   |        |                  |                           | no read                 |                        |
   Bit order: a value's bit LEN-1 goes first MSB first, bit 0 first LSB
   first (VALUE, PATTERN, and R read as one LEN-bit value). OK, COUNT and
   INTO "none": all 1s in a flag field, ZERO in a register field.
   CRC unit (crc.ml, one feed a cycle): starts at S or as its region's
   first item becomes current; feeds each data bit (not an added one; an
   inner CHECK's bits are data) at its change (ours) or read (theirs; ARB:
   at its read); on lanes a bit time's LN+1 bits one a cycle in wire order
   from there; a CHECK compares or sends. OKW: 0 at S; at each whole
   word's last read, OKW := (reg = RESIDUE) and >= width bits read.
   RESIDUE (config) is the register after feeding XOR_OUT's bits from 0.
   OKW is exact (the last width bits are the CRC of the words before) iff
   POLY is odd (the DSL limits ~poly so where OKW is used).
   Context RC (config): line slot, regions (CRC, PAR, STF, CHR, MON, ARB,
   MON_IN), handlers H_REG, H_MON, a START's won flag. A region of a kind
   spans consecutive items whose contexts have it with the same parameters
   (the DSL keeps two such regions from following one another), from a
   START; it starts at the first (CRC: start; STF: run count 0; CHR: OK :=
   1) and ends after the last (a CHECK ends its CRC or PAR). One parity at
   a time. A stuff bit follows every AFTER equal bits, at a region's end
   too. CHR's OK flag := OK & (the character's parity and stop bits good)
   at each character's last stop bit. So no item needs the next. won := 0
   at the losing bit.

   =====================================================================
   7. Calls, the end, start and reset
   =====================================================================
   CALL T: LR := PC+1 (the word after the CALL word) as the word acts, go
   to T. RET: go to LR. One level, no cycle (they are NX). Called code
   (reached from a CALL's T, vectors and its own ~on targets included,
   until its RET) has no CALL; RET only in called code.
   The end: DONE/FAIL on a RUN/IMM word ends the transaction at X =
   max(the word's last cycle + 1, the release); a pure end word at the
   cycle it acts (after S1, S2). In X: PD drops, the engine's outputs take
   each pin's REST level (DSL: Pins), the bit unit stops (takes rewind, UD
   drops), AS := 0, BF := 0, the host sees done / error T[7:0] / stopped
   (a stop: X follows the cut).
   Start of transaction k (by the host, idle only): PC := ENTRY[k], the
   first word issues in X0; EC := 1. RF, FL, CP keep their values.
   Reset: RF, tags, FL, CP, PD, BF, AS, EC := 0; pins rest. The condition
   unit, stables and CP run always, idle or not.

   =====================================================================
   8. Operands and ops
   =====================================================================
   Registers (A, B, D, R, X, E, COUNT fields: reg_bits): 0 .. rf_words-1
   the RF; 2^reg_bits - 1: ZERO; 2^reg_bits - 2: PR. A's window: reg[A],
   reg[A+1 mod 2^reg_bits]. Flag fields (flag_bits): 0 .. flags-1; all 1s:
   none. DATA R, INTO, POP D, PUSH A (loc_bits): a register, or a flag
   with FL = 1. W (4 bits): bits [0, W), 0: 16.
   | OP    | RUN (B a register)                         | IMM (imm for B)          |
   |-------|--------------------------------------------|--------------------------|
   | NOP   | -                                          | -                        |
   | ADD   | D := (A' + B' + cin) & W; A' = INV_A ? ~A  | same, no INV_B (the      |
   |       | : A, B' alike; cin 0, 1, CY; CY := the     | compiler complements imm)|
   |       | carry out of bit 15                        |                          |
   | LOGIC | D := LUT(A, B) per bit & W; LUT bit 2a+b   | same (load: LUT = B)     |
   | CMP   | A and B' on bits [0, W) (below); flag F := | same, no INV_B, W        |
   |       | CS ^ NEG (F none: no write)                |                          |
   | FSH   | D := (ACCUM ? ACC : 0) | ((((A+1):A) >> K) | -                        |
   |       | ^ INV) & bits [LO, W)); A's window         |                          |
   | FSHP  | x = (ONE ? 0 : reg[A+1]):reg[A] (A's       | -                        |
   |       | window); D := bits [16 HI, 16 HI + 15] of  |                          |
   |       | (x << s or x >> s, LEFT), s = reg[B] (>=   |                          |
   |       | 32: 0), & W                                |                          |
   | MUX   | D := (sel ? A' : B') & W (INV_A, INV_B);   | D := sel ? imm : A (16   |
   |       | sel = the word's C (PRG = 0) or PR >= k, k | bits); sel = SEL's       |
   |       | in C's field (PRG = 1)                     | condition, or PR >= its  |
   |       |                                            | low bits                 |
   | BSET  | D := A with bit K := V (a condition)       | -                        |
   | BTST  | flag F := A[K] ^ INV                       | -                        |
   | SEL   | PR := (A ^ INV) & W; D := B (16 bits)      | PR := (A ^ INV) & W;     |
   |       |                                            | D := imm                 |
   | FOP   | flag F := LUT8 bit 4z+2x+y; x, y sources,  | -                        |
   |       | z the word's C                             |                          |
   | POP   | D := (entry J of CH's oldest whole word >> | -                        |
   |       | K) & W (FL: flag D := bit K); WAIT: sec. 5;|                          |
   |       | LAST: remove the word (a take and commit)  |                          |
   | PUSH  | entry J of CH's word := A ^ INV (FL: flag  | := imm                   |
   |       | A), to the FIFO in its cycle, J ascending; |                          |
   |       | J = 0 with no room shown for a whole word: |                          |
   |       | the word drops (overflow); LAST: it enters |                          |
   | DRV   | PD[PIN] := LEVEL (0 low, 1 high, 2 rel.)   | -                        |
   ACC := the D value of ADD, LOGIC, FSH, FSHP, MUX, BSET, SEL, POP (not
   FL). CMP, low word first, B' = INV_B ? ~B : B, unsigned, on bits [0,
   W): EQ: CS := (CHAIN ? CS : 1) & A = B'; LT: CS := A < B' | (A = B' &
   CHAIN & CS); GT likewise. NE, GE, LE are EQ, LT, GT with NEG.

   =====================================================================
   9. From the IR: words and cycles
   =====================================================================
   The compiler emits, for each step, words whose cycles (sum of 1 + DL)
   are exactly the DSL's cost: never more, then DL or NOP padding.
   | IR                         | DSL ops               | Words                              |
   |----------------------------|-----------------------|------------------------------------|
   | &: |: ^: (1-bit: FOP)      | 1 per word            | LOGIC (IMM LOGIC with a constant)  |
   | +: -:                      | 1 per word            | ADD, low word first, cin CY        |
   | ==: <: (~: around)         | 1 per word            | CMP chain on each word's W, F only |
   |                            |                       | on the last                        |
   | ~:                         | 0 (in place, log_shift| INV_A/B, INV, LUT, NEG, C's INV, an|
   |                            | operand: 1 per word)  | arm or operand swap; W masks it    |
   | concat                     | 1 per piece           | FSH: a part at bit s of a result   |
   |                            |                       | word from reg[r]:reg[r-1] >> 16-s  |
   |                            |                       | (r-1 of R0 wraps to ZERO; s = 0: A |
   |                            |                       | = r, K = 0), ACCUM after the first;|
   |                            |                       | BSET (a flag); IMM LOGIC on D (a   |
   |                            |                       | constant); 0s free                 |
   | select                     | 1 per word selected   | FSH (BTST: one bit into a flag)    |
   | mux2, 1-bit var selector   | 1 per word; both arms | MUX on C; a constant arm: IMM MUX, |
   |                            | constant: + 1 per word| sel C or ~C; both: a load first; a |
   |                            | of both not 0         | ~: arm opposite one: 1 more a word |
   | mux n, other selector      | (n-1) per word + 1,   | the +1 writes PR (SEL; IMM SEL also|
   |                            | + 1 per word >= 1 of a| loads a constant first case), then |
   |                            | constant case 0 not 0 | n-1 MUX PR >= k per word (the first|
   |                            |                       | takes case 0 as B), k < 128        |
   | log_shift                  | 1 per word, + 1 unless| FSHP per word, B the amount's      |
   |                            | the amount is computed| register (a computed one's last op |
   |                            | (not 1 bit) or a var  | writes a temp); +1: a move into a  |
   |                            | of >= 2 bits          | temp (BSET from ZERO for a flag)   |
   | IR step               | DSL cycles          | Words                                         |
   |-----------------------|---------------------|-----------------------------------------------|
   | x := e                | stores x + ops e    | e's ops, each word's last op writing x (a word|
   |                       |                     | of x an op still reads: into a temp, moved    |
   |                       |                     | last); no op: 1 move per word; into a concat- |
   |                       |                     | enation: 1 FSH (BTST) per var word            |
   | push ch e             | chunks e + ops e    | e's ops, then 1 PUSH per entry, LAST on the   |
   |                       |                     | last                                          |
   | pop ch ~into:x        | stores x            | 1 POP per var word / flag, WAIT on the first, |
   |                       |                     | LAST on the last                              |
   | branch c a b          | 1 + ops c           | c's ops (into a flag), BR on it: a NOP word,  |
   |                       |                     | or the last op word with DL >= 1 (not a FOP or|
   |                       |                     | MUX: C is their input); one arm at PC+1, one  |
   |                       |                     | at T; an arm not ending at the join ends with |
   |                       |                     | NX = JMP (or BR on TIMED / ITEM)              |
   | drive p l             | 1                   | DRV                                           |
   | goto s                | 1                   | its own word: NOP, NX = JMP                   |
   | fail e                | 0                   | NX = FAIL on the run's last word, or a pure   |
   |                       |                     | end word                                      |
   | machine ~on           | 0                   | MID on its first word                         |
   | hold t                | t                   | TIMED C = FALSE (TS = 1 for cycles_of)        |
   | wait c ~timeout ...   | the wait            | TIMED (C: c's source or slot), successors by  |
   |                       |                     | NX; ~elapsed: E, EW                           |
   | send / receive        | the transfer        | items, the first with ST; HUNT for ~hunt      |
   | receive, stream ~count| 1 in the run before | the UNTIL header, the setup's last word       |
   | (end of a run)        | setup of the step   | a step (NX = NEXT on its last word): last ops |
   |                       |                     | into a run-time length's own register, the    |
   |                       |                     | first item's work                             |
   Frames: field: DATA (pieces of whole words of at most 240 bits, then
   one of at most 255, from the field's top MSB first, its bottom LSB
   first; the first with X or N, the rest CT); expect / reserved: CONST
   (REPS repeats); skip: SKIP; stream ~words: STREAM; stream ~count:
   UNTIL; crc: its region and a CHECK after its items (UNTIL's OK if they
   end in one); stuffed, chars, monitored, arbitration: contexts;
   by_receiver: RX = 1; a branch or other test: HS on the item before, its
   words INF = 1, arms as in a run. Lines that are the same (DSL
   same_line) share a line slot. A run-time stable length or threshold: a
   var is copied (CP), an expression worked out into its own register as
   the step that watches it starts, and copied.
   Rules the compiler keeps (the DSL's checker rejects what breaks one):
   - INF = 1 words only after an HS item or another INF word; every item
     that work follows has HS.
   - From an HS item's completion r to the next bit due at D: the INF
     words and the item words issued there but the first take at most
     D - r - 1 cycles, and the item for D acts by D (S3 included; with no
     work it is current at r: r <= D). An item that may be empty counts
     its word as work for the bit after it, also before a fresh
     transfer's S.
   - A frame-buffer channel (channel.ml contract; k: its word's entries):
     a take (a stream word's at D, a POP with LAST) and a POP's read come
     k cycles or more after the take before; pushes one entry a cycle;
     busy (a take and its k - 1 cycles after, a push) 16 cycles running at
     most.
   - Distinct armed sets <= on_sets (the empty one included).
   - NX other than SEQ only on an IR step's last word.
   - A layout needing a third successor duplicates code; CALL folds into
     the word before (a RUN, IMM, TIMED or ITEM NX), or at a list's start
     into a copy of the called code's first word (entering after it); only
     to code without CALL whose gotos and MIDs are the same for every
     caller.
   - temps: 2 RF words, 2 flags; CP: <= copies words.
   [check_word] checks one word; the compiler's program verifier checks
   the rest (the rules above, a CONT after a TIMED with BR, an UNTIL
   header last in its START's setup, MID placement, RET only in called
   code).

   =====================================================================
   10. Configuration (written by the host while idle)
   =====================================================================
   Line slot (lines entries):
   | Field  | Bits                    | Meaning                                  |
   |--------|-------------------------|------------------------------------------|
   | TIM    | 2                       | period, clocked, clocked_by, pulses      |
   | TX RX  | 3 x clog2 (pins + 1)    | a local pin, all 1s: none; CK: the clock |
   | CK     |                         |                                          |
   | LN     | 2                       | lanes - 1: TX / RX first of LN+1         |
   | IDLE   | 2                       | tx idle: low, high, released             |
   | ORD    | 1                       | 1: LSB first                             |
   | COD    | 2                       | NRZ, NRZI, Manchester                    |
   | TP     | the most of the TIMs    | by TIM, one union (a slot's TIM fixes    |
   |        | (107 at every class)    | which fields it holds): period: L0, R0,  |
   |        |                         | L1, R1, SMP (2: L1, half, three          |
   |        |                         | quarters), SJW (8: resync, 0 none);      |
   |        |                         | clocked: L0, R0, L1, R1, EDGE (1: Rise,  |
   |        |                         | Fall), CKI (2: idle level), HOLD (16:    |
   |        |                         | t_hold); clocked_by: EDGE, HOLD at       |
   |        |                         | clocked's places (min_period is the      |
   |        |                         | checker's, not held); pulses: READ (21,  |
   |        |                         | at L0's place: the read, 0 where the     |
   |        |                         | symbols differ), SYM (Z0_LVL 2: both     |
   |        |                         | symbols' first level (the DSL's rule),   |
   |        |                         | Z0 20, Z1_LVL 2, Z1 20, O0 20, O1_LVL 2, |
   |        |                         | O1 20: (level, cycles) of each segment)  |
   | L0, L1 | timer_bits each         | period: bit, sample; clocked: t_low,     |
   |        |                         | t_high. A run-time length: its floor     |
   | R0, R1 | (2 + copy_bits) each    | L0 / L1 at run time: enable, TWO, CP i   |
   |        |                         | (TWO: CP i low, i+1 high); latched at S  |
   Our clock on an open-drain pin (PIN OD): its high is released; the high
   phase starts when it is seen high, and ends at our fall (t_high later)
   or at a seen-low before it; the next low phase starts there (from a
   seen-low we drive low; a seen-low while we drive low is ignored) and
   ends t_low after it, not before its bit's change + t_low - t_hold: the
   bit's first edge waits for its item (section 5), so a peer's early fall
   stretches the low until the item is current.
   Resync (SJW <> 0): d counts in seen time, from the bit's change as
   seen (ours: its issue + 3) to the cycle the edge is seen.
   A clocked_by slot keeps, between transfers too, the cycles since the
   clock's last change edge (saturating at HOLD) and the level it left; a
   fresh transfer's first change is t_hold after that edge if the clock
   still has that level (at once if t_hold has passed), else t_hold after
   the next change edge.
   Pins (per local pin; pin_share's engine_pins = pins): its level comes
   from the last of: REST (reset, X); a drive (PD's commit); the bit unit
   (section 6; tx idle in bits not ours); the release (tx: IDLE; our
   clock: CKI, driven). In one cycle a PD commit wins over the release. A
   fresh NRZI send starts from the engine's own tx output (its level as
   seen if released). On an OD pin a high is released (enable 0). The
   engine gives pin_share a value and an enable per pin.
   Channel (channels entries):
   | Field | Bits         | Meaning                                       |
   |-------|--------------|-----------------------------------------------|
   | DIR   | 1            | from_host, to_host                            |
   | FB    | 1            | a frame buffer (channel.ml), else a flop FIFO |
   |       |              | (fifo.ml)                                     |
   | WB    | 8            | word bits - 1                                 |
   | DEPTH | depth_bits   | words - 1: room and overflow count these      |
   | TR_EN | 1            | has_thr's L from CP i (else THR0)             |
   | THR   | 16           | THR0, has_thr's constant L; with TR_EN: CP i  |
   |       |              | in its low copy_bits                          |
   Channel slots: each is built (fifo.ml at most fifo_entries entries, 2
   .. 16 words; channel.ml, its own SRAM, 1 .. fifo_words words) at the
   width and depth the generator gives it; WB, DEPTH select the logical
   word and depth within it (masking, room). A word of k > 1 entries goes
   in and out entry by entry (PUSH J; the host's bytes); a reader's stream
   pushes words of one entry.
   Context (contexts entries):
   | Field        | Bits                     | Meaning                         |
   |--------------|--------------------------|---------------------------------|
   | LINE         | clog2 lines              | line slot                       |
   | CRC          | 1 + clog2 crc_configs    | in a CRC wider than 1 bit       |
   | PAR          | 3                        | in a parity: en, init, xor_out  |
   | STF          | 3 + 2                    | in a stuffed: after (1..7; 0:   |
   |              |                          | none), value (any, 0, 1)        |
   | CHR          | 2 + 2 + flag_bits        | in a chars: parity (none, even, |
   |              |                          | odd), stop (1..3; 0: none), OK  |
   |              |                          | flag (none: no OK flag)         |
   | MON ARB      | 3                        | in a monitored, an arbitration; |
   | MON_IN       |                          | monitored inside STF / CHR      |
   | WON          | flag_bits                | a START: the frame's won flag   |
   |              |                          | (none: no won flag)             |
   | H_REG H_MON  | 2 x pc_bits              | handlers                        |
   | Table   | Entries      | Fields (bits)                                             |
   |---------|--------------|-----------------------------------------------------------|
   | pin     | pins         | REST (2): low, high, released; OD (1): open-drain         |
   | CRC     | crc_configs  | WIDTH-1 (5), POLY, INIT, XOR_OUT, RESIDUE (crc_bits)      |
   | slot    | slots        | IN (4 x src_bits), LUT (16)                               |
   | stable  | stables      | IN (cond_bits), SR_EN (1: L from CP), then (max           |
   |         |              | (stable_bits, 1 + copy_bits)): SL0, or with SR_EN TWO (1),|
   |         |              | CP i (copy_bits)                                          |
   | ~on     | on_entries   | COND (cond_bits), TARGET (pc_bits)                        |
   | set     | on_sets      | ARM (on_entries)                                          |
   | copy    | copies       | EN (1), SRC (clog2 rf_words: an RF word)                  |
   | entry   | transactions | ENTRY (pc_bits)                                           |
   Host register map (reg_bus, per engine, in this order; reads have no
   side effect but a flop FIFO's DATA):
   | Region   | Bytes                      | Access                               |
   |----------|----------------------------|--------------------------------------|
   | CTRL     | 1                          | w: bit 7 start ENTRY[bits 2:0] (idle |
   |          |                            | only), bit 6 stop                    |
   | STATUS   | 2                          | r: bits 0..3 busy, done, failed,     |
   |          |                            | stopped (till the next start); byte  |
   |          |                            | 1: error index                       |
   | CHAN     | channels                   | r: bit 0 OVF, 1 UNF (sticky); w: 1s  |
   |          |                            | clear them                           |
   | RF       | rf_words x 2               | params (w, idle), results (r)        |
   | FL       | ceil(flags / 8)            | flag i: byte i/8, bit i mod 8; params|
   |          |                            | (w, idle), results (r)               |
   | PROG     | 2^pc_bits x 8              | program store (w, idle)              |
   | config   | the line slots, channels,  | w, idle                              |
   |          | contexts, then the tables, |                                      |
   |          | each in the order above    |                                      |
   | FIFO     | per flop FIFO: DATA (ceil  | DATA w: each entry (2 bytes, low     |
   |          | (word bits / 8)), level, 1 | first; the word's last byte ends it) |
   |          | room, 1                    | enters as written, room decided at   |
   |          |                            | the word's first (none: the word     |
   |          |                            | drops, OVF); r: pops on the read of  |
   |          |                            | its last byte; level, room: r        |
   | FB       | per frame buffer: 6        | channel.ml's map                     |
   Each config entry packs its fields in the order listed from bit 0 up,
   padded to whole bytes, low byte first. Each value is held once, and
   only where something reads it: a field that is one of two (TP's TIMs,
   SL0 / SR, THR0 / TR) shares its bits with the other; an enable that a
   field implies (a pin or flag other than none, a STF / CHR parameter
   not 0) is that field (bit_config.ml). *)

(* ------------------------------------------------------------------ *)
(* Engine classes and parameters                                       *)
(* ------------------------------------------------------------------ *)

(* An engine class: the numbers of dsl/src/chip.ml that size the engine. *)
type cls = {
  name : string;
  c_rf_words : int;
  c_flags : int; (* 1-bit vars *)
  c_stables : int;
  c_stable_bits : int;
  c_slots : int;
  c_on_entries : int;
  c_lines : int;
  c_timer_bits : int;
  c_elapsed_bits : int;
  c_crc_bits : int;
  c_crc_configs : int;
  c_channels : int;
  c_program_words : int;
  c_local_pins : int;
  c_channel_entries : int; (* 16-bit FIFO entries: a frame buffer holds twice as many words of <= 8 bits *)
  c_copies : int;
  c_contexts : int;
  c_transactions : int;
}

let full =
  {
    name = "full";
    c_rf_words = 48;
    c_flags = 32;
    c_stables = 6;
    c_stable_bits = 32;
    c_slots = 4;
    c_on_entries = 6;
    c_lines = 3;
    c_timer_bits = 32;
    c_elapsed_bits = 24;
    c_crc_bits = 32;
    c_crc_configs = 2;
    c_channels = 6;
    c_program_words = 512;
    c_local_pins = 6;
    c_channel_entries = 1024;
    c_copies = 8;
    c_contexts = 8;
    c_transactions = 8;
  }

let std = { full with name = "std"; c_rf_words = 32; c_stables = 5; c_program_words = 256; c_channel_entries = 512 }
let mid = { std with name = "mid"; c_rf_words = 24; c_stables = 2 }

let tiny =
  {
    std with
    name = "tiny";
    c_rf_words = 12;
    c_stables = 2;
    c_stable_bits = 24;
    c_slots = 2;
    c_on_entries = 2;
    c_lines = 2;
    c_crc_bits = 16;
    c_crc_configs = 1;
    c_channels = 2;
    c_channel_entries = 256;
  }

(* Candidates of the two-engine search (dsl/src/chip.ml's [candidates], the
   same numbers; c_flags there less the 2 temps). [big]: the largest need
   of every process; [partner]: of every second process of a two-engine
   board; [_p]: stables of 16 bits (a prescaler counts longer ones);
   [big_d]: 4 contexts; [big_e]: 256 program words; [partner_lite]: the
   partner without i2c_pair's second node. *)
let big =
  {
    full with
    name = "big";
    c_rf_words = 32;
    c_flags = 10;
    c_stables = 5;
    c_lines = 2;
    c_elapsed_bits = 20;
    c_copies = 7;
    c_transactions = 5;
  }

let partner =
  {
    big with
    name = "partner";
    c_rf_words = 9;
    c_flags = 6 (* 4 needed; 6 makes the condition sources 33: MUX's PR >= k needs cond_bits 7 *);
    c_stables = 2;
    c_stable_bits = 26;
    c_slots = 3;
    c_timer_bits = 24;
    c_crc_configs = 1;
    c_channels = 3;
    c_program_words = 256;
    c_local_pins = 4;
    c_channel_entries = 272;
    c_copies = 1;
    c_contexts = 4;
    c_transactions = 4;
  }

let big_p = { big with name = "big_p"; c_stable_bits = 16 }
let partner_p = { partner with name = "partner_p"; c_stable_bits = 16 }
let big_d = { big_p with name = "big_d"; c_contexts = 4 }
let big_e = { big_p with name = "big_e"; c_program_words = 256 }
let partner_lite = { partner_p with name = "partner_lite"; c_flags = 7; c_slots = 2; c_on_entries = 2; c_lines = 1; c_contexts = 2 }
let candidates = [ big; partner; big_p; partner_p; big_d; big_e; partner_lite ]
let classes = [ tiny; mid; std; full ] @ candidates

type params = {
  reg_bits : int; (* register fields: RF words and specials *)
  rf_words : int; (* params, results, multi-bit vars, 2 temps *)
  pc_bits : int; (* program address (at least 8: FAIL's error index) *)
  flags : int; (* 1-bit vars, params and results, 2 temps *)
  pins : int; (* local pins *)
  lines : int; (* line slots *)
  slots : int; (* condition slots *)
  stables : int;
  on_entries : int; (* ~on table *)
  on_sets : int; (* set table: distinct armed sets *)
  channels : int;
  contexts : int;
  transactions : int; (* entry table *)
  crc_configs : int;
  copies : int; (* CP words *)
  queue : int; (* bit unit item queue *)
  timer_bits : int; (* ST *)
  elapsed_bits : int; (* EC *)
  stable_bits : int; (* stable counters and SL0 *)
  crc_bits : int;
  fifo_words : int; (* the most words a channel holds: DEPTH *)
}

let err fmt = Printf.ksprintf invalid_arg fmt

(* Bits to hold 0 .. n-1 (at least 1). *)
let clog2 n =
  let rec go k = if 1 lsl k >= n then k else go (k + 1) in
  max 1 (go 0)

let word_bits = 64
let flag_temps = 2
let mux_cases = 128 (* the most cases of a mux n (dsl Chip.mux_cases): PR >= k, k <= 127 *)

(* Register indices above the RF: ZERO, PR. *)
let specials _ = 2

let of_class c =
  let p =
    {
      reg_bits = 0;
      rf_words = c.c_rf_words;
      pc_bits = clog2 c.c_program_words;
      flags = c.c_flags + flag_temps;
      pins = c.c_local_pins;
      lines = c.c_lines;
      slots = c.c_slots;
      stables = c.c_stables;
      on_entries = c.c_on_entries;
      on_sets = c.c_on_entries + 1;
      channels = c.c_channels;
      contexts = c.c_contexts;
      transactions = c.c_transactions;
      crc_configs = c.c_crc_configs;
      copies = c.c_copies;
      queue = 2;
      timer_bits = c.c_timer_bits;
      elapsed_bits = c.c_elapsed_bits;
      stable_bits = c.c_stable_bits;
      crc_bits = c.c_crc_bits;
      fifo_words = 2 * c.c_channel_entries;
    }
  in
  { p with reg_bits = clog2 (p.rf_words + specials p) }

let default = of_class std
let flag_bits p = clog2 (p.flags + 1) (* all 1s: none *)
let loc_bits p = max p.reg_bits (flag_bits p)
let mid_bits p = clog2 (p.on_sets + 1)
let copy_bits p = clog2 p.copies
let depth_bits p = clog2 p.fifo_words (* channel DEPTH: words - 1 *)

(* ------------------------------------------------------------------ *)
(* Operands                                                            *)
(* ------------------------------------------------------------------ *)

type reg =
  | R of int (* RF word *)
  | Zero
  | Pr

let top p = (1 lsl p.reg_bits) - 1

let reg_index p = function
  | R i ->
      if i < 0 || i >= p.rf_words then err "register r%d: the RF has %d words" i p.rf_words;
      i
  | Zero -> top p
  | Pr -> top p - 1

let reg_of_index p i =
  let t = top p in
  if i = t then Zero
  else if i = t - 1 then Pr
  else if i >= 0 && i < p.rf_words then R i
  else err "register index %d: not an RF word (%d) or a special" i p.rf_words

(* A flag field: an index, or none (all 1s). *)
let flag_none p = (1 lsl flag_bits p) - 1

let flag_index p = function
  | None -> flag_none p
  | Some f ->
      if f < 0 || f >= p.flags then err "flag f%d: there are %d flags" f p.flags;
      f

let flag_of_index p i =
  if i = flag_none p then None else if i < p.flags then Some i else err "flag index %d: there are %d flags" i p.flags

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
  t : int; (* target, error index, leaf-event target *)
  mid : int; (* armed set: 0 keep, else a set table entry *)
}

type cin = C0 | C1 | Cy
type cmp = Eq | Lt | Gt
type level = Low | High | Released
type msel = By of cond | Pr_ge of int

(* RUN ops; B is a register. W: result width 1..16 (16 is encoded 0). *)
type op =
  | Nop
  | Add of { d : reg; a : reg; b : reg; w : int; cin : cin; inv_a : bool; inv_b : bool }
  | Logic of { d : reg; a : reg; b : reg; w : int; lut : int }
  | Cmp of { f : int option; a : reg; b : reg; kind : cmp; neg : bool; inv_b : bool; chain : bool; w : int } (* on bits [0, w) *)
  | Fsh of { d : reg; a : reg; k : int; lo : int; w : int; accum : bool; inv : bool } (* bits [lo, w) of ((a+1):a) >> k *)
  | Fshp of { d : reg; a : reg; b : reg; w : int; left : bool; hi : bool; one : bool }
    (* half [hi] of ((one ? 0 : a+1):a) shifted by reg[b] *)
  | Mux of { d : reg; a : reg; b : reg; pr : int option; inv_a : bool; inv_b : bool; w : int }
    (* sel: the word's C, or (pr = Some k) PR >= k, k in C's field *)
  | Bset of { d : reg; a : reg; k : int; c : cond }
  | Btst of { f : int; a : reg; k : int; inv : bool }
  | Sel of { d : reg; a : reg; b : reg; inv : bool; w : int }
  | Fop of { f : int; x : source; y : source; lut : int }
  | Pop of { d : loc; ch : int; j : int; last : bool; wait : bool; k : int; w : int }
  | Push of { a : loc; ch : int; j : int; last : bool; inv : bool }
  | Drv of { pin : int; level : level }

(* IMM ops; imm16 in B's place. *)
type iop =
  | Iadd of { d : reg; a : reg; imm : int; w : int; cin : cin; inv_a : bool }
  | Ilogic of { d : reg; a : reg; imm : int; w : int; lut : int }
  | Icmp of { f : int option; a : reg; imm : int; kind : cmp; neg : bool; chain : bool }
  | Imux of { d : reg; a : reg; imm : int; sel : msel }
  | Isel of { d : reg; a : reg; imm : int; inv : bool; w : int }
  | Ipush of { imm : int; ch : int; j : int; last : bool }

(* A TIMED word's length: TS=0 cycles (0: none), or TS=1 from registers. *)
type length = Cycles of int | From of { r : reg; two : bool; floor : int }

type timed = {
  c : cond; (* FALSE: hold *)
  len : length;
  elapsed : (reg * int) option; (* destination (an RF word, even for > 16 bits) and its width *)
  cont : bool;
}

type amount = N of int | In of reg (* an immediate, or a register *)
type count = All | Upto of reg | Fixed of int (* a constant, < LEN *) | Rest
type start = Send | Receive
type bound = Unbounded | Bits of int | Within of { r : reg; two : bool }

type payload =
  | Data of { src : loc; len : int; count : count; into : loc option; inv : bool }
  | Const of { value : int; len : int; reps : int; expect : bool }
  | Skip of amount
  | Stream of { ch : int; has_else : bool; words : amount; into : int option }
  | Until of { ch : int; has_else : bool; header : bool; until : cond; count_to : reg; count_w : int; ok : int option }
  | Check of { parity : bool; ok : int option }
  | Hunt of { pattern : int; len : int; bound : bound }

type item = {
  rc : int; (* region context *)
  rx : bool; (* the receiver's item (by_receiver) *)
  hs : bool; (* the next word waits for this item to complete *)
  st : start option; (* starts a transfer *)
  payload : payload;
}

type body = Run of { c : cond; dl : int; inf : bool; op : op } | Imm of { dl : int; inf : bool; op : iop } | Timed of timed | Item of item

type word = { head : head; body : body }

(* Configuration the words refer to (section 10; loaded by the host while idle). *)
type context = {
  line : int;
  crc : int option; (* CRC config index: inside a crc wider than 1 bit *)
  parity : (bool * bool) option; (* inside a parity: init, xor_out *)
  stuff : (int * bool option) option; (* inside a stuffed: after, value *)
  chars : ([ `Even | `Odd ] option * int * int option) option; (* parity, stop bits, ok flag *)
  mon : bool;
  arb : bool;
  mon_in : bool; (* the monitored is inside the stuffed/chars: a mon event goes first *)
  inst : int; (* instance bits, one per kind: CRC PAR STF CHR MON ARB *)
  won : int option; (* a START: the frame's won flag *)
  h_reg : int option; (* stuffing / chars error target *)
  h_mon : int option; (* monitor mismatch target *)
}

type on_entry = { on_cond : cond; target : int }
type on_set = { arm : int (* a mask over the ~on table *) }

(* ------------------------------------------------------------------ *)
(* Codes                                                               *)
(* ------------------------------------------------------------------ *)

let nx_codes = [ (Seq, 0); (Next, 1); (Jmp, 2); (Br, 3); (Call, 4); (Ret, 5); (Done, 6); (Fail, 7) ]
let cin_codes = [ (C0, 0); (C1, 1); (Cy, 2) ]
let cmp_codes = [ (Eq, 0); (Lt, 1); (Gt, 2) ]
let level_codes = [ (Low, 0); (High, 1); (Released, 2) ]
let start_codes = [ (None, 0); (Some Send, 1); (Some Receive, 2) ]
let code table x = List.assoc x table

let of_code what table n =
  match List.find_opt (fun (_, c) -> c = n) table with Some (x, _) -> x | None -> err "%s code %d" what n

let u_run = 0
let u_imm = 1
let u_timed = 2
let u_item = 3
let op_names = [| "nop"; "add"; "logic"; "cmp"; "fsh"; "fshp"; "mux"; "bset"; "btst"; "sel"; "fop"; "pop"; "push"; "drv" |]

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
  | Drv _ -> 13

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
  List.init (Array.length op_names) (fun o -> Run_op o)
  @ List.map (fun o -> Imm_op o) imm_ops
  @ [ Timed_word ]
  @ List.init (Array.length kind_names) (fun k -> Item_kind k)

let head_spec p =
  [
    ("u", 2, "format: 0 RUN, 1 IMM, 2 TIMED, 3 ITEM");
    ("nx", 3, "next: SEQ NEXT JMP BR CALL RET DONE FAIL");
    ("t", p.pc_bits, "target / error index / leaf-event target");
    ("mid", mid_bits p, "armed set (0: keep)");
  ]

let head_bits p = List.fold_left (fun n (_, w, _) -> n + w) 0 (head_spec p)
let body_bits p = word_bits - head_bits p
let ew_bits = 5
let hunt_n_bits = 9

(* TIMED's TO takes what the rest of its word leaves. *)
let to_bits p = body_bits p - (cond_bits p + 1 + p.reg_bits + ew_bits + 1)
let floor_bits p = to_bits p - p.reg_bits - 1

let common_spec p = function
  | Run_op _ -> [ ("op", 4, "op"); ("c", cond_bits p, "BR condition (FOP: input z)"); ("dl", 3, "extra cycles"); ("inf", 1, "frame work") ]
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
  let rb = p.reg_bits and fb = flag_bits p and lb = loc_bits p and cb = cond_bits p and sb = src_bits p in
  let chb = clog2 p.channels in
  let a = ("a", rb, "operand A") and b = ("b", rb, "operand B") and d = ("d", rb, "destination register") in
  let f = ("f", fb, "destination flag") and w = ("w", 4, "result width (0: 16)") in
  let imm = ("imm", 16, "operand B: immediate") in
  let sel = ("sel", cb + 1, "top 0: condition (imm if true); top 1: PR >= low bits") in
  let inv what = ("inv", 1, "complement " ^ what) in
  match shape with
  | Run_op 0 -> []
  | Run_op 1 -> [ a; b; d; w; ("cin", 2, "carry in: 0, 1, CY"); ("inv_a", 1, "complement A"); ("inv_b", 1, "complement B") ]
  | Run_op 2 -> [ a; b; d; w; ("lut", 4, "bit 2a+b") ]
  | Run_op 3 ->
      [ a; b; ("f", fb, "destination flag (none: chain word)"); ("kind", 2, "EQ LT GT"); ("neg", 1, "F := ~CS"); ("inv_b", 1, "complement B"); ("chain", 1, "continue CS"); ("w", 4, "bits compared (0: 16)") ]
  | Run_op 4 -> [ ("a", rb, "low word of the window (A+1):A"); d; ("k", 4, "right shift"); ("lo", 4, "lowest bit kept"); ("w", 4, "bits kept: [lo, w) (0: 16)"); ("accum", 1, "OR into ACC"); inv "the window" ]
  | Run_op 5 ->
      [ ("a", rb, "low word of the source (A+1):A"); ("b", rb, "amount register (>= 32: 0)"); d; w; ("left", 1, "shift left"); ("hi", 1, "the result's high word"); ("one", 1, "the source is 0:A") ]
  | Run_op 6 -> [ a; b; d; ("prg", 1, "sel: PR >= C's value (else the condition C)"); ("inv_a", 1, "complement A"); ("inv_b", 1, "complement B"); w ]
  | Run_op 7 -> [ a; d; ("k", 4, "bit"); ("v", cb, "the bit's value") ]
  | Run_op 8 -> [ a; f; ("k", 4, "bit"); inv "the bit" ]
  | Run_op 9 -> [ a; b; d; inv "A (PR's value)"; ("w", 4, "PR's bits (0: 16)") ]
  | Run_op 10 -> [ f; ("x", sb, "source x"); ("y", sb, "source y"); ("lut", 8, "bit 4z+2x+y") ]
  | Run_op 11 ->
      [
        ("d", lb, "destination (FL: flag)");
        ("fl", 1, "d is a flag: bit k");
        ("ch", chb, "from_host channel");
        ("j", 4, "entry of the word");
        ("last", 1, "remove the word");
        ("wait", 1, "wait for a whole word");
        ("k", 4, "right shift");
        w;
      ]
  | Run_op 12 ->
      [ ("a", lb, "source (FL: flag)"); ("fl", 1, "a is a flag"); ("ch", chb, "to_host channel"); ("j", 4, "entry of the word"); ("last", 1, "the word is complete"); inv "A" ]
  | Run_op 13 -> [ ("pin", clog2 p.pins, "local pin"); ("level", 2, "0 low, 1 high, 2 released") ]
  | Imm_op 1 -> [ imm; a; d; w; ("cin", 2, "carry in: 0, 1, CY"); ("inv_a", 1, "complement A") ]
  | Imm_op 2 -> [ imm; a; d; w; ("lut", 4, "bit 2a+b") ]
  | Imm_op 3 -> [ imm; a; ("f", fb, "destination flag (none: chain word)"); ("kind", 2, "EQ LT GT"); ("neg", 1, "F := ~CS"); ("chain", 1, "continue CS") ]
  | Imm_op 6 -> [ imm; a; d; sel ]
  | Imm_op 9 -> [ imm; a; d; inv "A (PR's value)"; ("w", 4, "PR's bits (0: 16)") ]
  | Imm_op 12 -> [ imm; ("ch", chb, "to_host channel"); ("j", 4, "entry of the word"); ("last", 1, "the word is complete") ]
  | Timed_word ->
      [
        ("c", cb, "condition (FALSE: hold)");
        ("ts", 1, "length from registers");
        ("to", to_bits p, "TS=0: cycles (0 none); TS=1: floor:two:r");
        ("e", rb, "elapsed destination (ZERO: none)");
        ("ew", ew_bits, "elapsed width - 1");
        ("cont", 1, "continues the TIMED word before");
      ]
  | Item_kind 0 ->
      [
        ("r", lb, "register (FL: flag)");
        ("fl", 1, "r and into are flags");
        ("len", 8, "bits");
        ("x", rb, "count register (ZERO: N)");
        ("n", 8, "constant count + 1 (0: all)");
        ("ct", 1, "count: what the DATA before left");
        ("into", lb, "readback destination (none: all 1s, or ZERO)");
        inv "the sent value";
      ]
  | Item_kind 1 -> [ ("value", 16, "pattern"); ("len", 4, "bits - 1"); ("reps", 8, "repeats - 1"); ("expect", 1, "compare") ]
  | Item_kind 2 -> [ ("x", rb, "count register (ZERO: n)"); ("n", 16, "bits") ]
  | Item_kind 3 ->
      [
        ("ch", chb, "channel");
        ("else", 1, "over/underrun is a leaf event");
        ("x", rb, "words register (ZERO: n)");
        ("n", 16, "words");
        ("into_en", 1, "push what a loser reads");
        ("into", chb, "to_host channel for that");
      ]
  | Item_kind 4 ->
      [
        ("ch", chb, "to_host channel");
        ("else", 1, "overrun is a leaf event");
        ("hd", 1, "header: a run word loading UD, T = the until end's next");
        ("until", cb, "ends the transfer");
        ("count", rb, "words read: register");
        ("cw", 4, "count width - 1");
        ("ok", fb, "crc ok flag (all 1s: none)");
      ]
  | Item_kind 5 -> [ ("par", 1, "parity, not the CRC"); ("ok", fb, "match flag (all 1s: none)") ]
  | Item_kind 6 ->
      [ ("pattern", 16, "pattern"); ("len", 4, "bits - 1"); ("x", rb, "bound register (ZERO: n)"); ("two", 1, "bound in x, x+1"); ("n", hunt_n_bits, "bound in bits + 1 (0: none)") ]
  | Run_op o | Imm_op o -> err "op %d: none" o
  | Item_kind k -> err "item kind %d: none" k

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
  if p.rf_words < 1 || p.rf_words + specials p > 1 lsl p.reg_bits then
    err "rf_words %d + %d specials: more than %d-bit registers hold" p.rf_words (specials p) p.reg_bits;
  if p.pc_bits < 8 then err "pc_bits %d: at least 8 (FAIL's error index)" p.pc_bits;
  if p.on_sets < 1 then err "on_sets %d: at least 1" p.on_sets;
  if p.elapsed_bits > 1 lsl ew_bits then err "elapsed_bits %d: EW holds %d" p.elapsed_bits (1 lsl ew_bits);
  List.iter
    (fun (what, c) -> if c < 1 then err "%s %d: at least 1" what c)
    [
      ("pins", p.pins);
      ("lines", p.lines);
      ("slots", p.slots);
      ("stables", p.stables);
      ("on_entries", p.on_entries);
      ("channels", p.channels);
      ("contexts", p.contexts);
      ("transactions", p.transactions);
      ("copies", p.copies);
      ("queue", p.queue);
    ];
  if floor_bits p < 1 then err "TIMED: no room for a floor";
  if 1 lsl cond_bits p < mux_cases then err "cond_bits %d: MUX's PR >= k holds k < %d, a mux of %d cases needs %d" (cond_bits p) (1 lsl cond_bits p) mux_cases (mux_cases - 1);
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

(* A register read as an operand: the RF, ZERO or PR. *)
let rd p what r =
  ignore what;
  reg_index p r

(* An RF word, and [n] words from it (a pair: the low word even). *)
let rf p what ?(n = 1) r =
  match r with
  | R i ->
      if n = 2 && i land 1 = 1 then err "%s: a pair starts at an even register, not r%d" what i;
      if i + n > p.rf_words then err "%s: r%d..r%d past the RF (%d words)" what i (i + n - 1) p.rf_words;
      reg_index p r
  | _ -> err "%s: an RF word" what

let msel_value p = function
  | By c -> cond_value p c
  | Pr_ge k ->
      if k < 0 || k >= 1 lsl cond_bits p then err "Pr_ge %d" k;
      (1 lsl cond_bits p) lor k

let msel_of p v = if (v lsr cond_bits p) land 1 = 1 then Pr_ge (v land ((1 lsl cond_bits p) - 1)) else By (cond_of_value p v)

let loc_values p ~read = function
  | Reg r -> ((if read then rd p "loc" r else reg_index p r), 0)
  | Flg f -> (flag_index p (Some f), 1)

let amount_values p = function
  | N n -> (top p, n)
  | In Zero -> err "a count in ZERO: use N 0"
  | In r -> (rf p "count" r, 0)

let head_values p h =
  if h.mid < 0 || h.mid > p.on_sets then err "mid %d: %d sets" h.mid p.on_sets;
  [ ("nx", code nx_codes h.nx); ("t", h.t); ("mid", h.mid) ]

let cmp_flag p f = flag_index p f

let op_values p op =
  let r = rd p "operand" and d = reg_index p in
  match op with
  | Nop -> []
  | Add { d = x; a; b; w; cin; inv_a; inv_b } ->
      [ ("d", d x); ("a", r a); ("b", r b); ("w", w4 "add" w); ("cin", code cin_codes cin); ("inv_a", b2i inv_a); ("inv_b", b2i inv_b) ]
  | Logic { d = x; a; b; w; lut } -> [ ("d", d x); ("a", r a); ("b", r b); ("w", w4 "logic" w); ("lut", lut) ]
  | Cmp { f; a; b; kind; neg; inv_b; chain; w } ->
      [ ("f", cmp_flag p f); ("a", r a); ("b", r b); ("kind", code cmp_codes kind); ("neg", b2i neg); ("inv_b", b2i inv_b); ("chain", b2i chain); ("w", w4 "cmp" w) ]
  | Fsh { d = x; a; k; lo; w; accum; inv } ->
      let hi = w4 "fsh" w in
      if lo < 0 || lo >= (if hi = 0 then 16 else hi) then err "FSH: bits [%d, %d) are empty" lo w;
      [ ("d", d x); ("a", r a); ("k", k); ("lo", lo); ("w", hi); ("accum", b2i accum); ("inv", b2i inv) ]
  | Fshp { d = x; a; b; w; left; hi; one } ->
      [ ("d", d x); ("a", r a); ("b", r b); ("w", w4 "fshp" w); ("left", b2i left); ("hi", b2i hi); ("one", b2i one) ]
  | Mux { d = x; a; b; pr; inv_a; inv_b; w } ->
      [ ("d", d x); ("a", r a); ("b", r b); ("prg", b2i (pr <> None)); ("inv_a", b2i inv_a); ("inv_b", b2i inv_b); ("w", w4 "mux" w) ]
  | Bset { d = x; a; k; c } -> [ ("d", d x); ("a", r a); ("k", k); ("v", cond_value p c) ]
  | Btst { f; a; k; inv } -> [ ("f", flag_index p (Some f)); ("a", r a); ("k", k); ("inv", b2i inv) ]
  | Sel { d = x; a; b; inv; w } -> [ ("d", d x); ("a", r a); ("b", r b); ("inv", b2i inv); ("w", w4 "sel" w) ]
  | Fop { f; x; y; lut } -> [ ("f", flag_index p (Some f)); ("x", source_index p x); ("y", source_index p y); ("lut", lut) ]
  | Pop { d = x; ch; j; last; wait; k; w } ->
      let x, fl = loc_values p ~read:false x in
      [ ("d", x); ("fl", fl); ("ch", ch); ("j", j); ("last", b2i last); ("wait", b2i wait); ("k", k); ("w", w4 "pop" w) ]
  | Push { a; ch; j; last; inv } ->
      let a, fl = loc_values p ~read:true a in
      [ ("a", a); ("fl", fl); ("ch", ch); ("j", j); ("last", b2i last); ("inv", b2i inv) ]
  | Drv { pin; level } -> [ ("pin", pin); ("level", code level_codes level) ]

let iop_values p op =
  let r = rd p "operand" and d = reg_index p in
  match op with
  | Iadd { d = x; a; imm; w; cin; inv_a } -> [ ("d", d x); ("a", r a); ("imm", imm); ("w", w4 "add" w); ("cin", code cin_codes cin); ("inv_a", b2i inv_a) ]
  | Ilogic { d = x; a; imm; w; lut } -> [ ("d", d x); ("a", r a); ("imm", imm); ("w", w4 "logic" w); ("lut", lut) ]
  | Icmp { f; a; imm; kind; neg; chain } -> [ ("f", cmp_flag p f); ("a", r a); ("imm", imm); ("kind", code cmp_codes kind); ("neg", b2i neg); ("chain", b2i chain) ]
  | Imux { d = x; a; imm; sel } -> [ ("d", d x); ("a", r a); ("imm", imm); ("sel", msel_value p sel) ]
  | Isel { d = x; a; imm; inv; w } -> [ ("d", d x); ("a", r a); ("imm", imm); ("inv", b2i inv); ("w", w4 "sel" w) ]
  | Ipush { imm; ch; j; last } -> [ ("imm", imm); ("ch", ch); ("j", j); ("last", b2i last) ]

let timed_values p { c; len; elapsed; cont } =
  let ts, to_ =
    match len with
    | Cycles n -> (0, n)
    | From { r; two; floor } ->
        let rb = p.reg_bits in
        if floor < 0 || floor >= 1 lsl floor_bits p then err "TIMED floor %d: %d bits (a larger one: a chain)" floor (floor_bits p);
        (1, rf p "TIMED length" ~n:(if two then 2 else 1) r lor (b2i two lsl rb) lor (floor lsl (rb + 1)))
  in
  let e, ew =
    match elapsed with
    | None -> (top p, 0)
    | Some (r, w) ->
        if w < 1 || w > p.elapsed_bits then err "~elapsed: width %d, 1..%d" w p.elapsed_bits;
        (rf p "~elapsed" ~n:(if w > 16 then 2 else 1) r, w - 1)
  in
  [ ("c", cond_value p c); ("ts", ts); ("to", to_); ("e", e); ("ew", ew); ("cont", b2i cont) ]

let item_values p { rc; rx; hs; st; payload } =
  let common = [ ("kind", kind_code payload); ("rc", rc); ("rx", b2i rx); ("hs", b2i hs); ("st", code start_codes st) ] in
  let flag_opt = flag_index p in
  let specific =
    match payload with
    | Data { src; len; count; into; inv } ->
        if len < 1 || len > 255 then err "DATA: %d bits, 1..255" len;
        let words = (len + 15) / 16 in
        let r, fl =
          match src with
          | Flg f ->
              if len <> 1 then err "DATA of a flag: 1 bit, not %d" len;
              (flag_index p (Some f), 1)
          | Reg r -> ((if words > 1 then rf p "DATA" ~n:words r else rd p "DATA" r), 0)
        in
        let into =
          match into, src with
          | None, Flg _ -> flag_none p
          | None, Reg _ -> top p
          | Some (Flg f), Flg _ -> flag_index p (Some f)
          | Some (Reg x), Reg _ -> rf p "DATA ~into" ~n:words x
          | Some _, _ -> err "DATA ~into: a flag for a flag, a register for a register"
        in
        let x, n, ct =
          match count with
          | All -> (top p, 0, 0)
          | Upto Zero -> err "DATA count in ZERO"
          | Upto x -> (rf p "DATA count" x, 0, 0)
          | Fixed k ->
              if k < 0 || k >= len then err "DATA: a constant count %d, 0..%d (more: all)" k (len - 1);
              (top p, k + 1, 0)
          | Rest -> (top p, 0, 1)
        in
        [ ("r", r); ("fl", fl); ("len", len); ("x", x); ("n", n); ("ct", ct); ("into", into); ("inv", b2i inv) ]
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
    | Until { ch; has_else; header; until; count_to; count_w; ok } ->
        if count_w < 1 || count_w > 16 then err "UNTIL: count width %d, 1..16" count_w;
        [
          ("ch", ch);
          ("else", b2i has_else);
          ("hd", b2i header);
          ("until", cond_value p until);
          ("count", (match count_to with Zero -> top p | r -> rf p "UNTIL count" r));
          ("cw", count_w - 1);
          ("ok", flag_opt ok);
        ]
    | Check { parity; ok } -> [ ("par", b2i parity); ("ok", flag_opt ok) ]
    | Hunt { pattern; len; bound } ->
        if len < 1 || len > 16 then err "HUNT: %d bits, 1..16" len;
        let x, two, n =
          match bound with
          | Unbounded -> (top p, 0, 0)
          | Bits n ->
              if n < 0 || n > (1 lsl hunt_n_bits) - 2 then err "HUNT bound %d: 0..%d (else a register)" n ((1 lsl hunt_n_bits) - 2);
              (top p, 0, n + 1)
          | Within { r; two } -> (rf p "HUNT bound" ~n:(if two then 2 else 1) r, b2i two, 0)
        in
        [ ("pattern", pattern); ("len", len - 1); ("x", x); ("two", two); ("n", n) ]
  in
  common @ specific

let body_values p = function
  | Run { c; dl; inf; op } ->
      let cv =
        match op with
        | Mux { pr = Some k; _ } ->
            if c <> { inv = false; src = False } then err "MUX on PR >= %d: C holds k (give C = FALSE)" k;
            if k < 0 || k >= 1 lsl cond_bits p then err "MUX: PR >= %d: C holds 0..%d" k ((1 lsl cond_bits p) - 1);
            k
        | _ -> cond_value p c
      in
      [ ("op", op_code op); ("c", cv); ("dl", dl); ("inf", b2i inf) ] @ op_values p op
  | Imm { dl; inf; op } -> [ ("op", iop_code op); ("dl", dl); ("inf", b2i inf) ] @ iop_values p op
  | Timed t -> timed_values p t
  | Item i -> item_values p i

let leaf_event = function
  | Item
      {
        payload =
          ( Const { expect = true; _ }
          | Stream { has_else = true; _ }
          | Until { has_else = true; header = false; _ }
          | Hunt { bound = Bits _ | Within _; _ } );
        _;
      } ->
      true
  | _ -> false

(* What NX each format allows, and where MID may be (section 2). *)
let check_word w =
  let header = match w.body with Item { payload = Until { header = true; _ }; _ } -> true | _ -> false in
  (match w.body with Item { st = Some _; _ } when header -> err "an UNTIL header is a run word, not a START" | _ -> ());
  let ok =
    match w.body, w.head.nx with
    | Run _, _ -> true
    | Imm _, nx -> nx <> Br
    | Timed _, (Seq | Br | Jmp | Call | Ret) -> true
    | Item _, Seq -> not header
    | Item _, Next -> header
    | Item _, Ret -> not header
    | Item _, Br -> leaf_event w.body
    | Item _, (Jmp | Call) -> not (leaf_event w.body || header)
    | _ -> false
  in
  if not ok then err "NX %d not allowed on this word" (code nx_codes w.head.nx);
  let no_set =
    match w.body with
    | Run { inf = true; _ } | Imm { inf = true; _ } | Timed { cont = true; _ } -> true
    | Item { st = None; payload = Until { header = true; _ }; _ } -> false
    | Item { st = None; _ } -> true
    | _ -> false
  in
  if no_set && w.head.mid <> 0 then err "MID on a word that is not a step's first"

let u_of = function Run _ -> u_run | Imm _ -> u_imm | Timed _ -> u_timed | Item _ -> u_item

let encode p w =
  check_word w;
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
    | 0 -> if sel < Array.length op_names then Run_op sel else err "RUN op %d" sel
    | 1 -> if List.mem sel imm_ops then Imm_op sel else err "IMM op %d" sel
    | 2 -> Timed_word
    | _ -> if sel < Array.length kind_names then Item_kind sel else err "item kind %d" sel
  in
  let l = layout p shape in
  let get name = read x (List.find (fun f -> f.name = name) l) in
  let reg name = reg_of_index p (get name) in
  let bool name = get name = 1 in
  let flag name = Option.get (flag_of_index p (get name)) in
  let flag_opt name = flag_of_index p (get name) in
  let head = { nx = of_code "nx" nx_codes (get "nx"); t = get "t"; mid = get "mid" } in
  let loc name = if bool "fl" then Flg (flag name) else Reg (reg name) in
  let amount () = if get "x" = top p then N (get "n") else In (reg "x") in
  let body =
    match shape with
    | Run_op o ->
        let d () = reg "d" and a () = reg "a" and b () = reg "b" and w () = width16 (get "w") in
        let op =
          match o with
          | 0 -> Nop
          | 1 -> Add { d = d (); a = a (); b = b (); w = w (); cin = of_code "cin" cin_codes (get "cin"); inv_a = bool "inv_a"; inv_b = bool "inv_b" }
          | 2 -> Logic { d = d (); a = a (); b = b (); w = w (); lut = get "lut" }
          | 3 ->
              Cmp
                {
                  f = flag_opt "f";
                  a = a ();
                  b = b ();
                  kind = of_code "cmp" cmp_codes (get "kind");
                  neg = bool "neg";
                  inv_b = bool "inv_b";
                  chain = bool "chain";
                  w = w ();
                }
          | 4 -> Fsh { d = d (); a = a (); k = get "k"; lo = get "lo"; w = w (); accum = bool "accum"; inv = bool "inv" }
          | 5 -> Fshp { d = d (); a = a (); b = b (); w = w (); left = bool "left"; hi = bool "hi"; one = bool "one" }
          | 6 -> Mux { d = d (); a = a (); b = b (); pr = (if bool "prg" then Some (get "c") else None); inv_a = bool "inv_a"; inv_b = bool "inv_b"; w = w () }
          | 7 -> Bset { d = d (); a = a (); k = get "k"; c = cond_of_value p (get "v") }
          | 8 -> Btst { f = flag "f"; a = a (); k = get "k"; inv = bool "inv" }
          | 9 -> Sel { d = d (); a = a (); b = b (); inv = bool "inv"; w = w () }
          | 10 -> Fop { f = flag "f"; x = source_of_index p (get "x"); y = source_of_index p (get "y"); lut = get "lut" }
          | 11 -> Pop { d = loc "d"; ch = get "ch"; j = get "j"; last = bool "last"; wait = bool "wait"; k = get "k"; w = w () }
          | 12 -> Push { a = loc "a"; ch = get "ch"; j = get "j"; last = bool "last"; inv = bool "inv" }
          | _ -> Drv { pin = get "pin"; level = of_code "level" level_codes (get "level") }
        in
        let c = match op with Mux { pr = Some _; _ } -> { inv = false; src = False } | _ -> cond_of_value p (get "c") in
        Run { c; dl = get "dl"; inf = bool "inf"; op }
    | Imm_op o ->
        let d () = reg "d" and a () = reg "a" and imm = get "imm" in
        let w () = width16 (get "w") in
        let op =
          match o with
          | 1 -> Iadd { d = d (); a = a (); imm; w = w (); cin = of_code "cin" cin_codes (get "cin"); inv_a = bool "inv_a" }
          | 2 -> Ilogic { d = d (); a = a (); imm; w = w (); lut = get "lut" }
          | 3 -> Icmp { f = flag_opt "f"; a = a (); imm; kind = of_code "cmp" cmp_codes (get "kind"); neg = bool "neg"; chain = bool "chain" }
          | 6 -> Imux { d = d (); a = a (); imm; sel = msel_of p (get "sel") }
          | 9 -> Isel { d = d (); a = a (); imm; inv = bool "inv"; w = w () }
          | _ -> Ipush { imm; ch = get "ch"; j = get "j"; last = bool "last" }
        in
        Imm { dl = get "dl"; inf = bool "inf"; op }
    | Timed_word ->
        let rb = p.reg_bits in
        let v = get "to" in
        let len =
          if bool "ts" then From { r = reg_of_index p (v land ((1 lsl rb) - 1)); two = (v lsr rb) land 1 = 1; floor = v lsr (rb + 1) } else Cycles v
        in
        let elapsed = match reg "e" with Zero -> None | r -> Some (r, get "ew" + 1) in
        Timed { c = cond_of_value p (get "c"); len; elapsed; cont = bool "cont" }
    | Item_kind k ->
        let payload =
          match k with
          | 0 ->
              let fl = bool "fl" in
              let into =
                if fl then Option.map (fun f -> Flg f) (flag_of_index p (get "into"))
                else if get "into" = top p then None
                else Some (Reg (reg "into"))
              in
              let count =
                if bool "ct" then Rest else if get "x" <> top p then Upto (reg "x") else if get "n" <> 0 then Fixed (get "n" - 1) else All
              in
              Data { src = loc "r"; len = get "len"; count; into; inv = bool "inv" }
          | 1 -> Const { value = get "value"; len = get "len" + 1; reps = get "reps" + 1; expect = bool "expect" }
          | 2 -> Skip (amount ())
          | 3 -> Stream { ch = get "ch"; has_else = bool "else"; words = amount (); into = (if bool "into_en" then Some (get "into") else None) }
          | 4 ->
              Until
                {
                  ch = get "ch";
                  has_else = bool "else";
                  header = bool "hd";
                  until = cond_of_value p (get "until");
                  count_to = reg "count";
                  count_w = get "cw" + 1;
                  ok = flag_opt "ok";
                }
          | 5 -> Check { parity = bool "par"; ok = flag_opt "ok" }
          | _ ->
              let bound =
                if get "x" <> top p then Within { r = reg "x"; two = bool "two" } else if get "n" = 0 then Unbounded else Bits (get "n" - 1)
              in
              Hunt { pattern = get "pattern"; len = get "len" + 1; bound }
        in
        Item { rc = get "rc"; rx = bool "rx"; hs = bool "hs"; st = of_code "st" start_codes (get "st"); payload }
  in
  let w = { head; body } in
  check_word w;
  w

(* ------------------------------------------------------------------ *)
(* Printing                                                            *)
(* ------------------------------------------------------------------ *)

let sp = Printf.sprintf

let show_reg = function
  | R i -> sp "r%d" i
  | Zero -> "zero"
  | Pr -> "pr"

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
let show_msel = function By c -> show_cond c | Pr_ge k -> sp "pr>=%d" k
let name table x = List.assoc x table
let nx_name = name [ (Seq, "seq"); (Next, "next"); (Jmp, "jmp"); (Br, "br"); (Call, "call"); (Ret, "ret"); (Done, "done"); (Fail, "fail") ]
let cin_name = name [ (C0, "0"); (C1, "1"); (Cy, "cy") ]
let cmp_name = name [ (Eq, "eq"); (Lt, "lt"); (Gt, "gt") ]
let level_name = name [ (Low, "low"); (High, "high"); (Released, "released") ]
let show_amount = function N n -> string_of_int n | In r -> show_reg r
let show_opt f = function None -> "-" | Some x -> f x
let flagname f = sp "f%d" f
let tilde b = if b then "~" else ""

let show_op = function
  | Nop -> "nop"
  | Add { d; a; b; w; cin; inv_a; inv_b } -> sp "add %s := %s%s + %s%s + %s /%d" (show_reg d) (tilde inv_a) (show_reg a) (tilde inv_b) (show_reg b) (cin_name cin) w
  | Logic { d; a; b; w; lut } -> sp "logic %s := lut%x(%s, %s) /%d" (show_reg d) lut (show_reg a) (show_reg b) w
  | Cmp { f; a; b; kind; neg; inv_b; chain; w } ->
      sp "cmp %s := %s%s %s %s%s%s /%d" (show_opt flagname f) (tilde neg) (show_reg a) (cmp_name kind) (tilde inv_b) (show_reg b) (if chain then " chain" else "") w
  | Fsh { d; a; k; lo; w; accum; inv } ->
      sp "fsh %s := %s%s(%s+1:%s) >> %d [%d,%d)" (show_reg d) (if accum then "acc | " else "") (tilde inv) (show_reg a) (show_reg a) k lo w
  | Fshp { d; a; b; w; left; hi; one } ->
      sp "fshp %s := (%s:%s) %s %s, %s /%d" (show_reg d) (if one then "0" else show_reg a ^ "+1") (show_reg a) (if left then "<<" else ">>")
        (show_reg b) (if hi then "hi" else "lo") w
  | Mux { d; a; b; pr; inv_a; inv_b; w } ->
      sp "mux %s := %s ? %s%s : %s%s /%d" (show_reg d) (match pr with Some k -> sp "pr>=%d" k | None -> "c") (tilde inv_a) (show_reg a) (tilde inv_b) (show_reg b) w
  | Bset { d; a; k; c } -> sp "bset %s := %s[%d] <- %s" (show_reg d) (show_reg a) k (show_cond c)
  | Btst { f; a; k; inv } -> sp "btst f%d := %s%s[%d]" f (tilde inv) (show_reg a) k
  | Sel { d; a; b; inv; w } -> sp "sel pr := %s%s /%d; %s := %s" (tilde inv) (show_reg a) w (show_reg d) (show_reg b)
  | Fop { f; x; y; lut } -> sp "fop f%d := lut%02x(%s, %s, c)" f lut (show_src x) (show_src y)
  | Pop { d; ch; j; last; wait; k; w } ->
      sp "pop %s := ch%d[%d+1:%d] >> %d /%d%s%s" (show_loc d) ch j j k w (if wait then " wait" else "") (if last then " last" else "")
  | Push { a; ch; j; last; inv } -> sp "push ch%d[%d] := %s%s%s" ch j (tilde inv) (show_loc a) (if last then " last" else "")
  | Drv { pin; level } -> sp "drv pin%d %s" pin (level_name level)

let show_iop = function
  | Iadd { d; a; imm; w; cin; inv_a } -> sp "add %s := %s%s + 0x%x + %s /%d" (show_reg d) (tilde inv_a) (show_reg a) imm (cin_name cin) w
  | Ilogic { d; a; imm; w; lut } -> sp "logic %s := lut%x(%s, 0x%x) /%d" (show_reg d) lut (show_reg a) imm w
  | Icmp { f; a; imm; kind; neg; chain } ->
      sp "cmp %s := %s%s %s 0x%x%s" (show_opt flagname f) (tilde neg) (show_reg a) (cmp_name kind) imm (if chain then " chain" else "")
  | Imux { d; a; imm; sel } -> sp "mux %s := %s ? 0x%x : %s" (show_reg d) (show_msel sel) imm (show_reg a)
  | Isel { d; a; imm; inv; w } -> sp "sel pr := %s%s /%d; %s := 0x%x" (tilde inv) (show_reg a) w (show_reg d) imm
  | Ipush { imm; ch; j; last } -> sp "push ch%d[%d] := 0x%x%s" ch j imm (if last then " last" else "")

let show_payload = function
  | Data { src; len; count; into; inv } ->
      sp "data %s%s /%d%s%s" (tilde inv) (show_loc src) len
        (match count with All -> "" | Upto r -> " upto " ^ show_reg r | Fixed k -> sp " upto %d" k | Rest -> " rest")
        (match into with None -> "" | Some l -> " into " ^ show_loc l)
  | Const { value; len; reps; expect } -> sp "%s 0x%x /%d x%d" (if expect then "expect" else "reserved") value len reps
  | Skip n -> "skip " ^ show_amount n
  | Stream { ch; has_else; words; into } ->
      sp "stream ch%d words %s%s%s" ch (show_amount words) (if has_else then " else" else "") (match into with None -> "" | Some c -> sp " into ch%d" c)
  | Until { ch; has_else; header; until; count_to; count_w; ok } ->
      sp "until%s ch%d %s count %s/%d ok %s%s" (if header then " header" else "") ch (show_cond until) (show_reg count_to) count_w (show_opt flagname ok)
        (if has_else then " else" else "")
  | Check { parity; ok } -> sp "check %s ok %s" (if parity then "parity" else "crc") (show_opt flagname ok)
  | Hunt { pattern; len; bound } ->
      sp "hunt 0x%x /%d within %s" pattern len
        (match bound with Unbounded -> "-" | Bits n -> string_of_int n | Within { r; two } -> show_reg r ^ if two then ":+1" else "")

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

let show w = sp "%s | %s t %d set %d" (show_body w.body) (nx_name w.head.nx) w.head.t w.head.mid
