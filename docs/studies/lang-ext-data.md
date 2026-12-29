# lang-ext F3 (data): semantics decided, and the barrel lowering plan

Status: F3 as built on branch lang-ext-data (to be merged into lang-ext.md).
Exact semantics are in dsl/src/proto.mli; this note gives what was decided
beyond the draft table and how a later job lowers each construct to the
barrel (hw/src/bisa.ml ISA A/B, docs/studies/barrel-study.md). The barrel
target refuses F3 processes today (`Ir.extensions`: "feed", "checksum",
"peek", "commit", "stream ~keep", "table ...", "repeat", "shared var ...").

## Semantics decided

| construct | decision |
|---|---|
| accumulator state | a var of `width` bits named as the accumulator (`Interp.read` reads it), 0 at reset, kept across frames, transfers and transactions until `reset`; owned by one process |
| crc_acc | steps per data bit, as `crc` (no reflection; `xor_out` only in `value`/`checksum`) |
| sum_acc | a word's bits are taken in the line's bit order (as a `field` of `word` bits), added as its last bit comes; `Add_carry` adds the carry out back in (end-around) |
| what a feed gets | the data bits as this side takes them, in wire order: sent bits; read bits; by_receiver bits inside the feed; after an arbitration loss the bits read. Not chars start/parity/stop bits, not stuff bits. A `crc`'s own bits inside a feed are fed; so is another accumulator's `checksum` |
| feed rules | not over a `skip`; not around a feed or checksum of the same accumulator; a sum's items are whole words on every path (data bits: the items without stuffing and character framing) |
| checksum | sends `value acc`: a CRC's x^(w-1) first, a sum's as a field in line order; the reader compares, `~ok` gets the match, `~else_` runs after its last bit; a reader needs one |
| peek | `~at` a constant below the depth, or a register; counts words kept by `~keep`; waits as `pop` (a timed step) until there are `at + 1` words |
| keep | a kept stream's frame leaves the words it took (kept = max(kept, taken)); in a frame with a kept stream on a FIFO, every take of that FIFO keeps; a plain stream's frame removes all it took, kept ones included (kept -= taken); `pop` removes the head (kept -= 1); `commit` removes the kept words; `has_data`, `has_room`, `peek` and the host's `level` count kept words; kept words stay across transactions; a cut, `~else_` or a lost arbitration keeps nothing new (as before: the words stay, unread) |
| tables | `table` constants (shared by processes); `array` a var array (one process; 0 at reset); `array ~host:true` written by the host while idle (`Interp.write_elt`), read-only to the process; `Interp.read_elt` reads any; any index width; past the end reads 0, a store past the end does nothing |
| loop | count: a constant or a register (at most 20 bits) read as the loop starts; `~index` a var wide enough for n - 1, set before each pass, kept after; no transfer, hold, wait, machine, goto, drive (or Timed) inside; `pop`, `peek`, `branch`, `fail` allowed |
| shared | a var of the program: at most one instance stores into it (`program` checks, naming both); its writer sees its stores at once, every other engine from the cycle after (the interpreter applies the stores after all engines step); watched only by `wait` (not `~on`, `stable`, `stream ~until`); read in expressions and branches; no field reads into it (a frame stores only vars and results) |

Engine-target costs (proto.ml; conservative, so `Declare.process` accepts
them): an `Index` is a mux of the elements (`(len-1) * chunks elt + 1` +
the index's ops); a store tests and stores each element (`ops i + ops v +
len * (1 + chunks elt)`); a loop costs `1 + ops count` plus, per pass of the
most the count allows, its body's longest run + 2 (+1 with an index);
peek is a pop that does not take; commit 1. Needs: var and host arrays
count `len * chunks elt` register words, constant tables `len * chunks
elt` program words; a sum's feed a register word for its word; a crc_acc
a CRC config (and the CRC unit's speed rule); a shared var a register word
of each process using it.

## Barrel lowering plan

### Accumulators

- State: a register (a pair r(2k):r(2k+1) above 16 bits, as CRC-32) while
  a frame runs, spilled to the thread's data page (`ST`) at the end of each
  transfer and loaded (`LD`) at the next feed: the state is a var, so its
  page slot is its home. `reset` is `LDI`/`ST`; `value` an `XOR` imm with
  `xor_out` (`Ilogic`).
- crc_acc: the existing CRC op (`CRC rd, rb, n, poly`), n bits of each word
  as the frame's software moves it to or from the port (`OUT`/`IN`), the
  poly in the chip's 4-entry table (one entry per distinct (width, poly);
  the barrel's existing crc region code, with init from the page instead
  of an immediate). Bits a feed does not cover (an ACK slot, chars
  framing, stuff bits) are not stepped: software framing already handles
  them separately from the data bits.
- sum_acc: per word an `ADD` (`Add`), `ADD` then `ADDC rd, rd, #0` (`Add_carry`:
  the end-around carry), or `XOR` (`Xor`), on the word as `IN` returns it
  (MSB- or LSB-first is the port's; a word narrower than the sum is
  masked with `AND` imm). A feed over a field wider than the sum's word
  splits it with `EXT`.
- checksum: send: `value` into a register, `OUT` its width; read: `IN`,
  `CMP` with `value`, `SET` into ok / branch to `~else_`.
- Barrel_model: a feed adds per word the CRC op's or the ALU op's slot
  cycles to the frame's bit budget (the existing crc accounting), plus the
  LD/ST at transfer start/end; no new op.

### peek

- From the channel's ring in the data SRAM: `LDX rd, [rh + i]` with rh the
  channel's head address and the ring's wrap. Needs (ISA): a way to read a
  channel's head pointer and count (`CHP rd, ch` / a `PSTAT`-like `CSTAT`)
  or a POP flag "do not remove" with an index (`POP rd, ch, peek, ri`). The
  latter is one op and keeps ring layout private to the channel unit:
  preferred. Waiting: `CHK`-style threshold event (channel data >= i + 1,
  the existing `THR` event source) then the read.
- Barrel_model: a peek as a POP's cost (+1 for a run-time index).

### stream ~keep and commit

- The channel unit gets a read cursor separate from the head: a kept
  stream's POPs read at the cursor and advance it; the frame's end sets
  kept = max(kept, cursor) instead of moving the head; `commit` (new op
  `CCOMMIT ch`, or a `POP` flag) moves the head by kept; a plain frame moves
  the head by its takes. `has_data`/room count from the head (kept words
  included), as today.
- Today's barrel streams already take at a cursor and remove at the frame
  end (the engine's "taken" rule); keep only changes which pointer the end
  moves, so the RTL change is in bchan.ml's end-of-frame commit and one
  op. Host image: none.
- Barrel_model: no cost change (commit: 1 op).

### Tables and arrays

- Constant tables: in the data SRAM (loaded with the image, as the
  thread pages are), read with `LDX rd, [ri + base]`; an index past the
  end must read 0: a `CMP`/`BLTUI` guard before the LDX, or pad the table
  to the index's range when that is small (index width <= 4: pad to 16).
- Var arrays: in the thread's page; reads `LDX`, stores need an indexed
  store (ISA: `STX rs, [ra + imm]`, the M format with ST's write path:
  new) with the same bound guard (a store past the end does nothing).
- Host arrays: in the host-visible part of the data SRAM (port B), at an
  address the image gives (hw/src/bhost.ml: a table of array base,
  element width and length per thread); the host writes them while the
  thread is idle as it writes params. Elements over 16 bits are
  consecutive words, read with two LDX.
- Barrel_model: LDX/STX cost as LD/ST; the guard as a branch; the data
  SRAM budget (`sram_words`) gains the arrays' words.

### loop

- A counted branch: the count into a register (`LDI` or `LD`), the index
  (if any) a register or page slot set to 0, then the body, `ADD` the
  index, `SUB` the count, `B NZ` back. Bounded by the count, so the model's
  worst case is the passes the count allows times the body (as the engine
  checker does). No new op.
- Barrel_model: a loop node whose cost is `passes * (body + 2..3)`; the
  checker's rule that a loop takes time does not apply to it.

### Shared vars

- At absolute data-SRAM addresses outside any thread page (allocated by
  the layout for the program, not the process); the writer `ST`s, readers
  `LD`. One writer (the language check), so no locking. Visibility: the
  next instruction of another thread after the store retires, which is at
  least the cycle after: the language's "the cycle after" holds.
- A `wait` on a shared var: the barrel's watch slots read pins and soft
  flags, not memory; so either a poll loop (`LD`, `B`, at the thread's
  slot rate: the wait ends up to one loop later, within the language's
  rule only if the model counts it) or the writer also sets a chip-wide
  soft flag (ISA: `SFLG` today is per thread; a shared soft-flag bank
  readable by every thread's watch slots would make a 1-bit shared var
  exact). Plan: the poll loop first (no RTL change), the flag bank if a
  board needs the latency.
- Barrel_model: a shared read as an LD; a wait on it as a poll loop of
  the thread's issue interval.

### What the ISA, host image and Barrel_model need, in sum

| need | for |
|---|---|
| ISA: `STX` (indexed store) | var arrays |
| ISA: POP flag "peek at index" (or a channel head/count read) | peek |
| ISA + bchan: a separate read cursor, end-of-frame keep, `CCOMMIT` | stream ~keep, commit |
| optional: a chip-wide soft-flag bank | exact `wait` on a 1-bit shared var |
| host image (bhost.ml): constant tables in data SRAM; host-array base/width/length per thread; shared-var addresses | tables, arrays, shared |
| Barrel_model: costs for feed (per word CRC/ALU op), peek, LDX/STX, loop passes, shared LD and poll waits | all |

## Lowered (r4)

Branch r4-lx-data. `Barrel_model.lx_data` = `feed`, `checksum`, `repeat`,
`table ...` (reads, `table store`), `shared var ...`. No ISA, port, cond
or channel RTL change; boards' images unchanged (dsl/examples, dsl/fanout:
`jsc -target barrel-a -emit` identical .img files).

| construct | lowering (compile/barrel_lower.ml) | ops | Barrel_model cost (upper bound) | e2e bench |
|---|---|---|---|---|
| `feed` crc_acc | the state from its var into a register (a pair over 16 bits), shifted to the top on an MSB-first line, pushed on the frame's CRC list (the crc region's `crc_feed`: data bits only, before chars framing, stuffing, coding); after the items shifted down and stored back into its var | LD/MOV, SHL/SHR (pair: SHR SHL OR SHL), CRC per data word, ST | 2 (pair 6) before, 2 (pair 6) after, the CRC's per word | pec (`write_byte`, `checked`, `checked_else`) |
| `feed` sum_acc | the state in a register on the same list (a negative poly index: op, word, width); per fed port word of n bits, each `word`-bit piece added | AND/EXT, ADD (+AND under 16 bits), ADD+ADDC #0 (16 bits) or ADD SHR AND ADD (end-around under 16 bits), XOR | 1 before, 2 after, 5 a piece | sums |
| `checksum` | the value from the var (XOR xor_out), a CRC's MSB first (BREV on an LSB-first line), sent through put_word (fed to the accumulators around it); read: IN, fed, BREV, CMP / CMPC with the value, SET into a register, `~ok` stored from it, `~else_` by BEQI | LD XOR BREV OUT / IN BREV LD XOR CMP SET ST BEQI | 3 a word sent; 4 a word read, + 2 (ok) + 1 (else) | sums, pec |
| `reset` / `value` | plain assignments / expressions over the accumulator's var (proto.ml) | - | - | sums, pec |
| `repeat` | the count into a register (read once), BEQI over 0 passes, the index to all ones then `+1` at each pass's start (so it ends at n - 1), the body, DBNZ. Timing: the body's ops on the path and in the open junction gaps once per pass the count allows (refused past 20000 ops there) | LDI/LD, BEQI, (LDI ST), LD ADD AND ST, DBNZ | 1 + count + (2 + index store), per pass body + 3 + chunks + index store, x passes on the path | groups |
| `table` (constant) | in the LDX table region (Barrel_layout.table_base, the image's tables), one zero element after the last; the index clamped to it (LDI, CMP, SEL on C) unless its range is inside the table; a constant index folded | LDI CMP SEL (ADD) LDX | ops i + 4 + chunks elt | groups (`flags`) |
| `array` (var) | in the thread's page: elements, a zero pad, a trash element; LDX / STX at `Barrel_layout.page_rel` + offset (the image makes it absolute: page * 16 + offset), reads clamped to the pad, stores past the end to the trash (no branch) | LDI CMP SEL (ADD) LDX / STX | read as a table; store ops i + ops v + 4 + chunks elt | groups (`seen`) |
| `array ~host` | as a var array; each element a host reg `name[i]` of the image (kind param), so the host's write_elt / read_elt are reg writes / reads (no bhost change; e2e/interp.ml uses them) | - | - | groups (`groups`) |
| `shared var` | its words at the program's data-SRAM words (after the tables), LD / ST at `Barrel_layout.shared_base` + j (the image makes them page-relative, 10 bits); never promoted; volatile in Barrel_opt (no forwarding, not hoisted before a WAIT); a 1-bit shared var's stores are mirrored into a soft flag (Cond_net.prescan) that the image shares between all the program's threads, so `wait` on it is a condition-unit wait (exact; no poll loop) | LD / ST, PCFGI SFLG | as a var | shared |

Refused (both the compiler and the checker, naming the hardware:
`Barrel_model.lx_asks`, `unlowered_why`):

| construct | why not in software | hardware ask | estimate |
|---|---|---|---|
| `peek` | the ring's head pointer is the channel unit's (bchan.ml); a software copy of the words (POP into the page) would change the host's `level` / room and the FIFO's capacity, which the reference counts | a POP flag `peek` with an index register: read ring word head + i without removing it, blocking until count > i (M format: ra free) | one 10-bit adder + an 11-bit compare on the thread pop path, ~40-60 cells (~1.5k um2) |
| `stream ~keep`, `commit` | the same: kept words must stay counted in the FIFO (host `level`, `has_room`) until `commit` | per channel a kept counter (read cursor) apart from the head: a kept stream's POPs read at head + kept and count it up, a frame end keeps max(kept, taken), `CCOMMIT ch` moves the head by kept and clears it; a plain POP removes from the head (kept -= 1) | 8 x 11 flops + muxes, ~150 cells (~5-7k um2) |

Fixes on the way (v1 lowering, found by the benches):
- inside `chars`, `crc_feed` fed each character's data twice (once per
  character in emit_char / get_char_bits, once by the region): two CRC ops
  a byte. Now once. modbus.img changes (the only board image that does);
  every other board's .img is identical.
- in a send, a bare `by_receiver [ reserved ... ]` (an ACK nothing reads)
  was a pending skip whose IN had no item: the thread hung. Now released
  items (OUT, no flags) as a send's skip. Only that shape (CAN's ACK, a
  branch inside by_receiver, keeps its v1 lowering and image).
- in a receive on a timed (Period) line, a bare `by_receiver [ reserved
  c ]` (the receiver's ACK) went out a word late: the repeating RX item
  had begun the next word (an IN returns at a word's last read, mid-bit;
  an item written then takes effect after the repeat, tport section 2),
  and no RX item followed it. Now the ACK's item goes in just before the
  byte's IN (queued: it follows the byte exactly), a held level (DRV, the
  ACK's last bit) just after the IN (no item is taken while a result is
  held), the next read's RX item queues behind it, and a receive ending
  so leaves the port running nothing (no PABORT: the pin rests at the ACK
  level through DONE, as the interpreter's). Only that shape (one
  constant <= 16 bits; CAN's branch keeps v1). Barrel_model charges LDI
  OUT DRV + 1 after the bits (a bound: the compiler's trace books the
  ops after the IN before the ACK, conservative).
- e2e/interp.ml: a host read after the interpreter's transaction ended
  waits for the RTL's (Rtl.wait_done): groups read before the slower chip
  finished.

e2e (RTL vs the interpreter, e2e/test_ext):

| bench | program | result |
|---|---|---|
| sums | sum_tx, sum_rx (2 runs) | PASS (1805, 2005 cycles) |
| pec (20 cycles a bit) | smb_host | PASS (4 runs) |
| pec | smb_target | SKIP: > 8 slots at 20 cycles a bit (compiler and checker) |
| pec_slow (100 cycles a bit) | smb_host_slow | PASS |
| pec_slow | smb_target_slow | PASS (both transactions; checked, checked_else) |
| groups | groups (tables, var array, host array) | PASS (562 cycles) |
| shared | share | FAIL: presses 1, want 2 (below) |
| shared_slow | share_slow | PASS (1000 cycles) |
| peek_first | peek | SKIP: peek refused (hardware ask) |
| modbus (board) | modbus | FAIL as on the base (b1989b7, run on GCE): DE (uo1) 262 cycles early, 121617 vs 121879; the interpreter's checks pass. Not this change |

Open issues:
- shared: a reader polling/waiting on a shared var follows the writer
  with a few cycles' latency; a 20-cycle press that ends before the
  reader's thread is back at its wait is not seen twice (the interpreter
  sees it at once). shared_slow (presses the barrel can follow) passes.
  Not a lowering bug: the ext program asks for zero-latency sharing.
- pec's smb_target at 20 cycles a bit: > 8 slots by both the compiler's
  trace and the checker. The trace books the feed's CRC ops after the
  byte's IN as before the ACK (o1/3), though the ACK's item is queued
  before the IN; an exact trace (the ACK's deadline the byte's start)
  would likely fit it in ~2 slots. Not done.
- retry_rx/partner_p (xcheck_ext, transfer 1: checker 1 < compiler > 8):
  a v1 junction (the hold's ADDT after the last stream word's work and a
  PABORT, ~120 cycles late at 1 slot), not in lx-data's constructs; fixing
  it changes v1 images. Still broken, as pr_a/p_sender (lx-pulse's).
- barrel_check (TV) and barrel_cert do not model page-relative LDX / STX or
  shared words; `make prove` does not cover the ext programs.
- a sum fed a port word that is not a whole number of its words (e.g. 4-bit
  fields into an 8-bit word) is refused by the lowering, not by the checker.
