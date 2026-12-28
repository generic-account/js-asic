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
