# LocoNet node, 16.66 kbaud open-collector CSMA/CD (Digitrax LocoNet Personal Use Edition 1.0)

Base: r4-heldout4 0f6ae74 (dsl-v4 d640727), merged into r4-heldout4-b.

Files: loconet.ml (a node as two processes on one shared open-drain pin: loconet_rx receives every message in one `chars` frame, the length by the opcode's bits 6-5 or the count byte, the XOR check by `sum_acc ~op:`Xor ~init:0xFF` + `checksum`; loconet_tx waits for the host's message, then for the CSMA backoff (`wait (stable (is lnet high) ~for_:(cycles_of bk))`), sends it under `monitored` (echo compare), and on a difference drives a 15-bit-time BREAK and retries), loconet_test.ml (bench: two chips on one wire with a pull-up, and a behavioural device: a sender and a collision injector). Pin: lnet on uio 0 (both processes).

16.66 kbaud = 60 us = 3600 cycles a bit, exact. PE 1.0 values from memory (spec caveat in loconet.ml); the backoff is the param `backoff` (the bench: CD 20 + priority 6 bit times).

Feature probed: open-collector CSMA/CD, echo-compare collision detection, the 15-bit-time BREAK on collision, the XOR checksum.

| variant | expressible | checker engine / barrel | slots | words (checker est / compiled) | speed vs standard |
|---|---|---|---|---|---|
| node, rx + tx processes (as written) | workaround: 2 processes (one per direction) on one pin; the variable length is 7 in-frame streams of 2^k words by the bits of `cnt - 3` | pass / pass | rx 1, tx 1 | rx 373 / 183, tx 151 / 94 | 100 % (144000 cycles per 40-bit window, 612 needed) |
| node, one process with `machine ~on:[ ((has_data tx_q \|: pend) &: stable (is lnet high) ~for_:bk, Tx) ]` (direct) | as-is in the language | pass / compile refused: "a has_data / has_room ... combined with other inputs by &: (the condition unit has no channel sources)" | - | - | - |
| one receive per byte, the length worked out between | as-is in the language | pass / refused: "the first item after the transfer before on its port is 33 (57) cycles late" | - | - | - |
| one process, a `receive ~at:(window 0 backoff)` for the start bit, transmit on its timeout | language: the window's bounds are constants (priority cannot be a param); barrel: "~at needs ~from a marked anchor"; and a race (a start bit falling as the window closes is lost), so dropped | - | - | - | - |

Image, package C: `image loconet_board: fits (words 338, data words 120, slots used 2)`.

Bench (interpreter: 0 failures; barrel checker build h3build/loconet/c: 0 failures):
- (1) A sends B0 01 02: the wire is B0 01 02 4C (check byte = ~XOR), characters back to back, every edge on the 3600-cycle grid; the first start bit 2 cycles after the backoff (93600) since reset; B gets 01 02 and status ok/4/B0; A hears its own message.
- (4) Collision: the injector pulls d4 (a 1) of A's opcode low; A's echo differs, it drives the BREAK: the wire is low 16.00 bit times from the collision bit's start, i.e. 15 bit times from the next bit boundary (the drive lands as the transfer releases tx, proto.mli Lines: End); then A retries 26.00 bit times (backoff + 4 cycles) after the BREAK ends; tx_done is collision, sent; B and A get only the retried message (the broken one is a framing error, dropped).
- (2) B sends a 14-byte OPC_WR_SL_DATA (variable length): A gets its 11 data bytes, status ok/14/EF.
- (3) CSMA: A's message waits behind the device's OPC_GPON on the wire and starts backoff + 4 cycles after the wire went mark.
- (5) A bad check byte: status bad/4/B0.

e2e (RTL, CHIP_PKG=C, the short bench: cases 1 and 4): see the last section.

## Gaps

1. **Compiler: a watched channel term only as a `|:` term** (the condition unit has no channel sources), so the CSMA condition "host data waiting and the line idle for the backoff" cannot be one `~on`. Workaround: a separate transmit process that blocks on the FIFO (`pop`) and then waits for `stable`. Smallest fix: channel non-empty flags as condition-unit inputs (or the compiler splitting `has_data q &: c` into a `has_data` wait then a `c` watch). Classification: compiler (the condition unit's inputs: hardware feature if done in the RTL). Same as set 3 gap 20.
2. **Compiler: no work between two receives on one port** (set 3 gap 1; see results_pocsag.md gap 1): a receive per byte with the length worked out between is late by 33/57 cycles at any slots. Workaround: the whole message is one frame, the count byte's `cnt - 3` data bytes as 7 streams of 64..1 words behind in-frame tests of its bits. Classification: compiler.
3. **Language: `stream ~words` takes a constant or one register** (not `cnt - 3`). The binary decomposition above is the workaround. Smallest fix: allow an expression (worked out into a register as the frame reaches it, like a test). Classification: language.
4. **Language: `~at` windows have constant bounds**, so a run-time backoff (a node's priority) cannot be a receive window; and on the barrel `~at` needs a marked anchor (`~from`). Not needed in the written form (`stable ~for_:(cycles_of bk)` takes a run-time length). Classification: language (minor).
5. **Language (minor): the BREAK starts at the next bit boundary**, not at the collision's read: `monitored ~else_` ends the transfer as if the bit were its last and its drive lands at the release (the next change). PE 1.0 asks for a BREAK of at least 15 bit times, so this is within the spec; a node that must start the BREAK at once has no form for it. Classification: language.

6. **Compiler (bug): `stable` with a run-time length on the RTL** starts 12499 cycles late (e2e below). Classification: compiler.

Classification: **workaround** (two processes for the CSMA condition; the variable length as in-frame streams); the collision detection (`monitored` over `chars`), the BREAK, the backoff (`stable ~for_` run-time) and the XOR checksum (`sum_acc ~op:`Xor ~init:0xFF`) are direct.

## e2e result (RTL, CHIP_PKG=C, E2E_MAX_CYCLES=1200000, short bench: cases 1 and 4)

**FAIL** `uio0 #0 (cycle 93602): want 0 at 93602 (first change within 10800 cycles), got 0 at 106101`: the RTL's first start bit is 12499 cycles (3.5 bit times) later than the interpreter's. The interpreter's `stable (is lnet high) ~for_:(cycles_of bk)` holds 93600 cycles after reset ("transactions do not restart it"); the RTL's seems to count from when the tx thread arms the watch after its `pop` (diagnosis, not chased: compiler/RTL, a `stable` with a run-time length counting from its arming, not from the pin's last change). The open-loop run (no partner) then shows no pin changes and tx_done 1 for 2. A bug, not a missing construct (gap list: compiler, bug).
