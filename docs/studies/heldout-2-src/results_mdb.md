# MDB/ICP vending bus, 9600 baud 9N1 with mode bit (NAMA MDB v4.2)

Files: mdb.ml (mdb_vmc: command with address byte (mode 1) + data + CHK, reads ACK/NAK or data + CHK, sends ACK or RET, bus reset break; mdb_peripheral: address match, command bytes to the host, CHK check (NAK on bad), answer from the host's prepared bytes + CHK with the mode bit, else ACK, then the VMC's ACK/RET/NAK), mdb_test.ml (bench).

9600 baud = exactly 6250 cycles a bit.

| variant | expressible | engine checker | barrel checker | slots | words (checker est / barrel-a) | speed vs standard |
|---|---|---|---|---|---|---|
| VMC (TX raw char frames [0; byte; mode; 1], RX `chars ~parity:`Even ~ok` with mode = parity(byte) xor ~ok) | with workaround (no 9th bit in `chars`) | pass | pass, 6247 cycles to spare | 1 | 290 / 162 | 100% |
| peripheral (same; open-drain TX on uio) | with workaround | pass | pass, 6247 cycles to spare | 1 | 435 / 204 | 100% |

Bench (interpreter): POLL 0x0B to a peripheral at address 1: VMC line `0b* 0b 00` (mode bit marked *), peripheral line `01 02 03*`, VMC gets [01; 02], peripheral reports Cmd_ok then Vmc_ack; a 3-byte command with no prepared answer -> peripheral sends `00*` (ACK), VMC done with the single ACK; another address -> silence, VMC fails No_response. Peripheral's answer starts ~2.35 ms after the CHK (t_response <= 5 ms).

Gaps:
- **G-9BIT** (language): `chars` has 8 data bits + optional parity; MDB's 9th (mode) bit is not data. Workaround: TX as a raw NRZ frame per character (on the grid, cheap); RX via `~parity:`Even ~ok` with mode = parity xor not ok (exact, since a stop error goes to `~else_`; costs a parity reduce per byte). Smallest fix: `chars ~bits:9` (or `~ninth:v` field) — M2's framing strings (`chars ~start ~stop`) do not add a data bit as designed; extend M2 with a data width. LUT: no. Also: none other in the 16 (KNX uses parity, IO-Link 8E1, SDI-12 7E1: `chars` with 7 data bits is the same gap: SDI-12).
- **G-CHAR-GAP-TIMEOUT** (language/compiler): t_inter-byte (1 ms) is stop bit to next start bit, but a timer can only run from one receive's end (mid stop) to the next receive's end, because a `wait` on rx's fall before a `chars` receive is a build error and `receive ~within` needs `~hunt`. Workaround: `stable` timers of 1 char + 1 ms (2.25 ms), and t_response timers of 5 ms + 1 char; the silence-based end of a command then costs ~2.2 ms of the 5 ms response budget (a peripheral that decoded command lengths would answer sooner). Smallest fix: `receive ~start_within:t ~else_` for `chars`/edge-started receives (timer from the anchor to the start bit; port es + a WAIT timeout), which is M1's `receive ~at:(window 0 t)`. LUT: no. Also: KNX (ACK window), SDI-12 (marking/response windows), IO-Link (response time), PROFIBUS (TSDR), DHT22.
- **G-SUM** (as PROFIBUS): CHK sum is done per byte in steps (fine at 9600, the receive is per character anyway); the peripheral's answer data comes from a host FIFO and is summed as it is popped. Not blocking here.
- **G-KEEP** (language): RET asks the peripheral to retransmit, but the answer bytes were popped; the host pushes them again (reported as Vmc_ret). Fix: `stream ~keep` / re-read. Also PROFIBUS FCB repeat.
- Bus model: the peripherals' TX is wired (open-collector) on a shared line in real MDB; modelled as an open_drain pin; bus reset (100 ms break, 200 ms setup) is a VMC transaction.
