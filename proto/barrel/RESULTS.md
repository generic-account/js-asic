# Barrel prototype: area and timing (2026-12-24)

Flow (`measure.sh`): yosys `synth -flatten`, dfflibmap, abc area script
(`dch -f; map -a`), `opt_clean -purge`, hilomap; IHP sg13cmos5l typ 1.20 V
25 C. OpenSTA: ideal clock, no wires or buffering, 60 MHz. Std-cell area
only: the 512x32 program SRAM macro adds about 79.7k µm².
Baseline: today's TT top (`src/`, one std engine), same flow: **595k µm²,
70.1 ns** (post-PnR it was 0.61 mm², 59 ns).

| design | cells | µm² | ties µm² | flops | latches | lgcp | longest to a flop |
|---|---|---|---|---|---|---|---|
| port (one) | 523 | 7,213 | 0 | 69 | 0 | 0 | 2.65 ns |
| ALU block | 680 | 7,892 | 392 | 54 | 0 | 0 | 3.39 ns |
| CRC step (8 bits, 32-bit poly) | 772 | 11,707 | 755 | 104 | 0 | 0 | 6.20 ns |
| RF N=4, flops | 5,760 | 101,918 | 7,920 | 1,091 | 0 | 0 | 2.22 ns |
| RF N=4, latches | 4,305 | 61,132 | 8,030 | 83 | 1,024 | 64 | 2.01 ns |
| RF N=8, flops | 14,138 | 201,173 | 15,400 | 2,118 | 0 | 0 | 2.21 ns |
| RF N=8, latches | 10,049 | 126,332 | 15,500 | 86 | 2,048 | 128 | 2.10 ns |
| core N=4, flops | 9,585 | 137,333 | 9,256 | 1,298 | 0 | 0 | 6.88 ns |
| core N=4, latches | 6,966 | 92,946 | 9,366 | 290 | 1,024 | 64 | 6.61 ns |
| core N=8, flops | 17,012 | 236,310 | 16,673 | 2,374 | 0 | 0 | 6.71 ns |
| core N=8, latches | 12,941 | 161,538 | 16,866 | 342 | 2,048 | 128 | 6.56 ns |
| top N=4 flops (core + 8 ports) | 13,362 | 187,504 | 9,263 | 1,850 | 0 | 0 | 6.59 ns |
| top N=4 latches | 10,984 | 148,899 | 9,366 | 842 | 1,024 | 64 | 6.89 ns |
| top N=4 latches, all reset | 10,285 | **143,415** | 813 | 842 | 1,024 | 64 | 6.52 ns |
| top N=8 flops | 20,889 | 291,989 | 16,666 | 2,926 | 0 | 0 | 6.94 ns |
| top N=8 latches | 17,011 | 218,333 | 16,873 | 894 | 2,048 | 128 | 6.80 ns |
| top N=8 latches, all reset | 14,920 | 203,077 | 820 | 894 | 2,048 | 128 | 6.59 ns |

"All reset" means the RF and pipeline flops/latches take the reset on
RESET_B, so they don't each tie it high: every IHP flop and latch has a
RESET_B, and PnR gives each tied pin its own tie cell. The worst latch
slack is 0.00, which is time borrowing, not a violation. The longest path
is the 8-bit unrolled CRC step (a2 -> crc), everywhere above.
