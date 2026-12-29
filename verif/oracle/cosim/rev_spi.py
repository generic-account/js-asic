"""Reverse SPI: cocotbext-spi's SpiMaster (mode 0, MSB first, CS active
low) drives our SPI target (dsl/examples/spi.ml, the `spi_target` serve
program: sck ui0, mosi ui1, cs_n ui2, miso uio0).

Per case: SCK 1..6 MHz (spi.ml's limit is a 10-cycle period), random
frame spacing; 1..5 transfers of a command byte (bit 7: read) and 1..6
bytes, CS held low across a transfer (burst). The host pushes read words
first (sometimes fewer than the reads take: the target then sends 0x00).
Expected: the target pushes (cmd << 8 | byte) for each written byte; the
master reads 0xFF (MISO released) for the command and for writes, and the
pushed words for reads.

`spi_jitter`: the same, with SpiMaster's internal clock generator replaced
by one with random per-phase jitter and duty (each phase 5..40 cycles, the
target's minimum is a 10-cycle period): the bit/CS sequencing stays the
model's own, only the clock edges move. cocotbext-spi has no jitter option.
"""

import os
import random

import cocotb
from cocotb.triggers import Event, Timer
from cocotbext.spi import SpiBus, SpiConfig, SpiMaster
from cocotbext.spi import spi as spimod

from cosim import Bridge, Chip, sigrok, write_results

PERIOD_PS = 16667


class JitterClock(spimod._SpiClock):
    """_SpiClock (start low: CPOL 0) with each phase drawn from rng."""

    def __init__(self, signal, rng, lo, hi):
        self.rng, self.lo, self.hi = rng, lo, hi
        super().__init__(signal=signal, period=2 * hi * PERIOD_PS, unit="ps", start_high=False)

    async def _run(self):
        while True:
            while not self._start.is_set():
                self._idle.set()
                self._sync.clear()
                await self._sync.wait()
            self._idle.clear()
            self.signal.value = 0
            await Timer(int(self.rng.uniform(self.lo, self.hi) * PERIOD_PS), "ps")
            if self._start.is_set():
                self.signal.value = 1
                await Timer(int(self.rng.uniform(self.lo, self.hi) * PERIOD_PS), "ps")


async def run_cases(dut, jitter):
    n, seed = int(os.environ["ORACLE_N"]), int(os.environ["ORACLE_SEED"])
    cases = []
    for k in range(1, n + 1):
        rng = random.Random(seed * 7919 + k + (100000 if jitter else 0))
        freq = rng.uniform(1e6, 6e6)
        spacing = rng.choice([1, rng.randint(1, 2000)])
        xs = []
        for _ in range(rng.randint(1, 5)):
            read = rng.random() < 0.5
            cmd = (0x80 if read else 0) | rng.randrange(0x80)
            xs.append([cmd] + [rng.randrange(256) for _ in range(rng.randint(1, 6))])
        reads = sum(len(x) - 1 for x in xs if x[0] & 0x80)
        nwords = rng.randint(0, reads) if rng.random() < 0.25 else reads
        words = [rng.randrange(256) for _ in range(nwords)]
        chip = Chip("spi_target")
        # the FIFOs are 16 deep: push each read transfer's words just before it, drain writes after each
        feed = list(words)
        chip.start("spi_target", "serve")
        cfg = SpiConfig(word_width=8, sclk_freq=freq, cpol=False, cpha=False, msb_first=True, frame_spacing_ns=spacing, cs_active_low=True)
        bus = SpiBus.from_entity(dut, sclk_name="sclk", mosi_name="mosi", miso_name="miso", cs_name="cs")
        master = SpiMaster(bus, cfg)
        if jitter:
            lo = rng.uniform(5.2, 8)
            master._SpiClock._run_coroutine_obj.cancel()
            master._SpiClock = JitterClock(dut.sclk, rng, lo, rng.uniform(lo + 0.5, 40))
        br = Bridge(dut, chip, [("in", "ui0", "sclk"), ("in", "ui1", "mosi"), ("in", "ui2", "cs"), ("out", "uio0", "miso")])
        await br.run(30)
        want_rx, want_writes, q = [], [], list(words)
        got_rx, writes = [], []
        for x in xs:
            if x[0] & 0x80:
                for _ in x[1:]:
                    if feed:
                        if not chip.push("spi_target", "read_data", 8, feed.pop(0)):
                            raise RuntimeError("read_data full")
                if chip.mode == "rtl":
                    # the RTL's host pushes over SPI (~200 cycles a word): let them land first
                    await br.run(300 * len(x) + 200)
            master.write_nowait(x, burst=True)
            await br.run_until(lambda: master._idle.is_set() and master.empty_tx(), limit=400 * 10 * len(x) + 200000)
            await br.run(rng.randint(10, 200))
            got_rx.append(list(master.read_nowait()))
            writes += chip.drain("spi_target", "writes")
            want = [0xFF]
            if x[0] & 0x80:
                for _ in x[1:]:
                    want.append(q.pop(0) if q else 0x00)
            else:
                want += [0xFF] * (len(x) - 1)
                want_writes += [(x[0] << 8) | v for v in x[1:]]
            want_rx.append(want)
        writes += chip.drain("spi_target", "writes")
        if chip.mode == "rtl":  # the RTL's own pops (cosim.Chip.final)
            writes = chip.final("spi_target", "writes")
        mm = []
        for i, (w, g) in enumerate(zip(want_rx, got_rx)):
            if w != g:
                mm.append({"t": -1, "what": f"transfer {i} (cmd {xs[i][0]:#x}): master read {[hex(v) for v in g]}, want {[hex(v) for v in w]}"})
        if writes != want_writes:
            mm.append({"t": -1, "what": f"target writes {[hex(v) for v in writes]}, want {[hex(v) for v in want_writes]}"})
        info = f"sck {freq/1e6:.2f} MHz spacing {spacing} ns{' jitter' if jitter else ''} xfers {[[hex(v) for v in x] for x in xs]} words {len(words)}"
        if mm:
            try:
                d = sigrok(br, "spi", {"clk": "ui0", "mosi": "ui1", "cs": "ui2", "miso": "uio0"})
                info += " | sigrok: " + " ".join(f"{t[0]}" for _, _, cid, t in d.annotations() if cid in ("mosi-transfer", "miso-transfer"))
            except Exception as ex:  # diagnosis only
                info += f" | sigrok failed: {ex}"
        cases.append({"name": f"{'spi_jitter' if jitter else 'spi_master'}#{k}", "mismatches": mm, "info": info})
        master._run_coroutine_obj.cancel()
        master._SpiClock._run_coroutine_obj.cancel()
        chip.close()
    write_results(cases)


@cocotb.test()
async def spi_master_to_target(dut):
    await run_cases(dut, jitter=False)


@cocotb.test()
async def spi_jitter_to_target(dut):
    await run_cases(dut, jitter=True)
