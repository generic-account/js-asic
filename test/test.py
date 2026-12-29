# SPDX-FileCopyrightText: © 2024 Tiny Tapeout
# SPDX-License-Identifier: Apache-2.0

# The TT test of the barrel chip (hw/src/bchip.ml), RTL and gate level
# (GATES=yes). test/tt.txt (e2e/tt/tt_script.ml; make gen, make tt PKG=X)
# is the script: the host's frames (hw/src/bhost.ml's protocol over the
# host SPI: mode 0, ui[5] SCLK, ui[6] MOSI, ui[7] CS_N, uo[7] MISO) that
# check the chip ID, load a demo image (a UART transmitter and receiver,
# an SPI target), boot it and start it; then the pin benches below (the
# devices on the other side of the pins) and the host FIFO reads that
# check what crossed the pins. This file clocks the frames out and runs
# the benches; what to send and expect is the script's. The chip-level
# tests are hw/test/test_barrel.ml (Cyclesim) and the e2e (e2e/).

import os

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import ClockCycles, RisingEdge

SCLK, MOSI, CS_N, MISO = 5, 6, 7, 7
SCRIPT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "tt.txt")


class Chip:
    def __init__(self, dut):
        self.dut = dut
        self.gap = 0
        self.host = 1 << CS_N  # the host's ui bits (sclk, mosi, cs_n): idle, cs_n high
        self.bench_ui = 0  # the benches' ui[0..4]
        self.bench_uio = 0
        self.tasks = []

    def drive(self):
        self.dut.ui_in.value = self.host | self.bench_ui
        self.dut.uio_in.value = self.bench_uio

    def host_pins(self, sclk, mosi, cs_n):
        self.host = (sclk << SCLK) | (mosi << MOSI) | (cs_n << CS_N)
        self.drive()

    # a pin: ("ui", k) / ("uo", k) / ("uio", k)
    @staticmethod
    def pin(name):
        for bank in ("uio", "ui", "uo"):
            if name.startswith(bank):
                return bank, int(name[len(bank):])
        raise ValueError(name)

    def set_level(self, name, v):
        bank, k = self.pin(name)
        if bank == "ui":
            assert k < 5, f"{name} is the host's"
            self.bench_ui = (self.bench_ui & ~(1 << k)) | (v << k)
        elif bank == "uio":
            self.bench_uio = (self.bench_uio & ~(1 << k)) | (v << k)
        else:
            raise ValueError(f"{name}: an output")
        self.drive()

    def level(self, name):
        bank, k = self.pin(name)
        if bank == "uo":
            return int(self.dut.uo_out.value[k])
        if bank == "uio":
            assert int(self.dut.uio_oe.value[k]) == 1, f"{name} not driven"
            return int(self.dut.uio_out.value[k])
        raise ValueError(f"{name}: an input")

    async def frame(self, data):
        """One host SPI frame (Host_spi_model.wave): cs low 2, per bit sclk
        low 2 / high 2 (miso sampled in its first), [gap] clocks with sclk
        low after each byte but the last, sclk low 2, cs high 3."""
        clk = self.dut.clk
        self.host_pins(0, 0, 0)
        await ClockCycles(clk, 2)
        got = []
        for i, byte in enumerate(data):
            if i > 0 and self.gap:
                await ClockCycles(clk, self.gap)
            b = 0
            for n in range(8):
                bit = (byte >> (7 - n)) & 1
                self.host_pins(0, bit, 0)
                await ClockCycles(clk, 2)
                self.host_pins(1, bit, 0)
                await ClockCycles(clk, 1)
                b = (b << 1) | int(self.dut.uo_out.value[MISO])
                await ClockCycles(clk, 1)
            got.append(b)
        self.host_pins(0, 0, 0)
        await ClockCycles(clk, 2)
        self.host_pins(0, 0, 1)
        await ClockCycles(clk, 3)
        return got

    async def write(self, addr, data):
        await self.frame([0x00, addr >> 8, addr & 0xFF] + data)

    async def read(self, addr, n):
        got = await self.frame([0x80, addr >> 8, addr & 0xFF, 0] + [0] * n)
        return got[4:]

    # ---- benches

    async def uart_tx(self, name, div, want):
        """8E1 characters on output [name], [div] cycles a bit."""
        clk = self.dut.clk
        for byte in want:
            while self.level(name) == 1:
                await RisingEdge(clk)
            await ClockCycles(clk, div // 2)
            assert self.level(name) == 0, f"{name}: start bit too short"
            bits = []
            for _ in range(10):
                await ClockCycles(clk, div)
                bits.append(self.level(name))
            got = sum(b << k for k, b in enumerate(bits[:8]))
            assert got == byte, f"{name}: UART char {got:02x}, want {byte:02x}"
            assert bits[8] == sum(bits[:8]) & 1, f"{name}: parity of {got:02x}"
            assert bits[9] == 1, f"{name}: stop bit of {got:02x}"
            self.dut._log.info(f"uart {name} -> {got:02x}")

    async def uart_rx(self, name, div, data):
        """8E1 characters into input [name]."""
        for byte in data:
            bits = [0] + [(byte >> k) & 1 for k in range(8)]
            bits += [sum(bits[1:]) & 1, 1]
            for b in bits:
                self.set_level(name, b)
                await ClockCycles(self.dut.clk, div)
            self.dut._log.info(f"uart {name} <- {byte:02x}")

    async def spi(self, sck, mosi, cs, miso, half, data, want):
        """A mode 0 controller transfer (sample on sck rising, change on falling)."""
        clk = self.dut.clk
        self.set_level(cs, 0)
        # the target sees CS_N fall (2 synchroniser cycles) and sets up its
        # receive before the first rise: a phase of lead time and one more
        await ClockCycles(clk, 2 * half)
        got = []
        for byte in data:
            b = 0
            for n in range(8):
                self.set_level(mosi, (byte >> (7 - n)) & 1)
                await ClockCycles(clk, half)
                self.set_level(sck, 1)
                b = (b << 1) | (self.level(miso) if int(self.dut.uio_oe.value[self.pin(miso)[1]]) else 0)
                await ClockCycles(clk, half)
                self.set_level(sck, 0)
            got.append(b)
        await ClockCycles(clk, half)
        self.set_level(cs, 1)
        for k, (g, w) in enumerate(zip(got, want)):
            assert w is None or g == w, f"spi: MISO byte {k} {g:02x}, want {w:02x}"
        self.dut._log.info(f"spi {data} -> {got}")

    def bench(self, coro):
        self.tasks.append(cocotb.start_soon(coro))


def hexes(fields):
    return [None if x == "--" else int(x, 16) for x in fields]


@cocotb.test()
async def test_project(dut):
    clock = Clock(dut.clk, 10, unit="us")
    cocotb.start_soon(clock.start())
    chip = Chip(dut)

    dut._log.info("Reset")
    dut.ena.value = 1
    chip.drive()
    dut.rst_n.value = 0
    await ClockCycles(dut.clk, 10)
    dut.rst_n.value = 1
    await ClockCycles(dut.clk, 4)

    with open(SCRIPT) as fh:
        script = fh.readlines()
    for line in script:
        f = line.split()
        if not f or f[0].startswith("#"):
            if f:
                dut._log.info(line.strip())
            continue
        cmd, args = f[0], f[1:]
        if cmd == "pkg":
            dut._log.info(f"package {args[0]}")
        elif cmd == "gap":
            chip.gap = int(args[0])
        elif cmd == "level":
            chip.set_level(args[0], int(args[1]))
        elif cmd in ("w", "r", "id"):
            addr, n = int(args[0], 16), hexes(args[1:])
            if cmd == "w":
                await chip.write(addr, n)
            else:
                got = await chip.read(addr, len(n))
                what = "chip ID" if cmd == "id" else f"read {addr:04x}"
                assert all(w is None or g == w for g, w in zip(got, n)), f"{what}: {got} != {n}"
        elif cmd == "poll":
            addr, n, mask = int(args[0], 16), int(args[1]), int(args[2], 16)
            for _ in range(100):
                got = await chip.read(addr, n)
                if got[0] & mask:
                    break
            else:
                assert False, f"poll {addr:04x}: {got}"
        elif cmd == "run":
            await ClockCycles(dut.clk, int(args[0]))
        elif cmd in ("uo", "oe"):
            v = int(dut.uo_out.value if cmd == "uo" else dut.uio_oe.value)
            mask, want = int(args[0], 16), int(args[1], 16)
            assert v & mask == want, f"{cmd} {v:02x} & {mask:02x} != {want:02x}"
        elif cmd == "uart_tx":
            chip.bench(chip.uart_tx(args[0], int(args[1]), hexes(args[2:])))
        elif cmd == "uart_rx":
            chip.bench(chip.uart_rx(args[0], int(args[1]), hexes(args[2:])))
        elif cmd == "spi":
            k = args.index("/")
            chip.bench(chip.spi(*args[:4], int(args[4]), hexes(args[5:k]), hexes(args[k + 1:])))
        elif cmd == "wait":
            for _ in range(int(args[0])):
                if all(t.done() for t in chip.tasks):
                    break
                await RisingEdge(dut.clk)
            assert all(t.done() for t in chip.tasks), f"{line.strip()}: a bench has not finished"
            for t in chip.tasks:
                t.result()  # a bench's failed assert
            chip.tasks = []
        else:
            raise ValueError(f"tt.txt: {line}")
