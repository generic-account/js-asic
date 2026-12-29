# SPDX-FileCopyrightText: © 2024 Tiny Tapeout
# SPDX-License-Identifier: Apache-2.0

# Smoke test of the barrel chip (hw/src/bchip.ml), RTL and gate level: after
# reset no pin is driven; then the host SPI port (hw/src/host_spi.ml: mode
# 0, ui[5] SCLK, ui[6] MOSI, ui[7] CS_N, uo[7] MISO) loads and runs a tiny
# program. The frames and the expected pins and bytes are test/smoke.txt,
# written by hw/bin/smoke.ml (make gen) from hw/src/bhost.ml's host
# protocol. The chip-level tests are hw/test/test_barrel.ml (Cyclesim) and
# the e2e (e2e/).

import os

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import ClockCycles

SCLK, MOSI, CS_N, MISO = 5, 6, 7, 7
SMOKE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "smoke.txt")


def pins(sclk, mosi, cs_n):
    return (sclk << SCLK) | (mosi << MOSI) | (cs_n << CS_N)


async def frame(dut, data):
    """One SPI frame of [data] bytes, 2 clocks a phase; the bytes read on MISO."""
    dut.ui_in.value = pins(0, 0, 0)
    await ClockCycles(dut.clk, 2)
    got = []
    for byte in data:
        b = 0
        for n in range(8):
            bit = (byte >> (7 - n)) & 1
            dut.ui_in.value = pins(0, bit, 0)
            await ClockCycles(dut.clk, 2)
            dut.ui_in.value = pins(1, bit, 0)
            await ClockCycles(dut.clk, 1)
            b = (b << 1) | int(dut.uo_out.value[MISO])
            await ClockCycles(dut.clk, 1)
        got.append(b)
    dut.ui_in.value = pins(0, 0, 0)
    await ClockCycles(dut.clk, 2)
    dut.ui_in.value = pins(0, 0, 1)
    await ClockCycles(dut.clk, 3)
    return got


@cocotb.test()
async def test_project(dut):
    clock = Clock(dut.clk, 10, unit="us")
    cocotb.start_soon(clock.start())

    dut._log.info("Reset")
    dut.ena.value = 1
    dut.ui_in.value = pins(0, 0, 1)
    dut.uio_in.value = 0xFF
    dut.rst_n.value = 0
    await ClockCycles(dut.clk, 10)
    dut.rst_n.value = 1
    await ClockCycles(dut.clk, 4)
    assert dut.uio_oe.value == 0
    assert int(dut.uo_out.value) & 0x7F == 0

    dut._log.info("Load and run test/smoke.txt")
    with open(SMOKE) as fh:
        script = fh.readlines()
    for line in script:
        f = line.split()
        if not f or f[0].startswith("#"):
            continue
        n = [int(x, 16) for x in f[1:]]
        if f[0] == "w":
            await frame(dut, [0x00, n[0] >> 8, n[0] & 0xFF] + n[1:])
        elif f[0] == "r":
            got = await frame(dut, [0x80, n[0] >> 8, n[0] & 0xFF, 0] + [0] * len(n[1:]))
            assert got[4:] == n[1:], f"read {n[0]:04x}: {got[4:]} != {n[1:]}"
        elif f[0] == "run":
            await ClockCycles(dut.clk, n[0])
        elif f[0] == "uo":
            assert int(dut.uo_out.value) & n[0] == n[1], f"uo_out {dut.uo_out.value} & {n[0]:02x} != {n[1]:02x}"
        else:
            raise ValueError(f"smoke.txt: {line}")
