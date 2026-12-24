# SPDX-FileCopyrightText: © 2024 Tiny Tapeout
# SPDX-License-Identifier: Apache-2.0

# Smoke test of the top (RTL and gate level): after reset no pin is driven;
# the host SPI port (hw/src/host_spi.ml: mode 0, ui[5] SCLK, ui[6] MOSI,
# ui[7] CS_N, uo[7] MISO) writes a pin_share binding and reads it back.
# The program-level test is hw/test/test_top.ml (Cyclesim).

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import ClockCycles

SCLK, MOSI, CS_N, MISO = 5, 6, 7, 7
PIN_SHARE = 0x95F  # Top.layout.pin_share_base: binding of engine pin 0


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
            # MISO only: a pin bound to an engine that is not loaded yet
            # shows its (unreset) pin config, X in simulation
            b = (b << 1) | int(dut.uo_out.value[MISO])
            await ClockCycles(dut.clk, 1)
        got.append(b)
    dut.ui_in.value = pins(0, 0, 0)
    await ClockCycles(dut.clk, 2)
    dut.ui_in.value = pins(0, 0, 1)
    await ClockCycles(dut.clk, 2)
    return got


async def write(dut, addr, data):
    await frame(dut, [0x00, addr >> 8, addr & 0xFF] + data)


async def read(dut, addr, n):
    got = await frame(dut, [0x80, addr >> 8, addr & 0xFF, 0] + [0] * n)
    return got[4:]


@cocotb.test()
async def test_project(dut):
    dut._log.info("Start")
    clock = Clock(dut.clk, 10, unit="us")
    cocotb.start_soon(clock.start())

    dut._log.info("Reset")
    dut.ena.value = 1
    dut.ui_in.value = pins(0, 0, 1)
    dut.uio_in.value = 0
    dut.rst_n.value = 0
    await ClockCycles(dut.clk, 10)
    dut.rst_n.value = 1
    await ClockCycles(dut.clk, 4)
    assert dut.uo_out.value == 0
    assert dut.uio_oe.value == 0

    dut._log.info("SPI: write and read back a pin_share binding")
    await write(dut, PIN_SHARE, [0x88])
    assert await read(dut, PIN_SHARE, 1) == [0x88]
