"""Reverse I2C with cocotbext-i2c (dsl/examples/i2c.ml, the i2c_pair board:
SDA = uio0, SCL = uio1, open drain; instance i2c_node#1 is used, #2 stays
idle and released).

master_to_target: cocotbext's I2cMaster (its own bit-level send_start /
  send_byte / recv_byte / send_stop, so every ACK bit it sees is checked)
  drives our target at my_addr: register writes of 1..6 bytes, reads of
  1..6 bytes, write + Sr + read, and transfers to absent addresses, at
  200..800 kbit/s (I2cMaster's SCL period is 2/speed; our target takes
  periods of 2.5 us and up). The host must pop exactly (reg+i, byte) for
  each byte written, the master must read exactly the bytes the host
  pushed, every ACK must be where UM10204 puts it, and an absent address
  must be NACKed with nothing delivered.

controller_to_memory: our read_register (400 kHz) against cocotbext's
  I2cMemory, subclassed only to wait 0..40 us in its byte handlers: the
  model holds SCL low meanwhile (I2cDevice stretches around handle_*), so
  our controller must wait for SCL. Result must be mem[register]; an
  absent device must end in Failed Nack.
"""

import os
import random

import cocotb
from cocotb.triggers import Timer
from cocotbext.i2c import I2cMaster, I2cMemory

from cosim import Bridge, Chip, sigrok, write_results

PINS = [("od", "uio0", "sda_o", "sda"), ("od", "uio1", "scl_o", "scl")]
NODE = "i2c_node#1"
ERR_NACK = 1  # type error = Bus_busy | Nack | ...


def bus_annotations(br):
    d = sigrok(br, "i2c", {"sda": "uio0", "scl": "uio1"})
    return " ".join(t[0] for _, _, cid, t in d.annotations() if cid in ("start", "repeat-start", "stop", "ack", "nack", "address-read", "address-write", "data-read", "data-write"))


@cocotb.test()
async def master_to_target(dut):
    n, seed = int(os.environ["ORACLE_N"]), int(os.environ["ORACLE_SEED"])
    cases = []
    for k in range(1, n + 1):
        rng = random.Random(seed * 7919 + k)
        my = rng.randrange(0x08, 0x78)
        speed = rng.choice([rng.uniform(200e3, 800e3), 400e3, 800e3])
        chip = Chip("i2c_pair")
        chip.write(NODE, "my_addr", my)
        br = Bridge(dut, chip, PINS)
        m = I2cMaster(sda=dut.sda, sda_o=dut.sda_o, scl=dut.scl, scl_o=dut.scl_o, speed=speed)
        chip.start(NODE, "target")
        await br.run(200)
        done = [False]
        mm, log = [], []
        want_writes, pushed = [], []

        async def tx():
            for _ in range(rng.randint(1, 3)):
                kind = rng.choice(["write", "read", "write_read", "absent"])
                addr = my if kind != "absent" else rng.choice([a for a in range(0x08, 0x78) if a != my])
                reg = rng.randrange(256)
                data = [rng.randrange(256) for _ in range(rng.randint(1, 6))]
                log.append(f"{kind} {addr:#x} reg {reg:#x} {[hex(x) for x in data]}")
                if kind in ("read", "write_read"):
                    for b in data:
                        chip.push(NODE, "read_data", 8, b)
                    pushed.extend(data)
                await m.send_start()
                if kind in ("write", "write_read", "absent"):
                    acks = [await m.send_byte(addr << 1)]
                    body = [reg] + (data if kind != "write_read" else [])
                    for b in body:
                        acks.append(await m.send_byte(b))
                    want = [0] * len(acks) if kind != "absent" else [1] * len(acks)
                    if acks != want:
                        mm.append({"t": chip.cycle, "what": f"{kind} {addr:#x}: ACK bits {acks}, expected {want}"})
                    if kind == "write":
                        want_writes.extend(((reg + i) & 0xFF) << 8 | b for i, b in enumerate(data))
                if kind in ("read", "write_read"):
                    if kind == "write_read":
                        await m.send_start()  # bus active: a repeated START
                    a = await m.send_byte((addr << 1) | 1)
                    if a:
                        mm.append({"t": chip.cycle, "what": f"{kind} {addr:#x}: read address NACKed"})
                    got = [await m.recv_byte(i == len(data) - 1) for i in range(len(data))]
                    if got != data:
                        mm.append({"t": chip.cycle, "what": f"{kind} {addr:#x}: master read {[hex(x) for x in got]}, host pushed {[hex(x) for x in data]}"})
                await m.send_stop()
                await Timer(int(rng.uniform(2, 30)), "us")
            done[0] = True

        cocotb.start_soon(tx())
        await br.run_until(lambda: done[0], limit=3_000_000)
        await br.run(300)
        got = chip.drain(NODE, "writes")
        if chip.mode == "rtl":  # the RTL's own pops (cosim.Chip.final)
            got = chip.final(NODE, "writes")
        if got != want_writes:
            mm.append({"t": -1, "what": f"host popped {[hex(x) for x in got]}, expected (reg, byte) {[hex(x) for x in want_writes]}"})
        rtl = chip.mode == "rtl"
        left = 0 if rtl else chip.level(NODE, "read_data")  # (the RTL's level: not read)
        if left:
            mm.append({"t": -1, "what": f"{left} pushed read byte(s) not read by the master"})
        st = chip.status_now(NODE) if rtl else chip.status(NODE)
        if st not in ("busy",):
            mm.append({"t": -1, "what": f"target status {st}, expected busy (still serving)"})
        info = f"addr={my:#x} speed={speed/1e3:.0f}k " + "; ".join(log)
        if mm:
            info += " | sigrok: " + bus_annotations(br)[:1500]
        cases.append({"name": f"i2c_target#{k}", "mismatches": mm, "info": info})
        chip.close()
    write_results(cases)


class StretchingMemory(I2cMemory):
    """cocotbext's I2cMemory; only its handlers take time (I2cDevice holds
    SCL low around them: clock stretching)."""

    def __init__(self, *a, rng=None, max_us=40, **kw):
        super().__init__(*a, **kw)
        self.rng, self.max_us, self.stretches = rng, max_us, []

    async def _stretch(self):
        if self.rng.random() < 0.6:
            us = self.rng.uniform(0, self.max_us)
            self.stretches.append(round(us, 1))
            await Timer(int(us * 1000), "ns")

    async def handle_write(self, data):
        await self._stretch()
        await super().handle_write(data)

    async def handle_read(self):
        await self._stretch()
        return await super().handle_read()


@cocotb.test()
async def controller_to_memory(dut):
    n, seed = int(os.environ["ORACLE_N"]), int(os.environ["ORACLE_SEED"])
    cases = []
    # one model for the run (I2cDevice keeps no handle to its coroutine, so
    # it cannot be stopped); each case gives it a new address, contents, rng
    mem = StretchingMemory(sda=dut.sda, sda_o=dut.sda_o, scl=dut.scl, scl_o=dut.scl_o, addr=0x50, size=256, rng=random.Random(0))
    for k in range(1, n + 1):
        rng = random.Random(seed * 104729 + k)
        maddr = rng.randrange(0x08, 0x78)
        absent = rng.random() < 0.2
        dev = maddr if not absent else rng.choice([a for a in range(0x08, 0x78) if a != maddr])
        reg = rng.randrange(256)
        chip = Chip("i2c_pair")
        br = Bridge(dut, chip, PINS)
        mem.addr, mem.rng, mem.stretches = maddr, rng, []
        contents = bytes(rng.randrange(256) for _ in range(256))
        mem.write_mem(0, contents)
        chip.write(NODE, "device", dev)
        chip.write(NODE, "register", reg)
        await br.run(200)
        chip.start(NODE, "read_register")
        rtl = chip.mode == "rtl"
        stat = (lambda: chip.status_now(NODE)) if rtl else (lambda: chip.status(NODE))
        if rtl:  # the RTL's status, polled over its host every 2000 cycles
            while stat() in ("busy", "idle"):
                await br.run(2000)
                if chip.cycle > 600_000:
                    break
        else:
            await br.run_until(lambda: stat() not in ("busy",), limit=600_000)
        await br.run(200)
        st = stat()
        mm = []
        if absent:
            if st != f"failed {ERR_NACK}":
                mm.append({"t": chip.cycle, "what": f"absent device {dev:#x}: status {st}, expected failed {ERR_NACK} (Nack)"})
        else:
            v = chip.final_read(NODE, "value") if rtl else chip.read(NODE, "value")
            if st != "done":
                mm.append({"t": chip.cycle, "what": f"status {st}, expected done"})
            elif v != contents[reg]:
                mm.append({"t": chip.cycle, "what": f"value {v:#x}, memory[{reg:#x}] = {contents[reg]:#x}"})
        info = f"mem={maddr:#x} dev={dev:#x} reg={reg:#x} stretches(us)={mem.stretches}"
        if mm:
            info += " | sigrok: " + bus_annotations(br)[:1500]
        cases.append({"name": f"i2c_controller#{k}", "mismatches": mm, "info": info})
        chip.close()
    write_results(cases)
