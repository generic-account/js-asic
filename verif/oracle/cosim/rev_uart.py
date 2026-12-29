"""Reverse UART: cocotbext-uart drives our receiver and receives from our
transmitter (the `uart` board: transmitter tx = uo0, receiver rx = ui0).

UartSource has no parity, so each character is sent as a 10-bit word:
the byte, its even parity bit, and a 10th bit that is 1 (an extra stop
bit) or, for a framing error, 0. Per case: a random divisor, a baud error
of up to +-2.5 % against 60 MHz/divisor, 1, 1.5 or 2 stop bits, random idle
gaps; 15 % of characters get a flipped parity bit and 8 % a framing error.
The host must pop exactly: the byte (0 @: byte), 0x101 for parity, 0x102
for framing.
"""

import os
import random

import cocotb
from cocotb.triggers import Timer
from cocotbext.uart import UartSink, UartSource

from cosim import Bridge, Chip, sigrok, write_results


def parity(b):
    return bin(b).count("1") & 1


@cocotb.test()
async def uart_source_to_rx(dut):
    n, seed = int(os.environ["ORACLE_N"]), int(os.environ["ORACLE_SEED"])
    cases = []
    for k in range(1, n + 1):
        rng = random.Random(seed * 100003 + k)
        div = rng.choice([rng.randint(16, 40), rng.randint(16, 300)])
        err = rng.uniform(-0.025, 0.025)
        baud = 60e6 / div * (1 + err)
        stop = rng.choice([1, 1.5, 2])
        chars = []
        for _ in range(rng.randint(1, 12)):
            b = rng.randrange(256)
            r = rng.random()
            kind = "parity" if r < 0.15 else "framing" if r < 0.23 else "ok"
            chars.append((b, kind))
        chip = Chip("uart")
        chip.write("receiver", "baud_divisor", div)
        chip.start("receiver", "receive_bytes")
        src = UartSource(dut.uart_rx, baud=baud, bits=10, stop_bits=stop)
        br = Bridge(dut, chip, [("in", "ui0", "uart_rx")])
        done = [False]

        async def feed():
            for b, kind in chars:
                p = parity(b) ^ (kind == "parity")
                w = b | (p << 8) | ((0 if kind == "framing" else 1) << 9)
                await src.write([w])
                await src.wait()
                if rng.random() < 0.4:
                    await Timer(int(rng.uniform(0, 12) * 1e9 / baud), "ns")
            done[0] = True

        # the line idles high for 2 characters first: the receiver needs a falling start edge
        await br.run(22 * div)
        cocotb.start_soon(feed())
        await br.run_until(lambda: done[0], limit=40 * 11 * div * (len(chars) + 2))
        await br.run(int(13 * div))
        got = chip.drain("receiver", "rx_data")
        if chip.mode == "rtl":  # the RTL's own pops (cosim.Chip.final)
            got = chip.final("receiver", "rx_data")
        want = [{"ok": b, "parity": 0x101, "framing": 0x102}[kind] for b, kind in chars]
        mm = []
        for i in range(max(len(want), len(got))):
            w = f"{want[i]:#x}" if i < len(want) else "nothing"
            g = f"{got[i]:#x}" if i < len(got) else "nothing"
            if w != g:
                kinds = chars[i][1] if i < len(chars) else "-"
                mm.append({"t": -1, "what": f"word {i} ({kinds}): expected {w}, got {g}"})
        info = f"div={div} err={err*100:+.2f}% stop={stop} chars={[(hex(b), kd) for b, kd in chars]}"
        if mm:  # what sigrok reads on the same wire
            d = sigrok(br, "uart", {"rx": "ui0"}, {"baudrate": baud, "parity": "even"})
            info += " | sigrok: " + " ".join(t[0] for _, _, cid, t in d.annotations() if cid in ("rx-data", "rx-parity-err", "rx-warning"))
            info += f" | edges: {br.edges['ui0'][:24]}"
        cases.append({"name": f"uart_rx#{k}", "mismatches": mm, "info": info})
        src._run_cr.cancel() if hasattr(src._run_cr, "cancel") else src._run_cr.kill()
        chip.close()
    write_results(cases)


@cocotb.test()
async def tx_to_uart_sink(dut):
    """Our transmitter into cocotbext's UartSink at the exact baud, 9 bits:
    the byte and its parity (the sink does not check stop bits)."""
    n, seed = int(os.environ["ORACLE_N"]), int(os.environ["ORACLE_SEED"])
    cases = []
    for k in range(1, n + 1):
        rng = random.Random(seed * 100019 + k)
        div = rng.randint(16, 200)
        data = [rng.randrange(256) for _ in range(rng.randint(1, 12))]
        chip = Chip("uart")
        chip.write("transmitter", "baud_divisor", div)
        for b in data:
            chip.push("transmitter", "tx_data", 8, b)
        sink = UartSink(dut.uart_tx, baud=60e6 / div, bits=9, stop_bits=1)
        br = Bridge(dut, chip, [("out", "uo0", "uart_tx")])
        chip.start("transmitter", "send_bytes")
        await br.run(11 * div * (len(data) + 2))
        got = sink.read_nowait()
        words = list(got)
        mm = []
        want = [b | (parity(b) << 8) for b in data]
        for i in range(max(len(want), len(words))):
            w = f"{want[i]:#x}" if i < len(want) else "nothing"
            g = f"{words[i]:#x}" if i < len(words) else "nothing"
            if w != g:
                mm.append({"t": -1, "what": f"word {i}: expected {w}, got {g}"})
        cases.append({"name": f"uart_tx#{k}", "mismatches": mm, "info": f"div={div}"})
        sink._run_cr.kill()
        chip.close()
    write_results(cases)
