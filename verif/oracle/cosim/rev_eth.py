"""Reverse 10BASE-T: scapy builds Ethernet II frames (random MACs,
EtherType, payload; FCS from zlib's CRC-32), the test Manchester-encodes
them (802.3 7.3.1.1: preamble 7 x 55, SFD D5, bit 0 first, a 1 low then
high) with a clock error of up to +-0.01 % (14.3.1.2.1) and +-5 ns of edge
jitter, and drives our eth_rx (the ethernet board, rd = ui0). 15 % of
frames get a corrupted FCS. The host must pop exactly the frame and FCS
bytes, and rx_status Ok (or Bad_fcs) with the length.
cocotbext-eth only models MII/GMII/RGMII/XGMII, not the 10BASE-T wire.
"""

import os
import random
import zlib

import cocotb
from cocotb.triggers import Timer
from scapy.layers.l2 import Ether
from scapy.packet import Raw

from cosim import Bridge, Chip, write_results

BAD_FCS = 3  # type rx_status = Ok | Short | Long | Bad_fcs


def mac(rng):
    return ":".join(f"{x:02x}" for x in [rng.randrange(128) * 2] + [rng.randrange(256) for _ in range(5)])


@cocotb.test()
async def scapy_frames_to_rx(dut):
    n, seed = int(os.environ["ORACLE_N"]), int(os.environ["ORACLE_SEED"])
    cases = []
    for k in range(1, n + 1):
        rng = random.Random(seed * 6151 + k)
        payload = bytes(rng.randrange(256) for _ in range(rng.randint(46, 186)))
        frame = bytes(Ether(dst=mac(rng), src=mac(rng), type=rng.choice([0x0800, 0x88B5, 0x86DD, rng.randrange(0x600, 0x10000)])) / Raw(payload))
        fcs = zlib.crc32(frame).to_bytes(4, "little")
        bad = rng.random() < 0.15
        if bad:
            fcs = bytes([fcs[0] ^ (1 << rng.randrange(8))]) + fcs[1:]
        wire = bytes([0x55] * 7 + [0xD5]) + frame + fcs
        bits = [(byte >> i) & 1 for byte in wire for i in range(8)]
        ppm = float(os.environ.get("ORACLE_ETH_PPM", "100"))
        jit = float(os.environ.get("ORACLE_ETH_JITTER_PS", "5000"))
        err = rng.uniform(-ppm, ppm) * 1e-6
        half_ps = 50_000 * (1 + err)
        chip = Chip("eth_rx_only")  # the ethernet board's receiver (its image builds; the board's does not)
        chip.start("eth_rx", "receive_frames")
        br = Bridge(dut, chip, [("in", "ui0", "eth_rd")])
        done = [False]

        async def drive():
            t = 0.0  # ideal time, ps
            now = 0
            for b in bits:
                for lvl in (1 - b, b):
                    target = t + rng.uniform(-jit, jit)
                    if target > now:
                        await Timer(int(target - now), "ps")
                        now = int(target)
                    dut.eth_rd.value = lvl
                    t += half_ps
            await Timer(int(t - now + half_ps), "ps")
            dut.eth_rd.value = 1  # idle
            done[0] = True

        await br.run(100)
        cocotb.start_soon(drive())
        got = []
        while not done[0]:
            await br.run(200)
            got += chip.drain("eth_rx", "rx_bytes")
        await br.run(600)
        got += chip.drain("eth_rx", "rx_bytes")
        st = chip.drain("eth_rx", "rx_status")
        if chip.mode == "rtl":  # the RTL's own pops (cosim.Chip.final)
            got, st = chip.final("eth_rx", "rx_bytes"), chip.final("eth_rx", "rx_status")
        mm = []
        want = list(frame + fcs)
        if chip.mode == "rtl":
            # the test host pops a byte in ~160 cycles over SPI, the line
            # brings one every 48: the RTL's 16-byte FIFO overflows after
            # ~24 bytes, so the first 20 are compared, not the status
            got, want, st, bad = got[:20], want[:20], [], None
        if got != want:
            j = next((i for i in range(min(len(got), len(want))) if got[i] != want[i]), min(len(got), len(want)))
            mm.append({"t": -1, "what": f"rx_bytes: {len(got)} bytes, sent {len(want)} (frame + FCS); first difference at {j}"})
        want_st = [((BAD_FCS if bad else 0) << 16) | len(want)] if bad is not None else []
        if st != want_st:
            mm.append({"t": -1, "what": f"rx_status {[hex(x) for x in st]}, expected {[hex(x) for x in want_st]}{' (bad FCS)' if bad else ''}"})
        if jit > 0:  # checks/eth.py: the Manchester middle threshold
            for m in mm:
                m["what"] += " [jittered]"
        cases.append({"name": f"eth_rx#{k}", "mismatches": mm,
                      "info": f"{len(frame)}B clock {err*1e6:+.0f} ppm{' bad FCS' if bad else ''}"})
        chip.close()
    write_results(cases)
