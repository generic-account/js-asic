"""10BASE-T (dsl/examples/eth10.ml, the ethernet board: td uo0, td_en uo1,
rd ui0; two chips, A's td to B's rd).

sigrok has no 10BASE-T decoder. Oracle: a Manchester decoder written here
from IEEE 802.3 7.3.1.1 (a 1 is low then high; the bit clock recovered
from the preamble's transitions, not from our grid), zlib's CRC-32 for the
FCS, and scapy's Ether for the header. Checked on A's td: 7 x 55 + D5,
each frame's bytes are the host's, the FCS is right; on B: rx_bytes are
the frame and FCS, rx_status Ok with the length.
Reverse (cosim/rev_eth.py): scapy-built frames, Manchester-encoded here
with a clock error up to +-0.01 % (802.3 14.3.1.2.1) and edge jitter,
into our eth_rx.
"""

import statistics
import zlib

from checks import check
from otrace import CaseResult, Mismatch

SFD = [1, 0, 1, 0, 1, 0, 1, 1]  # D5, bit 0 first


def windows(en, cycles):
    """td_en high intervals."""
    out, start = [], (0 if en.init else None)
    for t, v in zip(en.times, en.vals):
        if v and start is None:
            start = t
        elif not v and start is not None:
            out.append((start, t))
            start = None
    if start is not None:
        out.append((start, cycles))
    return out


def manchester(td, lo, hi):
    """Bits of the Manchester signal td in [lo, hi): the first transition
    leaves idle, the next is the first mid-bit one; a transition more
    than 3/4 bit after the last mid-bit one is the next mid-bit one, its
    new level the bit."""
    tr = [(t, v) for t, v in zip(td.times, td.vals) if lo <= t < hi]
    if len(tr) < 20:
        return [], None
    gaps = [b[0] - a[0] for a, b in zip(tr[1:21], tr[2:22])]
    T = statistics.median(gaps)
    bits, last = [tr[1][1]], tr[1][0]
    for t, v in tr[2:]:
        if t - last > 1.5 * T:
            break
        if t - last > 0.75 * T:
            bits.append(v)
            last = t
    return bits, T


def frames_on(b, td_net, en_net):
    out = []
    for lo, hi in windows(b.nets[en_net], b.cycles):
        bits, T = manchester(b.nets[td_net], lo, hi + 10)
        if len(bits) < 64 * 8:
            continue  # a link pulse or a collision fragment
        try:
            k = next(i for i in range(len(bits) - 8) if bits[i:i + 8] == SFD)
        except StopIteration:
            out.append((lo, None, "no SFD", T))
            continue
        pre = bits[:k]
        body = bits[k + 8:]
        data = bytes(sum(body[8 * j + i] << i for i in range(8)) for j in range(len(body) // 8))
        out.append((lo, data, pre, T))
    return out


def split(lengths, words):
    """The frames the host queued: tx_bytes carries two bytes a word, low
    first (eth10.ml: the host driver's packing), a frame's last word its
    last byte alone when its length is odd."""
    out, i = [], 0
    for n in lengths:
        k = (n + 1) // 2
        bs = [b for w in words[i:i + k] for b in (w & 0xFF, w >> 8)]
        out.append(bytes(bs[:n]))
        i += k
    return out


def run(tr):
    from scapy.layers.l2 import Ether

    b = tr.benches[0]
    mm, info = [], []
    want = split(tr.values("push", "eth_tx", "tx_length", b.chips[0]), tr.values("push", "eth_tx", "tx_bytes", b.chips[0]))
    td = "a_td" if "a_td" in b.nets else b.net_for("uo0")  # board test: the scenario's net names
    en = "a_en" if "a_en" in b.nets else b.net_for("uo1")
    got = frames_on(b, td, en)
    if len(got) != len(want):
        mm.append(Mismatch(-1, f"{len(got)} frames on A's td, host queued {len(want)}"))
    for i, ((t, data, pre, T), w) in enumerate(zip(got, want)):
        if data is None:
            mm.append(Mismatch(t, f"frame {i}: no SFD"))
            continue
        if pre != [1, 0] * 28:
            mm.append(Mismatch(t, f"frame {i}: preamble {len(pre)} bits, not 7 x 55: {pre[:16]}..."))
        frame, fcs = data[:-4], data[-4:]
        if zlib.crc32(frame) != int.from_bytes(fcs, "little"):
            mm.append(Mismatch(t, f"frame {i}: FCS {fcs.hex()}, CRC-32 of the frame {zlib.crc32(frame):08x}"))
        if frame != w:
            mm.append(Mismatch(t, f"frame {i}: {len(frame)} bytes on the wire, host queued {len(w)}; first diff at "
                                  f"{next((j for j in range(min(len(frame), len(w))) if frame[j] != w[j]), min(len(frame), len(w)))}"))
        e = Ether(frame)
        if e.dst != ":".join(f"{x:02x}" for x in w[:6]) or e.type != int.from_bytes(w[12:14], "big"):
            mm.append(Mismatch(t, f"frame {i}: scapy reads dst {e.dst} type {e.type:#06x}"))
        info.append(f"{len(frame)}B T={T}")
    # B: the bench's second chip (the board test's benches: B's own, chip 1)
    bchip = b.chips[1] if len(b.chips) > 1 else 1
    rx = bytes(tr.values("pop", "eth_rx", "rx_bytes", bchip))
    want_rx = b"".join(d for _, d, _, _ in got if d)
    if rx != want_rx:
        mm.append(Mismatch(-1, f"B received {len(rx)} bytes, the frames + FCS on the wire are {len(want_rx)}"))
    st = tr.values("pop", "eth_rx", "rx_status", bchip)
    want_st = [len(d) for _, d, _, _ in got if d]  # Ok (0) @: length with the FCS
    if st != want_st:
        mm.append(Mismatch(-1, f"B rx_status {[hex(x) for x in st]}, expected Ok with {want_st}"))
    if tr.notes.get("rx_overflow") == "true":
        mm.append(Mismatch(-1, "B's rx_bytes overflowed (host too slow)"))
    return CaseResult(tr.name, mm, info="; ".join(info))


ORACLE = "Manchester decode (802.3 7.3.1.1) + zlib CRC-32 + scapy Ether"
check(protocol="ethernet", oracle=ORACLE, kind="board", tests=("ethernet",), fn=run, direction="board test: A's td vs hosts")
check(protocol="ethernet", oracle=ORACLE, kind="gen", scen="ethernet", fn=run, cases=30, direction="our TX -> decoder, our RX",
      note="1..2 frames, random MACs/EtherType, 60..300 bytes; 1 in 8 cases one 1514-byte frame alone (tx_bytes holds 1514)")


def reverse(n, seed, workdir):
    import cosim
    return cosim.run_cocotb("top_eth.v", "rev_eth", "scapy_frames_to_rx", workdir, {"ORACLE_N": n, "ORACLE_SEED": seed})


check(protocol="ethernet", oracle="scapy Ether frames, Manchester-encoded in test", kind="reverse", fn=reverse, cases=20,
      direction="model TX -> our RX",
      note="scapy-built frames (FCS by zlib), clock error +-0.01 %, +-5 ns edge jitter. "
           "Fixed (r4-oracles): the receiver's Manchester middle threshold floored 3/4 bit to 4 of 6 "
           "cycles, so from +-2 ns a bit boundary's transition one sample late was taken for a "
           "middle; now (3p+3)/4 = 5 (interp.ml manchester_gap, barrel_lower). Limit: sweep.py.")
