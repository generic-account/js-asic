"""CAN 2.0 (dsl/examples/can.ml, 500 kbit/s) and CAN FD (dsl/fanout/can_fd.ml,
125 kbit/s nominal) against sigrok's `can` decoder.

Per frame on the bus: the decoder's (format, id, RTR, DLC, bytes), its
CRC-sequence and ACK-slot annotations. Checked against
  - the frames the hosts pushed (each exactly once on the bus),
  - the frames each receiver popped (all frames sent by the other nodes),
  - the CRC-15 the frame must carry (ISO 11898-1 10.4.2.6, computed here
    from the host's frame: the decoder itself does not check CRCs),
  - an ACK in every frame (two nodes on the bus, both error-free).
"""

import re
import otrace
from checks import check
from otrace import CaseResult, Mismatch, ann_near

# ------------------------------------------------------------ helpers


def crc15(bits):
    r = 0
    for b in bits:
        f = b ^ ((r >> 14) & 1)
        r = ((r << 1) & 0x7FFF) ^ (0x4599 if f else 0)
    return r


def msb(v, n):
    return [(v >> (n - 1 - i)) & 1 for i in range(n)]


def classic_crc(f):
    """CRC-15 over SOF..data (unstuffed), r1 = r0 = 0."""
    if not f["ext"]:
        bits = [0] + msb(f["id"], 11) + [f["rtr"], 0, 0] + msb(f["dlc"], 4)
    else:
        bits = [0] + msb(f["id"] >> 18, 11) + [1, 1] + msb(f["id"] & 0x3FFFF, 18) + [f["rtr"], 0, 0] + msb(f["dlc"], 4)
    if not f["rtr"]:
        for b in f["data"]:
            bits += msb(b, 8)
    return crc15(bits)


def unpack99(v):
    """can.ml's packed frame: ide(1) id(11) id_ext(18) rtr(1) dlc(4) data(64)."""
    data64 = v & ((1 << 64) - 1)
    dlc = (v >> 64) & 0xF
    rtr = (v >> 68) & 1
    ext_id = (v >> 69) & 0x3FFFF
    id11 = (v >> 87) & 0x7FF
    ide = (v >> 98) & 1
    n = 0 if rtr else min(dlc, 8)
    return {"ext": ide, "id": (id11 << 18 | ext_id) if ide else id11, "rtr": rtr, "dlc": dlc,
            "data": tuple((data64 >> (56 - 8 * i)) & 0xFF for i in range(n))}


def show(f):
    return f"{'FD ' if f.get('fd') else ''}{'ext' if f['ext'] else 'std'} {f['id']:#x}{' rtr' if f['rtr'] else ''} dlc {f['dlc']} [{' '.join('%02x' % b for b in f['data'])}]"


def key(f):
    return (f["ext"], f["id"], f["rtr"], f["dlc"], f["data"])


def decode(bench, net, nominal, fast=None, tail=0, split=False):
    """split: decode each frame on its own (a fresh decoder from each SOF
    after >= 10 recessive bits): for FD, where sigrok's frame end falls 2
    bits after ours and would run into the next frame's SOF."""
    if not split:
        return decode1(bench.session(tail=tail), net, nominal, fast)
    import srd_shim
    sig = bench.nets[net]
    bit = otrace.SAMPLERATE // nominal
    sofs, last_rise = [], -10**9
    lvl = sig.init
    for t, v in zip(sig.times, sig.vals):
        if v == 0 and t - last_rise >= 10 * bit:
            sofs.append(t)
        if v == 1:
            last_rise = t
    frames, d = [], None
    for i, s0 in enumerate(sofs):
        end = sofs[i + 1] - bit if i + 1 < len(sofs) else bench.cycles + tail
        edges = [(t, v) for t, v in zip(sig.times, sig.vals) if s0 <= t < end]
        # the bus idles (recessive) after the segment, long enough for the decoder's EOF
        if edges and edges[-1][1] == 0:
            edges.append((end, 1))
        seg = srd_shim.Session(otrace.SAMPLERATE, {net: srd_shim.Signal(1, edges)}, end + 20 * bit)
        f, d = decode1(seg, net, nominal, fast)
        frames += f
    return frames, d


def decode1(s, net, nominal, fast=None):
    d = s.add("can", {"can_rx": net}, {"nominal_bitrate": nominal, "fast_bitrate": fast or nominal, "sample_point": 75.0})
    s.run()
    frames = []
    crcs = [(ss, int(t[0].split("0x")[1], 16)) for ss, es, cid, t in d.annotations(("crc-sequence",))]
    acks = [(ss, t[0].endswith("NACK")) for ss, es, cid, t in d.annotations(("ack-slot",))]
    for ss, es, py in d.python:
        ftype, fullid, rtr_type, dlc, data = py
        crc = next((c for t, c in crcs if ss <= t <= es), None)
        nack = next((n for t, n in acks if ss <= t <= es), None)
        frames.append({"ss": ss, "ext": int(ftype == "extended"), "id": fullid, "rtr": int(rtr_type == "remote"), "dlc": dlc,
                       "data": tuple(data) if rtr_type != "remote" else (), "crc": crc, "nack": nack})
    return frames, d


def match_frames(want, got, d, what):
    """want: host frames, each once on the bus, any order."""
    mm = []
    left = list(want)
    for g in got:
        k = key(g)
        hit = next((w for w in left if key(w) == k), None)
        if hit is None:
            mm.append(Mismatch(g["ss"], f"{what}: unexpected frame on the bus: {show(g)}", ann_near(d, g["ss"])))
            continue
        left.remove(hit)
        if "crc" in g and g.get("fd") is None and g["crc"] is not None and g["crc"] != classic_crc(hit):
            mm.append(Mismatch(g["ss"], f"{what}: CRC-15 {g['crc']:#06x}, the frame needs {classic_crc(hit):#06x}: {show(g)}"))
        if g.get("nack"):
            mm.append(Mismatch(g["ss"], f"{what}: NACK in the ACK slot: {show(g)}"))
    for w in left:
        mm.append(Mismatch(-1, f"{what}: frame never decoded on the bus: {show(w)}"))
    return mm


def compare_multiset(want, got, what):
    mm = []
    w = sorted(map(key, want))
    g = sorted(map(key, got))
    if w != g:
        missing = [x for x in w if x not in g]
        extra = [x for x in g if x not in w]
        mm.append(Mismatch(-1, f"{what}: missing {missing}, extra {extra}"))
    return mm


# ------------------------------------------------------------ classic CAN


def can_classic(tr):
    mm = []
    info = []
    for b in tr.benches:
        gids = b.chips
        pushes = {g: [unpack99(v) for v in tr.values("push", "can_node", "tx_queue", g)] for g in gids}
        if not any(pushes.values()):
            continue
        net = b.net_for("uo1") if any(p == "uo1" for ps in b.pins.values() for _, p in ps) else b.net_for("uo0")
        got, d = decode(b, net, 500_000)
        if d.error:
            mm.append(Mismatch(-1, f"decoder error: {d.error}"))
        allw = [f for g in gids for f in pushes[g]]
        bus = match_frames(allw, got, d, "bus")
        # sigrok's can reads DLC data bytes after a remote frame's DLC > 0
        # and loses the frame grid: what it decodes after one is not ours
        lost = False
        for m in bus:
            if lost and not re.search(r"rtr dlc [1-9]", m.what):
                m.what += " [after a remote frame with DLC > 0]"
            if re.search(r"rtr dlc [1-9]", m.what):
                lost = True
        mm += bus
        for g in gids:
            if not tr.host("start", "can_node", "node", g):
                continue
            popped = [unpack99(v) for v in tr.values("pop", "can_node", "rx_frames", g)]
            want = [f for h in gids if h != g for f in pushes[h]]
            mm += compare_multiset(want, popped, f"chip {g} delivered")
        info.append(f"{len(got)} frames decoded")
    return CaseResult(tr.name, mm, info="; ".join(info))


check(protocol="can", oracle="sigrok can", kind="board", tests=("can", "can_arbitration", "probe_and_can"), fn=can_classic,
      direction="board tests: bus vs hosts")
check(protocol="can", oracle="sigrok can", kind="gen", scen="can_classic", fn=can_classic, cases=60,
      direction="our TX/RX -> decoder",
      note="2 nodes, 1-3 frames each, random std/ext ids, data/remote, DLC 0-8, simultaneous starts (arbitration)",
      known=((r"rtr dlc [1-9]", "oracle limitation"), (r"\[after a remote frame with DLC > 0\]", "oracle limitation")))


# ------------------------------------------------------------ CAN FD


def unpack36(v):
    """can_fd.ml's head: ide(1) id(11) id_ext(18) brs(1) esi(1) dlc(4)."""
    dlc = v & 0xF
    brs = (v >> 5) & 1
    ext_id = (v >> 6) & 0x3FFFF
    id11 = (v >> 24) & 0x7FF
    ide = (v >> 35) & 1
    return {"ext": ide, "id": (id11 << 18 | ext_id) if ide else id11, "rtr": 0, "dlc": dlc, "brs": brs}


DLC_LEN = [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 16, 20, 24, 32, 48, 64]


def fd_frames(tr, g):
    """The frames chip g's host queued: heads with their bytes (pushed before each head)."""
    out = []
    data = tr.values("push", "can_fd_node", "tx_data", g)
    pos = 0
    for v in tr.values("push", "can_fd_node", "tx_heads", g):
        f = unpack36(v)
        n = DLC_LEN[f["dlc"]]
        f["data"] = tuple(data[pos:pos + n])
        pos += n
        out.append(f)
    return out


def fd_delivered(tr, g):
    """The good heads the host popped, with their bytes: the hosts pop all
    heads and all bytes (in either order), so a good head's bytes are the
    next DLC-many of rx_data. Bad heads (0) are counted."""
    out, bad = [], 0
    data = tr.values("pop", "can_fd_node", "rx_data", g)
    pos = 0
    for v in tr.values("pop", "can_fd_node", "rx_heads", g):
        if v >> 36:
            f = unpack36(v & ((1 << 36) - 1))
            n = DLC_LEN[f["dlc"]]
            f["data"] = tuple(data[pos:pos + n])
            pos += n
            out.append(f)
        else:
            bad += 1
    if pos != len(data):
        bad += 1000  # bytes left over: flagged below
    return out, bad


def can_fd(tr):
    mm = []
    info = []
    for b in tr.benches:
        gids = b.chips
        pushes = {g: fd_frames(tr, g) for g in gids}
        if not any(pushes.values()):
            continue
        got, d = decode(b, b.net_for("uo0"), 125_000, split=True)
        if d.error:
            mm.append(Mismatch(-1, f"decoder error: {d.error}"))
        for f in got:
            f["fd"] = True
        allw = [f for g in gids for f in pushes[g]]
        bus = match_frames(allw, got, d, "bus")
        # sigrok's can reads DLC data bytes after a remote frame's DLC > 0
        # and loses the frame grid: what it decodes after one is not ours
        lost = False
        for m in bus:
            if lost and not re.search(r"rtr dlc [1-9]", m.what):
                m.what += " [after a remote frame with DLC > 0]"
            if re.search(r"rtr dlc [1-9]", m.what):
                lost = True
        mm += bus
        for g in gids:
            if not tr.host("start", "can_fd_node", "node", g):
                continue
            popped, bad = fd_delivered(tr, g)
            want = [f for h in gids if h != g for f in pushes[h]]
            mm += compare_multiset(want, popped, f"chip {g} delivered")
            if bad >= 1000:
                mm.append(Mismatch(-1, f"chip {g}: rx_data bytes left over after the good heads"))
            if bad % 1000:
                mm.append(Mismatch(-1, f"chip {g}: {bad % 1000} frame(s) delivered as bad"))
        info.append(f"{len(got)} frames decoded")
    return CaseResult(tr.name, mm, info="; ".join(info))


# can_fd.ml's CRC field is the stuff count (3 + parity) and a CRC-21, 25 bits
# with no fixed stuff bits (its documented GAPs); ISO 11898-1:2015 has 27
# (CRC-17, DLC <= 10) or 32 (CRC-21) bits with the fixed stuff bits, which
# is where sigrok looks for the ACK slot: it reads our EOF there.
FD_KNOWN = ((r"NACK in the ACK slot: FD ", "DSL semantics"),)

check(protocol="can_fd", oracle="sigrok can (FD)", kind="board", tests=("can_fd", "can_fd_arbitration"), fn=can_fd,
      direction="board tests: bus vs hosts", known=FD_KNOWN,
      note="NACKs: sigrok places the ACK slot after an ISO CRC field (27/32 bits); can_fd.ml sends 25 (GAPs: CRC-21 always, no fixed stuff bits)")
check(protocol="can_fd", oracle="sigrok can (FD)", kind="gen", scen="can_fd", fn=can_fd, cases=30,
      direction="our TX/RX -> decoder", known=FD_KNOWN,
      note="2 nodes, 1-2 frames each, random std/ext ids, DLC 0-15 (up to 64 bytes), BRS 0 (can_fd.ml has no data phase); NACKs as on the board tests")
