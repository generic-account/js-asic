"""LIN 2.2A (dsl/fanout/lin.ml): a commander chip (0) and a responder chip
(1) on one bus. sigrok's lin decoder (stacked on uart, at the commander's
bit time) reads every frame: PID and parity, data, checksum (two decoder
instances: LIN 2 enhanced and LIN 1 classic checksums). Expected frames,
statuses and delivered bytes are worked out from the hosts' operations:
the schedule, both nodes' tx_data and the responder's frame table.
"""

import otrace
from checks import check
from otrace import CaseResult, Mismatch

N = "lin_node"
CODES = ["Received", "Sent", "No_response", "Incomplete", "Checksum_error", "Framing_error", "Bit_error",
         "Sync_error", "Parity_error", "Bus_idle", "Wake_up"]


def pid_of(i):
    b = lambda k: (i >> k) & 1  # noqa: E731
    return i | ((b(0) ^ b(1) ^ b(2) ^ b(4)) << 6) | ((1 - (b(1) ^ b(3) ^ b(4) ^ b(5))) << 7)


def checksum_ok(init, data, ck):
    """LIN 2.3.1.5, the sum with carry (byte by byte) over init, data, checksum is 0xFF."""
    s = init
    for x in list(data) + [ck]:
        s += x
        if s > 255:
            s -= 255
    return s == 0xFF


def word_bytes(w):
    return [(w >> (8 * k)) & 0xFF for k in range(8)]


def expected(tr, cmd, rsp):
    """Per slot: (id, data or None, classic) and the statuses/bytes each host should pop."""
    table = tr.values("write", N, "frames", rsp)
    table = table[-1] if table else 0
    entries = [(table >> (11 * k)) & 0x7FF for k in range(4)]
    rsp_data = tr.values("push", N, "tx_data", rsp)
    cmd_data = list(tr.values("push", N, "tx_data", cmd))
    diag = lambda i: i in (0x3C, 0x3D)  # noqa: E731
    slots, st_c, st_r, by_c, by_r = [], [], [], [], []
    for e in tr.values("push", N, "schedule", cmd):
        i, cnt, pub, classic = e & 0x3F, ((e >> 6) & 7) + 1, (e >> 9) & 1, bool((e >> 10) & 1) or diag(e & 0x3F)
        p = pid_of(i)
        listed = [k for k in range(4) if (entries[k] >> 10) & 1 and entries[k] & 0x3F == i]
        if pub:
            data = word_bytes(cmd_data.pop(0))[:cnt]
            slots.append((i, data, classic))
            st_c.append((1 << 12) | (cnt << 8) | p)
            if listed and listed[0] > 0:
                k = listed[0]
                rc = ((entries[k] >> 6) & 7) + 1
                st_r.append((0 << 12) | (rc << 8) | p)
                by_r += data[:rc]
        elif listed and listed[0] == 0 and rsp_data:
            k = 0
            rc = ((entries[0] >> 6) & 7) + 1
            rclassic = bool((entries[0] >> 9) & 1) or diag(i)
            data = word_bytes(rsp_data[-1])[:rc]
            slots.append((i, data, rclassic))
            st_r.append((1 << 12) | (rc << 8) | p)
            st_c.append((0 << 12) | (cnt << 8) | p)
            by_c += data
        else:
            slots.append((i, None, classic))
            st_c.append((2 << 12) | (0 << 8) | p)
    return slots, st_c, st_r, by_c, by_r


def frames_of(inst):
    out = []
    for ss, es, cid, texts in inst.annotations():
        t = texts[0]
        if t.startswith("ID: "):
            out.append({"ss": ss, "id": int(t[4:6], 16), "parity_ok": "(ok)" in t, "data": [], "ck": None, "valid": None})
        elif t.startswith("Data: 0x") and out:
            out[-1]["data"].append(int(t[8:], 16))
        elif t.startswith("Checksum: 0x") and out:
            out[-1]["ck"] = int(t[12:], 16)
            out[-1]["valid"] = cid == "data"
    return out


def show_status(w):
    return f"{CODES[w >> 12] if (w >> 12) < len(CODES) else w >> 12} n={(w >> 8) & 15} pid={w & 0xFF:#04x}"


def lin(tr):
    b = tr.benches[0]
    cmd, rsp = b.chips[0], b.chips[1]
    bit = tr.values("write", N, "bit_cycles", cmd)[-1]
    s = b.session(tail=60 * bit)
    u = s.add("uart", {"rx": b.net_for("uo0")}, {"baudrate": otrace.SAMPLERATE / bit, "parity": "none", "stop_bits": 1.0})
    v2 = s.add("lin", {}, {"version": 2}, stack_on=u)
    v1 = s.add("lin", {}, {"version": 1}, stack_on=u)
    s.run()
    mm = []
    for d in (u, v1, v2):
        if d.error:
            mm.append(Mismatch(-1, f"decoder error: {d.error}"))
    f2, f1 = frames_of(v2), frames_of(v1)
    slots, st_c, st_r, by_c, by_r = expected(tr, cmd, rsp)
    for k in range(max(len(slots), len(f2))):
        if k >= len(f2):
            mm.append(Mismatch(-1, f"slot {k}: id {slots[k][0]:#x} never decoded"))
            continue
        g = f2[k]
        if k >= len(slots):
            mm.append(Mismatch(g["ss"], f"frame {k}: unexpected id {g['id']:#x}"))
            continue
        i, data, classic = slots[k]
        if g["id"] != i or not g["parity_ok"]:
            mm.append(Mismatch(g["ss"], f"slot {k}: id {g['id']:#x} parity {'ok' if g['parity_ok'] else 'bad'}, expected {i:#x}"))
        gd = g["data"] if g["ck"] is not None else []
        if (data or []) != gd:
            mm.append(Mismatch(g["ss"], f"slot {k} id {i:#x}: data {gd}, expected {data}"))
        if data is not None and g["ck"] is not None:
            valid = (f1[k]["valid"] if k < len(f1) else None) if classic else g["valid"]
            spec = checksum_ok(0 if classic else pid_of(i), g["data"], g["ck"])
            if not spec:
                mm.append(Mismatch(g["ss"], f"slot {k} id {i:#x}: {'classic' if classic else 'enhanced'} checksum {g['ck']:#04x} wrong (spec sum with carry)"))
            elif not valid:
                mm.append(Mismatch(g["ss"], f"slot {k} id {i:#x}: sigrok rejects checksum {g['ck']:#04x} that the spec's sum with carry accepts"))
    for chip_, want, what in ((cmd, st_c, "commander status"), (rsp, st_r, "responder status")):
        got = tr.values("pop", N, "status", chip_)
        if got != want:
            mm.append(Mismatch(-1, f"{what}: got [{'; '.join(map(show_status, got))}], expected [{'; '.join(map(show_status, want))}]"))
    for chip_, want, what in ((cmd, by_c, "commander rx_bytes"), (rsp, by_r, "responder rx_bytes")):
        got = tr.values("pop", N, "rx_bytes", chip_)
        if got != want:
            mm.append(Mismatch(-1, f"{what}: got {got}, expected {want}"))
    return CaseResult(tr.name, mm, info=f"bit={bit} slots={[(hex(i), d, c) for i, d, c in slots]}")


KNOWN = ((r"sigrok rejects checksum", "oracle limitation"),)

check(protocol="lin", oracle="sigrok lin (on uart)", kind="board", tests=("lin",), fn=lin, known=KNOWN,
      direction="board test: bus + both hosts")
check(protocol="lin", oracle="sigrok lin (on uart)", kind="gen", scen="lin", fn=lin, cases=40, known=KNOWN,
      direction="our commander/responder -> decoder",
      note="random schedule of 2-5 slots: IDs incl. 0x3C/0x3D, 1-8 bytes, classic/enhanced, published by either node or nobody; responder nominal bit time +-10 %")
