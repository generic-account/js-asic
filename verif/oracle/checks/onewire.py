"""1-Wire (dsl/fanout/onewire.ml: onewire_master, standard speed).

Oracle: sigrok `onewire_link` (reset/presence and slot timing, AN126-ish
limits) with `onewire_network` stacked on it (ROM command, ROM id, data
bytes), on the dq net of the board tests and of random cases against the
board tests' device models (ocaml/scen_onewire.ml). Each transaction the
host started is matched with one reset-delimited segment of the decoded
bus, and its ROM command, ROM id, written bytes, read bytes, CRC result
and search results are compared with what the host wrote and got.
"""

import re

from checks import check
from otrace import CaseResult, Mismatch

ROM_CMDS = [0xCC, 0x55, 0x3C, 0x69]


def crc8(bs):
    c = 0
    for b in bs:
        c ^= b
        for _ in range(8):
            c = (c >> 1) ^ 0x8C if c & 1 else c >> 1
    return c


def decode(bench, net="dq", tail=60000):
    s = bench.session(tail=tail)
    link = s.add("onewire_link", {"owr": net})
    nw = s.add("onewire_network", stack_on=link)
    s.run()
    events = []
    for ss, es, (code, val) in nw.python:
        events.append((ss, code, val))
    for ss, es, _, cid, texts in nw.ann:
        m = re.match(r"ROM command: 0x([0-9a-f]{2})", texts[0])
        if m:
            events.append((ss, "CMD", int(m.group(1), 16)))
    events.sort(key=lambda e: (e[0], e[1] != "RESET/PRESENCE"))
    warns = [(ss, t[0]) for ss, es, _, cid, t in link.ann if cid == "warnings"]
    segs = []
    for e in events:
        if e[1] == "RESET/PRESENCE":
            segs.append({"t": e[0], "presence": e[2], "cmd": None, "rom": None, "data": []})
        elif segs:
            sg = segs[-1]
            if e[1] == "CMD" and sg["cmd"] is None:
                sg["cmd"] = e[2]
            elif e[1] == "ROM":
                sg["rom"] = e[2]
            elif e[1] == "DATA":
                sg["data"].append(e[2])
    return segs, warns, link, nw


def param(tr, chip, inst, name, before):
    v = [h.value for h in tr.ops if h.op == "write" and h.chip == chip and h.inst == inst and h.port == name and h.at <= before]
    return v[-1] if v else 0


def check_bench(tr, b, model):
    ops = [h for h in tr.ops if h.chip in b.chips]
    segs, warns, link, nw = decode(b)
    mm = []
    for t, w in warns:
        mm.append(Mismatch(t, f"onewire_link warning: {w}"))
    for d in (link, nw):
        if d.error:
            mm.append(Mismatch(-1, f"decoder error: {d.error}"))
    starts = [i for i, h in enumerate(ops) if h.op == "start" and h.inst == "onewire_master"]
    si = 0
    last_device = False
    for k, i in enumerate(starts):
        h = ops[i]
        nxt = starts[k + 1] if k + 1 < len(starts) else len(ops)
        between = ops[i + 1:nxt]
        tx = [x.value for x in ops[(starts[k - 1] + 1 if k else 0):i] if x.op == "push" and x.port == "tx_bytes"]
        popped = [x.value for x in between if x.op == "pop" and x.port == "rx_bytes"]
        reads_of = {x.port: x.value for x in between if x.op == "read"}
        tag = f"{h.port}@{h.at}"
        if h.port == "search_first":
            last_device = False
        if h.port == "search_next" and last_device:
            continue  # Search_done: no bus activity
        if si >= len(segs):
            mm.append(Mismatch(h.at, f"{tag}: no reset on the bus"))
            break
        sg = segs[si]
        si += 1
        if not sg["presence"]:
            if model is None or not model.get("roms"):
                continue  # no device: the master fails No_presence; nothing else on the bus
            mm.append(Mismatch(sg["t"], f"{tag}: no presence pulse decoded"))
            continue
        if h.port == "command":
            rc = param(tr, h.chip, h.inst, "rom_command", h.at)
            rom = param(tr, h.chip, h.inst, "rom", h.at)
            writes = param(tr, h.chip, h.inst, "writes", h.at)
            reads = param(tr, h.chip, h.inst, "reads", h.at)
            crc_last = param(tr, h.chip, h.inst, "crc_last", h.at)
            if sg["cmd"] != ROM_CMDS[rc]:
                mm.append(Mismatch(sg["t"], f"{tag}: ROM command {sg['cmd']}, expected {ROM_CMDS[rc]:#x}"))
            if rc & 1 and sg["rom"] != rom:
                mm.append(Mismatch(sg["t"], f"{tag}: ROM id {sg['rom']:#018x} on the bus, the host wrote {rom:#018x}" if sg["rom"] is not None else f"{tag}: no ROM id decoded"))
            data = sg["data"]
            wr, rd = data[:writes], data[writes:]
            if wr != tx[:writes]:
                mm.append(Mismatch(sg["t"], f"{tag}: written bytes {[hex(x) for x in wr]}, host pushed {[hex(x) for x in tx[:writes]]}"))
            if len(rd) != reads:
                mm.append(Mismatch(sg["t"], f"{tag}: {len(rd)} read slots' bytes decoded, expected {reads}"))
            want_pop = rd[:-1] if crc_last and reads else rd
            if popped != want_pop:
                mm.append(Mismatch(sg["t"], f"{tag}: host popped {[hex(x) for x in popped]}, the bus carried {[hex(x) for x in want_pop]}"))
            if crc_last and reads and "crc_ok" in reads_of:
                ok = int(crc8(rd[:-1]) == rd[-1])
                if reads_of["crc_ok"] != ok:
                    mm.append(Mismatch(sg["t"], f"{tag}: crc_ok {reads_of['crc_ok']}, the bus's CRC byte says {ok}"))
            if model is not None and "scratch" in model:
                matched = rc == 0 or rom == model["roms"][0]
                want_rd = (model["scratch"][:reads] if matched else [0xFF] * reads)
                if rd != want_rd:
                    mm.append(Mismatch(sg["t"], f"{tag}: read bytes on the bus {[hex(x) for x in rd]}, the device sent {[hex(x) for x in want_rd]}"))
        elif h.port in ("search_first", "search_next"):
            alarm = param(tr, h.chip, h.inst, "alarm", h.at)
            want_cmd = 0xEC if alarm else 0xF0
            if sg["cmd"] != want_cmd:
                mm.append(Mismatch(sg["t"], f"{tag}: ROM command {sg['cmd']}, expected {want_cmd:#x}"))
            if "found" in reads_of and sg["rom"] != reads_of["found"]:
                mm.append(Mismatch(sg["t"], f"{tag}: found {reads_of['found']:#018x}, the bus's search wrote {sg['rom']}"))
            if "last" in reads_of:
                last_device = bool(reads_of["last"])
    extra = segs[si:]
    if extra:
        mm.append(Mismatch(extra[0]["t"], f"{len(extra)} more reset(s) on the bus than transactions"))
    return mm, segs


def check_trace(tr, model=None):
    """model: the device side's truth (gen cases): {"scratch": [...], "roms": [...], "target": rom}."""
    mm = []
    for b in tr.benches:
        mm += check_bench(tr, b, model)[0]
    if model is not None and "roms" in model and "scratch" not in model:
        found = [x.value for x in tr.ops if x.op == "read" and x.port == "found"]
        if sorted(found) != sorted(model["roms"]):
            mm.append(Mismatch(-1, f"search found {[hex(x) for x in found]}, devices {[hex(x) for x in model['roms']]}"))
        st = tr.notes.get("status", "").split(",")
        want = ["done"] * len(model["roms"]) + ["failed 4"]
        if st != want:
            mm.append(Mismatch(-1, f"search statuses {st}, expected {want}"))
    if model is not None and "scratch" in model and tr.notes.get("status") != "done":
        mm.append(Mismatch(-1, f"master status {tr.notes.get('status')}, expected done"))
    return CaseResult(tr.name, mm)


def board(tr):
    return check_trace(tr)


def gen_cmd(tr):
    model = {"roms": [int(x, 16) for x in tr.notes["roms"].split()],
             "scratch": [int(x, 16) for x in tr.notes["scratch"].split()]}
    r = check_trace(tr, model)
    r.info += f" roms={len(model['roms'])} target={'present' if int(tr.notes['target'], 16) in model['roms'] else 'absent'}"
    return r


def gen_search(tr):
    model = {"roms": [int(x, 16) for x in tr.notes["roms"].split()]}
    r = check_trace(tr, model)
    r.info += f" devices={len(model['roms'])}"
    return r


check(protocol="onewire", oracle="sigrok onewire_link+onewire_network", kind="board",
      tests=("onewire", "onewire_match", "onewire_pullup", "onewire_search"), fn=board,
      # onewire_match / onewire_search replay the old bench's devices open
      # loop (their recorded answers keep the old master's slot times): the
      # core master reads them at its own (e2e notes the same: "open-loop
      # ref differs", rx_bytes #8 and found #1); the gen kinds run it
      # against device models, closed loop
      known=((r"^command@\d+: host popped \[\], the bus carried \['0x12', '0x34'\]", "test model"),
             (r"^command@\d+: crc_ok 1, the bus's CRC byte says 0", "test model"),
             (r"^search_next@\d+: found 0x5666554433221128, the bus's search wrote", "test model"),
             (r"^search_next@\d+: no reset on the bus", "test model")),
      direction="board tests: bus vs host")
check(protocol="onewire", oracle="sigrok onewire_link+onewire_network", kind="gen", scen="onewire_cmd", fn=gen_cmd, cases=100,
      direction="our master + device models -> decoder",
      note="1..3 devices, Skip/Match ROM (1 in 6 an absent id), BE reads of 1..9 bytes with/without crc_last, other function bytes, strong pullup")
check(protocol="onewire", oracle="sigrok onewire_link+onewire_network", kind="gen", scen="onewire_search", fn=gen_search, cases=40,
      direction="our master + device models -> decoder", note="AN187 search over 1..4 random ROM ids until Search_done")
