"""SWD host (dsl/examples/swd.ml) against sigrok `swd`.

Per host transaction (window from its start to the next): the decoder's
packets must be the host's request (AP/DP, read/write, A[3:2] = the
`addr` param, so byte address addr*4) once per attempt: one WAIT per WAIT
the target model answered, then OK (a write carrying the host's wdata, a
read carrying the target's data, which the host must have read back as
rdata unless the parity was bad, where the decoder must flag the parity);
8 WAITs and no more for a Wait_timeout; line_reset is one LINE_RESET.
The target's script comes from the scenario's notes (or, for the board
test, from t_examples.ml's model script).
"""

from checks import check
from checks.jtag import transactions
from otrace import CaseResult, Mismatch, ann_near

INST = "swd_host"

# t_examples.ml probe_and_can: [Wait; Ok_read 0x2BA01477; Ok_write; Bad_parity 0x12345678]
BOARD_SCRIPT = {"probe_and_can": [(1, 0x2BA01477, False), (0, None, False), (0, 0x12345678, True)]}


def decode(bench):
    s = bench.session(tail=60)
    d = s.add("swd", {"swclk": "swclk", "swdio": "swdio"})
    s.run()
    return d


def hx(v):
    return f"{v:#x}" if isinstance(v, int) else repr(v)


def run(tr):
    b = next((b for b in tr.benches if "swclk" in b.nets), None)
    if b is None:
        return CaseResult(tr.name, skipped="no SWD bench")
    d = decode(b)
    mm = []
    if d.error:
        mm.append(Mismatch(-1, f"decoder error: {d.error}"))
    pk = [(ss, es, p[0], p[1] if p[1] is not None else (None, None, None)) for ss, es, p in d.python]
    perr = [ss for ss, es, cid, t in d.annotations() if cid == "parity"]
    txs, _ = transactions(tr, INST)
    reads = [h.value for h in tr.ops if h.inst == INST and h.op == "read" and h.port == "rdata"]
    if tr.case == 0 and tr.test in BOARD_SCRIPT:
        script = list(BOARD_SCRIPT[tr.test])
    else:
        script = []
        for i in range(1, len(txs) + 1):
            kind, ap, addr, waits, dv, bad = tr.notes[f"tx{i}"].split()
            script.append((int(waits), int(dv, 16), bad == "true"))
    ri = 0
    # ADIv5.2 B4.2: with CTRL/STAT.ORUNDETECT = 1 every WAIT/FAULT is followed
    # by a data phase; the decoder tracks it from DP writes (SELECT.CTRLSEL,
    # CTRL/STAT bit 0) and so do we, to name the cause
    ctrlsel = orun = 0
    for i, (start, end, name, params, _) in enumerate(txs):
        tag = " [ORUNDETECT=1]" if orun else ""
        if name == "write" and not params.get("ap", 0) and (i >= len(script) or script[i][0] < 8):
            a, w = params.get("addr", 0), params.get("wdata", 0)
            if a == 2:
                ctrlsel = w & 1
            elif a == 1 and ctrlsel == 0:
                orun = w & 1
        where = f"{name}@{start}{tag}"
        # by a packet's end: a LINE_RESET's start is where the decoder began collecting bits
        inw = [x for x in pk if start <= x[1] < end]
        waits, dv, bad = script[i] if i < len(script) else (0, None, False)
        if name == "line_reset":
            if [x[2] for x in inw] != ["LINE_RESET"]:
                mm.append(Mismatch(start, f"{where}: expected LINE_RESET, decoder {[x[2] for x in inw]}", ann_near(d, start, 300)))
            continue
        rw = "READ" if name == "read" else "WRITE"
        ptype = ("AP_" if params.get("ap", 0) else "DP_") + rw
        addr = params.get("addr", 0) * 4
        nw = min(waits, 8)
        want = ["WAIT"] * nw + (["OK"] if waits < 8 else [])
        got = [x[3][2] for x in inw]
        if [x[2] for x in inw] != [ptype] * len(inw) or any(x[3][0] != addr for x in inw):
            mm.append(Mismatch(start, f"{where}: expected {ptype} addr {addr:#x} x{len(want)}, decoder {[(x[2], x[3][0]) for x in inw]}",
                               ann_near(d, start, 300)))
        if got != want:
            mm.append(Mismatch(start, f"{where}: acks: expected {want}, decoder {got}", ann_near(d, start, 300)))
            if name == "read":
                ri += 1
            continue
        if waits >= 8:
            if name == "read":
                ri += 1
            continue
        last = inw[-1]
        data = last[3][1]
        if name == "write":
            w = params.get("wdata", 0)
            if data != w:
                mm.append(Mismatch(last[0], f"{where}: wdata: host {w:#x}, decoder {hx(data)}"))
        else:
            hp = any(last[0] <= t <= last[1] + 40 for t in perr)
            if bad and not hp:
                mm.append(Mismatch(last[0], f"{where}: target sent a bad parity, decoder did not flag it"))
            if not bad and hp:
                mm.append(Mismatch(last[0], f"{where}: decoder flags a data parity error"))
            if dv is not None and data != dv:
                mm.append(Mismatch(last[0], f"{where}: rdata on the wire: target {dv:#x}, decoder {hx(data)}"))
            if ri < len(reads) and not bad and reads[ri] != data:
                mm.append(Mismatch(last[0], f"{where}: host read rdata {reads[ri]:#x}, decoder {hx(data)}"))
        if name == "read":
            ri += 1
    extra = [x for x in pk if not any(s <= x[1] < e for s, e, *_ in txs)]
    if extra:
        mm.append(Mismatch(extra[0][0], f"packets outside any transaction: {[(x[2], x[3]) for x in extra[:3]]}"))
    return CaseResult(tr.name, mm, info=f"{len(txs)} transactions, {len(pk)} packets")


# swd.ml (and the target model) never run a data phase after WAIT/FAULT;
# ADIv5.2 B4.2 requires one once CTRL/STAT.ORUNDETECT is 1, so a host
# write that sets it leaves the host off the protocol (the decoder, which
# follows the spec, then misframes everything after the next WAIT).
KNOWN = ((r"\[ORUNDETECT=1\]", "our bug"),)

check(protocol="swd", oracle="sigrok swd", kind="board", tests=("probe_and_can",), fn=run, known=KNOWN,
      direction="board tests: wire vs host")
check(protocol="swd", oracle="sigrok swd", kind="gen", scen="swd", fn=run, cases=150, known=KNOWN,
      direction="our host <-> target model, decoded",
      note="random DP/AP reads/writes, A[3:2], data; 0-3 WAITs (10%: 8, Wait_timeout); bad read parity; line resets. "
           "Known gap: no data phase after WAIT/FAULT with ORUNDETECT=1 (ADIv5.2 B4.2). The t_examples.ml target model "
           "ignores request stop/park/parity, so the scenario detaches it during line resets (test model).")
