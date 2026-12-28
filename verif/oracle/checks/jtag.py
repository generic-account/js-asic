"""JTAG host (dsl/fanout/jtag.ml) against sigrok `jtag`.

The decoder follows the TAP state machine on TCK rises from TMS and
collects TDI/TDO in Shift-IR/DR. Per host transaction (window from its
start to the next): a scan must show exactly one IR or DR shift of the
host's length whose TDI bits are the pushed bytes (LSB first) and whose
TDO bits are the bytes the host popped (a last partial byte in the low
bits, the rest 0); every transaction ends in Run-Test/Idle; run_test is
run_clocks TCK rises in Run-Test/Idle; reset and run_test shift nothing.
"""

from checks import check
from otrace import CaseResult, Mismatch, ann_near

INST = "jtag_host"


def decode(bench):
    s = bench.session(tail=50)
    d = s.add("jtag", {"tdi": "tdi", "tdo": "tdo", "tck": "tck", "tms": "tms"})
    s.run()
    return d


def transactions(tr, inst=INST):
    """[(start cycle, end cycle, name, params, pushed bytes)] and the popped bytes, in order."""
    params, pushes, txs = {}, [], []
    pops = []
    for h in tr.ops:
        if h.inst != inst:
            continue
        if h.op == "write":
            params[h.port] = h.value
        elif h.op == "push":
            pushes.append(h.value)
        elif h.op == "pop":
            pops.append(h.value)
        elif h.op == "start":
            txs.append([h.at, None, h.port, dict(params), pushes])
            pushes = []
    for i, t in enumerate(txs):
        t[1] = txs[i + 1][0] if i + 1 < len(txs) else 1 << 60
    return txs, pops


def le(bs):
    return sum(b << (8 * i) for i, b in enumerate(bs))


def check_bench(tr, b, mm, info):
    d = decode(b)
    if d.error:
        mm.append(Mismatch(-1, f"decoder error: {d.error}"))
    scans = [(ss, es, p[0], p[1][0]) for ss, es, p in d.python if p[0] in ("IR TDI", "IR TDO", "DR TDI", "DR TDO")]
    states = [(ss, es, p[1]) for ss, es, p in d.python if p[0] == "NEW STATE"]
    txs, pops = transactions(tr)
    pops = list(pops)
    for start, end, name, params, pushed in txs:
        inw = [x for x in scans if start <= x[0] < end]
        sts = [x for x in states if start <= x[1] < end]
        where = f"{name}@{start}"
        if name in ("scan_ir", "scan_dr"):
            n = params.get("length", 0)
            reg = "IR" if name == "scan_ir" else "DR"
            nbytes = (n + 7) // 8
            got_tdi = [x for x in inw if x[2] == f"{reg} TDI"]
            got_tdo = [x for x in inw if x[2] == f"{reg} TDO"]
            other = [x for x in inw if not x[2].startswith(reg)]
            if len(got_tdi) != 1 or other:
                mm.append(Mismatch(start, f"{where}: expected one {reg} shift, decoder saw {[(x[2], len(x[3])) for x in inw]}",
                                   ann_near(d, start, 200)))
                pops[:nbytes] = []
                continue
            bits_tdi, bits_tdo = got_tdi[0][3], got_tdo[0][3]
            t = got_tdi[0][0]
            if len(bits_tdi) != n:
                mm.append(Mismatch(t, f"{where}: {reg} length: expected {n}, decoder {len(bits_tdi)}"))
            want_tdi = le(pushed[:nbytes]) & ((1 << n) - 1)
            got = int("0" + bits_tdi, 2)
            if got != want_tdi:
                mm.append(Mismatch(t, f"{where}: TDI: expected {want_tdi:#x}, decoder {got:#x} ({n} bits)"))
            mine = pops[:nbytes]
            pops[:nbytes] = []
            if len(mine) < nbytes:
                mm.append(Mismatch(t, f"{where}: host popped {len(mine)} of {nbytes} TDO bytes"))
                continue
            v = le(mine)
            tdo = int("0" + bits_tdo, 2)
            if v & ((1 << n) - 1) != tdo:
                mm.append(Mismatch(t, f"{where}: TDO: host got {v & ((1 << n) - 1):#x}, wire (decoder) {tdo:#x} ({n} bits)"))
            if v >> n:
                mm.append(Mismatch(t, f"{where}: TDO last byte: bits above the {n} scanned are not 0: {mine}"))
        else:
            if inw:
                mm.append(Mismatch(start, f"{where}: unexpected shift {[(x[2], len(x[3])) for x in inw]}"))
            if name == "run_test":
                k = params.get("run_clocks", 0)
                rti = [x for x in sts if x[2] == "RUN-TEST/IDLE"]
                if len(sts) != k or len(rti) != k:
                    mm.append(Mismatch(start, f"{where}: expected {k} clocks in Run-Test/Idle, decoder saw {[x[2] for x in sts]}"))
        if sts and sts[-1][2] != "RUN-TEST/IDLE":
            mm.append(Mismatch(sts[-1][1], f"{where}: ends in {sts[-1][2]}, not Run-Test/Idle"))
        if name == "reset" and not sts:
            mm.append(Mismatch(start, f"{where}: no TCK clocks"))
    info.append(f"{len(txs)} transactions, {len(scans) // 2} shifts")


def run(tr):
    mm, info = [], []
    for b in tr.benches:
        if "tck" in b.nets and "tms" in b.nets:
            check_bench(tr, b, mm, info)
    if not info:
        return CaseResult(tr.name, skipped="no JTAG bench")
    return CaseResult(tr.name, mm, info=f"{tr.notes} " + "; ".join(info))


KNOWN = ()

check(protocol="jtag", oracle="sigrok jtag", kind="board", tests=("jtag", "jtag_stuck"), fn=run, known=KNOWN,
      direction="board tests: wire vs host")
check(protocol="jtag", oracle="sigrok jtag", kind="gen", scen="jtag", fn=run, cases=150, known=KNOWN,
      direction="our host <-> TAP model, decoded",
      note="random IR (2..12) / DR (1..80) lengths and other host lengths up to 120, half_period 0..20, random reset/scan/run_test sequences")
