"""MDIO clause 22 controller (dsl/fanout/mdio.ml) against sigrok `mdio`.

Per host transaction (window from its start to the next): the decoder's
frames must be clause 22, of the host's PHYAD/REGAD, a write carrying
wdata, reads (one, or a poll's tries) whose last DATA is what the host
read back as `value`; a read of an absent PHY must show TA bit 2 high.
Expected frame counts come from the scenario's notes (or, for the board
test, from t_fanout_sync.ml's mdio test).
"""

from checks import check
from checks.jtag import transactions
from otrace import CaseResult, Mismatch, ann_near

INST = "mdio_controller"

# t_fanout_sync.ml mdio: write, read, absent read, poll (3 reads), poll timeout (3 reads); the PHY is at 3
BOARD = {"mdio": {"phy": 3, "frames": [1, 1, 1, 3, 3]}}


def decode(bench):
    s = bench.session(tail=100)
    d = s.add("mdio", {"mdc": "mdc", "mdio": "mdio"})
    s.run()
    return d


def run(tr):
    b = next((b for b in tr.benches if "mdc" in b.nets), None)
    if b is None:
        return CaseResult(tr.name, skipped="no MDIO bench")
    d = decode(b)
    mm = []
    if d.error:
        mm.append(Mismatch(-1, f"decoder error: {d.error}"))
    frames = [(ss, es, p[0]) for ss, es, p in d.python]
    ta_err = [ss for ss, es, cid, t in d.annotations() if cid == "frame-error" and t[0].startswith("TA")]
    txs, _ = transactions(tr, INST)
    values = [h for h in tr.ops if h.inst == INST and h.op == "read" and h.port == "value"]
    if tr.case == 0 and tr.test in BOARD:
        phy_addr = BOARD[tr.test]["phy"]
        counts = BOARD[tr.test]["frames"]
    else:
        phy_addr = int(tr.notes["phy"])
        counts = [int(tr.notes[f"tx{i}"].split()[5]) for i in range(1, len(txs) + 1)]
    # The decoder loses framing after (a) a suppressed preamble (it needs
    # more than 16 ones before ST) and (b) a read of an absent PHY, which
    # mdio.ml ends at TA bit 2 (its ~else_ ends the transfer there): the
    # decoder takes the next frame's preamble as that frame's DATA and the
    # 16 ones left are too short a preamble. Mismatches in such a
    # transaction and the two after it are tagged with the cause.
    taint = []  # (until index, tag)
    for i, (start, end, name, params, _) in enumerate(txs):
        p, r = params.get("phy", 0), params.get("register", 0)
        nopre = params.get("no_preamble", 0)
        absent = p != phy_addr and name != "write"
        if nopre:
            taint.append((i + 2, " [no_preamble]"))
        if absent:
            taint.append((i + 2, " [absent PHY: truncated read]"))
        tag = "".join(sorted({t for u, t in taint if i <= u}))
        where = f"{name}@{start} phy {p} reg {r}{tag}"
        inw = [f for f in frames if start <= f[1] < end]
        n = counts[i] if i < len(counts) else 1
        if absent:
            # no DATA clocks: the decoder reports TA bit 2 only at the next MDC rise
            nxt = txs[i + 1][1] if i + 1 < len(txs) else 1 << 60
            if i + 1 < len(txs) and not any(start <= t < nxt for t in ta_err):
                mm.append(Mismatch(start, f"{where}: absent PHY: decoder shows no TA error", ann_near(d, start, 3000)))
            continue
        if len(inw) != n:
            mm.append(Mismatch(start, f"{where}: expected {n} frame(s), decoder {len(inw)}: {[f[2] for f in inw]}", ann_near(d, start, 3000)))
            continue
        for ss, es, (c45, _a, is_read, fp, fr, data) in inw:
            if c45 or fp != p or fr != r or is_read != (name != "write"):
                mm.append(Mismatch(ss, f"{where}: frame: decoder clause45={c45} read={is_read} phy {fp} reg {fr}"))
        if any(start <= t < end for t in ta_err):
            mm.append(Mismatch(start, f"{where}: decoder flags a TA error"))
        data = inw[-1][2][5]
        if name == "write":
            w = params.get("wdata", 0)
            if data != w:
                # the PHY model (t_fanout_sync.ml mdio_phy) starts a header at any 1 0 1, without a
                # preamble: in another PHY's frame it can find a read for itself and drive DATA
                other = " [PHY model: header found inside another PHY's frame]" if p != phy_addr else ""
                mm.append(Mismatch(inw[-1][0], f"{where}: wdata: host {w:#06x}, decoder {data:#06x}{other}"))
        else:
            v = [h.value for h in values if start <= h.at and h.at >= inw[-1][1] and h.at < end]
            if v and v[0] != data:
                mm.append(Mismatch(inw[-1][0], f"{where}: host read value {v[0]:#06x}, decoder {data:#06x}"))
    return CaseResult(tr.name, mm, info=f"{len(txs)} transactions, {len(frames)} frames")


KNOWN = (
    # the decoder needs more than 16 preamble ones; 22.2.4.5.2 lets a PHY accept none
    (r"\[no_preamble\]", "oracle limitation"),
    # mdio.ml's read ends at TA bit 2 when no PHY answers (an ~else_ ends the
    # transfer at that bit), so the frame has no DATA clocks: a bus monitor
    # that counts clocks takes the next preamble as DATA
    (r"\[absent PHY: truncated read\]", "DSL semantics"),
    (r"\[PHY model: header found inside", "test model"),
)

check(protocol="mdio", oracle="sigrok mdio", kind="board", tests=("mdio",), fn=run, known=KNOWN,
      direction="board tests: wire vs host",
      note="the board test reads an absent PHY (frame truncated at TA, see faults)")
check(protocol="mdio", oracle="sigrok mdio", kind="gen", scen="mdio", fn=run, cases=150, known=(),
      direction="our controller <-> PHY model, decoded",
      note="random PHYAD/REGAD/data, writes, reads, polls (match at once or time out after tries)")
check(protocol="mdio", oracle="sigrok mdio", kind="gen", scen="mdio_faults", fn=run, cases=100, known=KNOWN,
      direction="our controller <-> PHY model, decoded (faults)",
      note="as mdio plus reads of absent PHYs (1/3) and suppressed preambles (1/4); the decoder loses framing after either")
