"""Oracle traces (js-asic-oracle-trace/1, written by ocaml/tap.ml) and the
result types the checks return.

A trace is one test or randomised case: its benches (each net's level at
cycle 0 and its edges; one sample per 60 MHz cycle) and the host's
operations on the chips. This module is the adapter from the interpreter's
pin events to sampled traces; to switch to the shared trace format, only
`load` needs replacing.
"""

import json
import re
from dataclasses import dataclass, field

import srd_shim

SAMPLERATE = 60_000_000


@dataclass
class HostOp:
    chip: int
    at: int
    op: str  # write start stop push push_full pop read
    inst: str
    port: str
    value: int


class Bench:
    def __init__(self, d):
        self.cycles = d["cycles"]
        self.chips = d["chips"]
        self.nets = {n["name"]: srd_shim.Signal(n["init"], n["edges"]) for n in d["nets"]}
        self.pins = {n["name"]: [tuple(p) for p in n["pins"]] for n in d["nets"]}
        self.rtl = d.get("rtl", [False] * len(self.chips))

    def session(self, tail=0, signals=None, idle=None):
        """A decoder session over the nets (or the given signals). tail
        cycles are added after the end, the levels held."""
        sigs = dict(self.nets)
        if signals:
            sigs.update(signals)
        return srd_shim.Session(SAMPLERATE, sigs, self.cycles + tail)

    def net_for(self, pin, chip=0):
        """The net joining bench chip `chip`'s pin (e.g. 'uo0')."""
        for name, ps in self.pins.items():
            if (chip, pin) in ps:
                return name
        raise KeyError(pin)


def _value(v):
    """A host value: hex, or a name (an RTL status)."""
    if not v:
        return 0
    try:
        return int(v, 16)
    except ValueError:
        return v


class Trace:
    def __init__(self, d, path=None):
        self.path = path
        self.test = d["test"]
        self.case = d["case"]
        self.status = d["status"]
        self.harness_failures = d["harness_failures"]
        self.notes = d["notes"]
        self.mode = d.get("mode", "interp")
        self.benches = [Bench(b) for b in d["benches"]]
        self.ops = [
            HostOp(h["chip"], h["at"], h["op"], h["inst"], h["port"], _value(h["value"]))
            for h in d["host"]
        ]

    def host(self, op=None, inst=None, port=None, chip=None):
        return [
            h
            for h in self.ops
            if (op is None or h.op == op)
            and (inst is None or h.inst == inst)
            and (port is None or h.port == port)
            and (chip is None or h.chip == chip)
        ]

    def values(self, op, inst, port, chip=None):
        return [h.value for h in self.host(op, inst, port, chip)]

    def rtl_chips(self):
        """Per chip of every bench: on the RTL (rtl target) or not."""
        return [x for b in self.benches for x in b.rtl]

    def note(self, k, conv=str):
        return conv(self.notes[k])

    @property
    def name(self):
        return self.test if not self.case else f"{self.test}#{self.case}"


def load(path):
    with open(path) as f:
        return Trace(json.load(f), path)


# ---------------------------------------------------------------- results


@dataclass
class Mismatch:
    t: int  # cycle (sample) where it shows, or -1
    what: str
    ann: str = ""  # decoder annotations around t
    cause: str = ""  # classified by the check's known list


@dataclass
class CaseResult:
    name: str
    mismatches: list = field(default_factory=list)
    info: str = ""
    skipped: str = ""  # nonempty: not checked, why

    @property
    def ok(self):
        return not self.mismatches and not self.skipped


def ann_near(inst, t, width=None, rows=None, limit=4):
    """The text of decoder annotations covering cycle t (or ending/starting
    within `width` of it)."""
    if inst is None or t < 0:
        return ""
    w = width or 0
    out = []
    for ss, es, cid, texts in inst.annotations(rows):
        if ss - w <= t <= es + w:
            out.append(f"{cid}:{texts[0]}@{ss}")
    return " ".join(out[-limit:])


def compare_seq(expected, got, *, what="item", times=None, inst=None, show=hex):
    """Mismatches between an expected and a decoded sequence: per index,
    then the length. times[i] is where item i was decoded."""
    mm = []
    show = show or str
    for i in range(max(len(expected), len(got))):
        t = times[i] if times and i < len(times) else -1
        if i >= len(got):
            mm.append(Mismatch(-1, f"{what} {i}: expected {show(expected[i])}, decoder gave nothing"))
        elif i >= len(expected):
            mm.append(Mismatch(t, f"{what} {i}: unexpected {show(got[i])}", ann_near(inst, t)))
        elif expected[i] != got[i]:
            mm.append(Mismatch(t, f"{what} {i}: expected {show(expected[i])}, got {show(got[i])}", ann_near(inst, t)))
    return mm


def classify(mismatches, known):
    """Set each mismatch's cause from the first (regex, cause) in known that
    matches its text; the rest stay 'unclassified'."""
    for m in mismatches:
        for pat, cause in known:
            if re.search(pat, m.what + " " + m.ann):
                m.cause = cause
                break
        else:
            m.cause = m.cause or "unclassified"
    return mismatches
