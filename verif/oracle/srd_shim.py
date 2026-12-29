"""A pure-Python stand-in for libsigrokdecode's runtime, enough to run the
sigrok protocol decoders (pure Python, GPL, used here as an external test
tool and never copied into the repo) over a trace that is already complete.

The decoders are imported from SIGROK_DECODERS (default
/home/agent/build-cache/libsigrokdecode/decoders). The shim registers itself
as the module `sigrokdecode`, so `import sigrokdecode as srd` in a decoder
gets it.

Semantics follow libsigrokdecode's instance.c / type_decoder.c:
  - wait(conds): conds is a dict (AND of terms) or a list of them (OR).
    Terms: {ch: 'l'|'h'|'r'|'f'|'e'|'n'} and {'skip': n}. Matching starts
    at the current sample (the last match, or 0) and compares each sample
    with the one before it; at the current sample the "before" is the
    current sample itself (so edges cannot match there, levels can), and at
    sample 0 it is sample 0. On a match self.samplenum and self.matched are
    set and the pins at that sample returned. wait() with no conditions
    advances one sample (none at the very start).
  - Unused optional channels read 0xff.
  - When the samples run out, wait() raises EOFError (as with an EOF sent
    by the frontend); the session ends the decoder there.
Instead of stepping sample by sample, a wait only evaluates the samples
where something can change: the current one and the one after it, each
change of a channel and the sample after it, and each skip target.
"""

import bisect
import heapq
import importlib
import os
import sys
import types

OUTPUT_ANN, OUTPUT_PYTHON, OUTPUT_BINARY, OUTPUT_LOGIC, OUTPUT_META = range(5)
SRD_CONF_SAMPLERATE = 10000

DECODERS = os.environ.get("SIGROK_DECODERS", "/home/agent/build-cache/libsigrokdecode/decoders")


class Signal:
    """A 0/1 signal: its level at sample 0 and the samples where it changes
    (strictly increasing, each a change from the sample before)."""

    def __init__(self, init, edges):
        self.init = 1 if init else 0
        self.times = []
        self.vals = []
        lvl = self.init
        for t, v in edges:
            v = 1 if v else 0
            if v == lvl:
                continue
            if self.times and t <= self.times[-1]:
                raise ValueError("edges not increasing")
            if t <= 0:
                self.init = v
                lvl = v
                continue
            self.times.append(t)
            self.vals.append(v)
            lvl = v

    def at(self, t):
        i = bisect.bisect_right(self.times, t)
        return self.vals[i - 1] if i else self.init

    @classmethod
    def from_samples(cls, samples):
        edges = [(i, samples[i]) for i in range(1, len(samples)) if samples[i] != samples[i - 1]]
        return cls(samples[0] if samples else 1, edges)


class _Ctx:
    def __init__(self, session, inst):
        self.session = session
        self.inst = inst
        self.cur = 0
        self.old = None  # pins at the last processed sample
        self.waited = False
        self.outputs = []  # output id -> (type, proto/meta)


class Decoder:
    """Base class of every decoder (srd.Decoder). The shim's state lives
    in self._srd, set before the decoder runs."""

    def register(self, output_type, proto_id=None, meta=None):
        ctx = self._srd
        ctx.outputs.append((output_type, meta))
        return len(ctx.outputs) - 1

    def put(self, ss, es, output_id, data):
        ctx = self._srd
        typ, _ = ctx.outputs[output_id]
        inst = ctx.inst
        if typ == OUTPUT_ANN:
            cls_index, texts = data[0], data[1]
            ann = type(self).annotations[cls_index]
            inst.ann.append((ss, es, cls_index, ann[0], list(texts)))
        elif typ == OUTPUT_PYTHON:
            inst.python.append((ss, es, data))
            for up in inst.stacked:
                up.feed(ss, es, data)
        elif typ == OUTPUT_BINARY:
            inst.binary.append((ss, es, data))
        elif typ == OUTPUT_META:
            inst.meta.append((ss, es, data))
        elif typ == OUTPUT_LOGIC:
            pass

    def has_channel(self, index):
        return self._srd.inst.chanmap[index] is not None

    def _pins(self, t):
        inst = self._srd.inst
        return tuple(0xFF if s is None else s.at(t) for s in inst.chanmap)

    def wait(self, conds=None):
        if isinstance(conds, dict):
            conds = [conds]
        if conds and any(isinstance(c, dict) and "skip" in c and len(c) > 1 for c in conds):
            # a skip ANDed with pin terms counts only the samples where the
            # terms before it match: no shortcut, go sample by sample
            return wait_reference(self, conds)
        ctx = self._srd
        inst = ctx.inst
        n = inst.session.nsamples
        if conds is None or (isinstance(conds, (list, tuple)) and len(conds) == 0):
            conds = [{"skip": 0 if not ctx.waited else 1}]
        elif isinstance(conds, dict):
            conds = [conds]
        ctx.waited = True
        parsed = []
        for c in conds:
            terms = []
            if not isinstance(c, dict):  # None: a null condition, never matches
                parsed.append(terms)
                continue
            for k, v in c.items():
                if k == "skip":
                    terms.append(("skip", int(v)) if int(v) >= 0 else ("false", 0))
                elif isinstance(k, int) and isinstance(v, str) and v[:1] in "lhrfen" and v:
                    terms.append((k, v[0]))
                else:
                    terms.append(("false", 0))
            parsed.append(terms)
        if all(len(t) == 0 for t in parsed):
            # only null conditions: an automatic match, here
            ctx.waited = True
            self.samplenum = ctx.cur
            self.matched = tuple(True for _ in parsed)
            return self._pins(ctx.cur)

        cur = ctx.cur
        if cur >= n:
            self.samplenum = cur
            raise EOFError("samples exhausted")
        old = ctx.old if ctx.old is not None else self._pins(cur)
        chans = sorted({ch for terms in parsed for ch, _ in terms if isinstance(ch, int)})
        times = inst.change_times(chans)
        skips = sorted({cur + k for terms in parsed for kind, k in terms if kind == "skip"})

        def evaluate(t, prev):
            now = self._pins(t)
            res = []
            for terms in parsed:
                if not terms:
                    res.append(False)
                    continue
                ok = True
                for ch, term in terms:
                    if ch == "false":
                        ok = False
                    elif ch == "skip":
                        ok = t - cur == term
                    else:
                        s, o = now[ch], prev[ch]
                        if s == 0xFF:
                            ok = False
                        elif term == "h":
                            ok = s == 1
                        elif term == "l":
                            ok = s == 0
                        elif term == "r":
                            ok = o == 0 and s == 1
                        elif term == "f":
                            ok = o == 1 and s == 0
                        elif term == "e":
                            ok = o != s
                        elif term == "n":
                            ok = o == s
                    if not ok:
                        break
                res.append(ok)
            return now, res

        # candidates in increasing order: cur, cur+1, each change c > cur and c+1, skip targets
        i0 = bisect.bisect_left(times, cur + 1)

        def changes():
            for idx in range(i0, len(times)):
                c = times[idx]
                yield c
                yield c + 1

        last = None
        for t in heapq.merge((cur, cur + 1), changes(), skips):
            if last is not None and t <= last:
                continue
            last = t
            if t >= n:
                break
            prev = old if t == cur else self._pins(t - 1)
            now, res = evaluate(t, prev)
            if any(res):
                ctx.cur = t
                ctx.old = now
                self.samplenum = t
                self.matched = tuple(res)
                return now
        ctx.cur = n
        ctx.old = self._pins(n - 1)
        self.samplenum = n
        raise EOFError("samples exhausted")


def wait_reference(self, conds=None):
    """libsigrokdecode's find_match() transcribed sample by sample: the
    fallback for skip terms inside an AND, and the reference test_shim.py
    checks the fast wait against."""
    ctx = self._srd
    n = ctx.session.nsamples
    if conds is None or (isinstance(conds, (list, tuple)) and len(conds) == 0):
        conds = [{"skip": 0 if not ctx.waited else 1}]
    elif isinstance(conds, dict):
        conds = [conds]
    ctx.waited = True
    if all(not isinstance(c, dict) or len(c) == 0 for c in conds):
        self.samplenum = ctx.cur
        self.matched = tuple(True for _ in conds)
        return self._pins(ctx.cur)
    skipped = [0] * len(conds)
    old = ctx.old if ctx.old is not None else self._pins(ctx.cur)
    t = ctx.cur
    while t < n:
        now = self._pins(t)
        res = []
        for ci, c in enumerate(conds):
            if not isinstance(c, dict) or not c:
                res.append(False)
                continue
            ok = True
            for k, v in c.items():  # terms in order; the first failing one ends the AND
                if k == "skip":
                    if v < 0:
                        ok = False
                    elif skipped[ci] != v:
                        skipped[ci] += 1
                        ok = False
                elif not isinstance(k, int) or not isinstance(v, str) or not v or v[0] not in "lhrfen":
                    ok = False
                else:
                    s, o = now[k], old[k]
                    if s == 0xFF:
                        ok = False
                    else:
                        ok = {"h": s == 1, "l": s == 0, "r": o == 0 and s == 1, "f": o == 1 and s == 0,
                              "e": o != s, "n": o == s}[v[0]]
                if not ok:
                    break
            res.append(ok)
        old = now
        if any(res):
            ctx.cur = t
            ctx.old = now
            self.samplenum = t
            self.matched = tuple(res)
            return now
        t += 1
    ctx.cur = n
    ctx.old = old
    self.samplenum = n
    raise EOFError("samples exhausted")


class Instance:
    def __init__(self, session, name, channels, options, stack_on=None):
        self.session = session
        self.name = name
        mod = load(name)
        self.cls = mod.Decoder
        self.dec = self.cls()
        self.dec._srd = _Ctx(session, self)
        chans = list(getattr(self.cls, "channels", ())) + list(getattr(self.cls, "optional_channels", ()))
        self.chan_ids = [c["id"] for c in chans]
        unknown = set(channels) - set(self.chan_ids)
        if unknown:
            raise ValueError(f"{name}: no channels {sorted(unknown)} (has {self.chan_ids})")
        self.chanmap = [session.signal(channels[c]) if c in channels else None for c in self.chan_ids]
        for c in getattr(self.cls, "channels", ()):
            if c["id"] not in channels and stack_on is None:
                raise ValueError(f"{name}: required channel {c['id']} not mapped")
        opts = {o["id"]: o["default"] for o in getattr(self.cls, "options", ())}
        for k, v in options.items():
            if k not in opts:
                raise ValueError(f"{name}: no option {k} (has {sorted(opts)})")
            opts[k] = v
        self.dec.options = opts
        self.ann, self.python, self.binary, self.meta = [], [], [], []
        self.stacked = []
        self._times = {}
        self.error = None
        if stack_on is not None:
            stack_on.stacked.append(self)

    def change_times(self, chans):
        key = tuple(chans)
        if key not in self._times:
            ts = set()
            for ch in chans:
                s = self.chanmap[ch] if ch < len(self.chanmap) else None
                if s is not None:
                    ts.update(s.times)
            self._times[key] = sorted(ts)
        return self._times[key]

    def begin(self):
        if hasattr(self.dec, "metadata"):
            self.dec.metadata(SRD_CONF_SAMPLERATE, self.session.samplerate)
        self.dec.samplenum = 0
        self.dec.start()

    def feed(self, ss, es, data):
        if self.error is None:
            try:
                self.dec.decode(ss, es, data)
            except Exception as ex:  # a stacked decoder's error ends that decoder only
                self.error = f"{type(ex).__name__}: {ex}"

    def annotations(self, rows=None):
        """(ss, es, class id, texts) for each annotation, optionally only of the class ids in rows."""
        return [(ss, es, cid, t) for ss, es, _, cid, t in self.ann if rows is None or cid in rows]


class Session:
    def __init__(self, samplerate, signals, nsamples):
        """signals: name -> Signal (or (init, edges)); nsamples: the trace length."""
        self.samplerate = samplerate
        self.nsamples = nsamples
        self.signals = {k: (v if isinstance(v, Signal) else Signal(*v)) for k, v in signals.items()}
        self.insts = []

    def signal(self, name):
        if name not in self.signals:
            raise KeyError(f"no signal {name} (have {sorted(self.signals)})")
        return self.signals[name]

    def add(self, decoder, channels=None, options=None, stack_on=None):
        inst = Instance(self, decoder, channels or {}, options or {}, stack_on)
        self.insts.append(inst)
        return inst

    def run(self):
        for inst in self.insts:
            inst.begin()
        for inst in self.insts:
            if inst.chanmap and any(s is not None for s in inst.chanmap):
                try:
                    inst.dec.decode()
                except EOFError:
                    pass
                except Exception as ex:
                    inst.error = f"{type(ex).__name__}: {ex}"
        return self


def _install():
    mod = sys.modules.get("sigrokdecode")
    if mod is not None and getattr(mod, "_is_shim", False):
        return mod
    mod = types.ModuleType("sigrokdecode")
    for k in ("OUTPUT_ANN", "OUTPUT_PYTHON", "OUTPUT_BINARY", "OUTPUT_LOGIC", "OUTPUT_META", "SRD_CONF_SAMPLERATE"):
        setattr(mod, k, globals()[k])
    mod.Decoder = Decoder
    mod._is_shim = True
    sys.modules["sigrokdecode"] = mod
    if DECODERS not in sys.path:
        sys.path.append(DECODERS)
    sys.dont_write_bytecode = True
    return mod


_install()
_loaded = {}


def load(name):
    if name not in _loaded:
        _loaded[name] = importlib.import_module(name)
    return _loaded[name]
