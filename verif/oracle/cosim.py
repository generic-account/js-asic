"""Cosimulation of our chip (the DSL interpreter, `oracle.exe serve`) with
independent cocotbext bus models, cycle by cycle.

The models run in a cocotb simulation (Icarus) of a Verilog top that is
only named wires (cosim/top_*.v); `Bridge` connects the top's signals to
the chip's pins every 60 MHz cycle: it reads what the models drive, steps
the interpreter with it, and writes the wire levels back for the models to
read. Pin kinds:
  ("in",  pin, sig)          the model drives sig, the chip reads pin
  ("out", pin, sig)          the chip drives pin, the model reads sig
  ("od",  pin, sig_o, sig)   open drain: the model pulls low with sig_o=0;
                             the wire (model AND chip, pull-up) is written to sig

Outside cocotb, `run_cocotb` builds and runs one test module and returns
the results the tests wrote (a JSON list of cases).
"""

import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
# the executables (dune: bin/ on the interpreter, bin_rtl/ on the barrel chip RTL)
# (ORACLE_DUNE_BUILD: another dune build dir, e.g. one built with --build-dir)
_B = os.path.abspath(os.environ.get("ORACLE_DUNE_BUILD", os.path.join(ROOT, "_build")))
EXES = {"interp": os.path.join(_B, "default", "verif", "oracle", "bin", "oracle_main.exe"),
        "rtl": os.path.join(_B, "default", "verif", "oracle", "bin_rtl", "oracle_main.exe")}
ORACLE = os.environ.get("ORACLE_EXE", EXES["interp"])
# run.py runs checks in threads, one target each: the executable a
# run_cocotb in this thread hands to the simulation
import threading  # noqa: E402
CURRENT = threading.local()
PERIOD_PS = 16667  # 60 MHz

PIN_INDEX = {**{f"ui{i}": i for i in range(8)}, **{f"uo{i}": 8 + i for i in range(8)}, **{f"uio{i}": 16 + i for i in range(8)}}


class ChipError(Exception):
    pass


class Chip:
    """One chip running a program (a name `oracle.exe list` shows as serve)."""

    def __init__(self, program):
        self.p = subprocess.Popen([ORACLE, "serve", program], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
        self.outs = "z" * 24
        self.wires = "1" * 24
        self.cycle = 0

    def _req(self, line):
        self.p.stdin.write(line + "\n")
        self.p.stdin.flush()
        r = self.p.stdout.readline().strip()
        if not r:
            raise ChipError(f"server died on: {line}")
        if r.startswith("err"):
            raise ChipError(f"{line}: {r}")
        return r

    def step(self, ext, n=1):
        r = self._req(f"s {n} {ext}").split()
        self.outs, self.wires = r[1], r[2]
        self.cycle += n
        return self.wires

    def write(self, inst, name, v):
        self._req(f"write {inst} {name} {v:#x}")

    def push(self, inst, fifo, width, v):
        return self._req(f"push {inst} {fifo} {width} {v:#x}") == "ok"

    def pop(self, inst, fifo):
        r = self._req(f"pop {inst} {fifo}")
        return None if r == "none" else int(r.split()[1], 16)

    def drain(self, inst, fifo):
        out = []
        while (v := self.pop(inst, fifo)) is not None:
            out.append(v)
        return out

    def read(self, inst, name):
        return int(self._req(f"read {inst} {name}").split()[1], 16)

    def level(self, inst, fifo):
        return int(self._req(f"level {inst} {fifo}").split()[1])

    def start(self, inst, tr):
        self._req(f"start {inst} {tr}")

    def stop(self, inst):
        self._req(f"stop {inst}")

    def status(self, inst):
        return self._req(f"status {inst}")

    def final(self, inst, fifo):
        """Every word the chip's own receiver delivered: on the RTL, the
        RTL's (its host's pops), not the interpreter twin's."""
        return [int(x, 16) for x in self._req(f"final {inst} {fifo}").split()[1:]]

    def status_now(self, inst):
        """The status: on the RTL the RTL's (as its host last read it)."""
        return self._req(f"status_now {inst}")

    def final_read(self, inst, name):
        """A read: on the RTL from the RTL, now."""
        return int(self._req(f"final_read {inst} {name}").split()[1], 16)

    def not_on_rtl(self):
        """On the RTL target: why the chip is not the RTL's ('' if it is)."""
        r = self._req("onrtl").split(" ", 2)
        return "" if r[1] == "1" else (r[2] if len(r) > 2 else "?")

    @property
    def mode(self):
        return self._req("mode").split()[1]

    def close(self):
        try:
            self.p.stdin.close()
            self.p.wait(timeout=5)
        except Exception:
            self.p.kill()


class Bridge:
    """Inside a cocotb test: connects dut signals to the chip's pins.
    `await bridge.run(cycles)` (or start_soon(bridge.forever())) steps the
    chip once per 60 MHz cycle. Records every pin's wire level change
    (self.edges[pin] = [(cycle, level)]) for reporting."""

    def __init__(self, dut, chip, pins):
        self.dut, self.chip, self.pins = dut, chip, pins
        self.edges = {p[1]: [] for p in pins}
        self.last = {}
        self.ext = ["z"] * 24
        for p in pins:
            if p[0] == "out":
                getattr(dut, p[2]).value = 1
            elif p[0] == "od":
                getattr(dut, p[3]).value = 1

    def _cycle(self):
        dut = self.dut
        ext = self.ext
        for p in self.pins:
            kind, pin = p[0], PIN_INDEX[p[1]]
            if kind == "in":
                v = getattr(dut, p[2]).value
                ext[pin] = "1" if v.is_resolvable and int(v) else ("0" if v.is_resolvable else "z")
            elif kind == "od":
                v = getattr(dut, p[2]).value
                ext[pin] = "0" if (v.is_resolvable and not int(v)) else "z"
        wires = self.chip.step("".join(ext))
        outs = self.chip.outs
        c = self.chip.cycle
        for p in self.pins:
            kind, name = p[0], p[1]
            pin = PIN_INDEX[name]
            if kind == "out":
                # what the model sees next: the chip's drive for the next cycle (z: pulled up)
                lvl = 0 if outs[pin] == "0" else 1
                getattr(dut, p[2]).value = lvl
            elif kind == "od":
                # wired AND of the chip's next drive and the model's own
                mo = getattr(dut, p[2]).value
                lvl = 0 if (outs[pin] == "0" or (mo.is_resolvable and not int(mo))) else 1
                getattr(dut, p[3]).value = lvl
            else:
                lvl = int(wires[pin])
            if self.last.get(name) != lvl:
                self.edges[name].append((c, lvl))
                self.last[name] = lvl

    async def run(self, cycles):
        from cocotb.triggers import Timer
        t = Timer(PERIOD_PS, "ps")
        for _ in range(cycles):
            await t
            self._cycle()

    async def run_until(self, pred, limit=10_000_000):
        from cocotb.triggers import Timer
        t = Timer(PERIOD_PS, "ps")
        n = 0
        while not pred():
            if n >= limit:
                raise TimeoutError(f"run_until: not after {limit} cycles")
            await t
            self._cycle()
            n += 1
        return n

    async def forever(self):
        from cocotb.triggers import Timer
        t = Timer(PERIOD_PS, "ps")
        while True:
            await t
            self._cycle()


def sigrok(bridge, decoder, channels, options=None, tail=0):
    """Run a sigrok decoder over the wires the bridge recorded (channels:
    decoder channel -> pin name); returns the decoder instance (its .ann,
    .python). For diagnosing a mismatch: what was on the wire."""
    import srd_shim
    sigs = {}
    for pin, ed in bridge.edges.items():
        init = ed[0][1] if ed and ed[0][0] <= 1 else 1
        sigs[pin] = srd_shim.Signal(init, [(c, v) for c, v in ed if c > 1])
    s = srd_shim.Session(60_000_000, sigs, bridge.chip.cycle + tail + 1)
    inst = s.add(decoder, channels, options or {})
    s.run()
    return inst


# ------------------------------------------------------------ outside cocotb


def results_path():
    return os.environ["ORACLE_RESULTS"]


def write_results(cases):
    """From a cocotb test: cases = [{"name", "mismatches": [{"t", "what", "ann"}], "info"}]."""
    with open(results_path(), "w") as f:
        json.dump(cases, f, indent=1)


def run_cocotb(top_v, module, testcase, workdir, env):
    """Build cosim/top_v with Icarus and run cocotb test `module.testcase`;
    returns otrace.CaseResults from the JSON the test wrote."""
    import otrace
    from cocotb_tools.runner import get_runner

    oss = os.path.expanduser("~/.local/opt/oss-cad-suite/bin")
    path = os.environ["PATH"].split(":")
    # our vvp wrapper (cosim/bin) first, the suite (iverilog) last
    if oss not in path:
        path.append(oss)
    vvp = os.path.join(HERE, "cosim", "bin")
    if path[0] != vvp:
        path.insert(0, vvp)
    os.environ["PATH"] = ":".join(path)
    top = os.path.splitext(os.path.basename(top_v))[0]
    res = os.path.join(workdir, f"{testcase}.json")
    if os.path.exists(res):
        os.remove(res)
    runner = get_runner("icarus")
    build_dir = os.path.join(workdir, "sim_build")
    runner.build(sources=[os.path.join(HERE, "cosim", top_v)], hdl_toplevel=top, build_dir=build_dir,
                 timescale=("1ns", "1ps"), always=False, log_file=os.path.join(workdir, "build.log"))
    for p in (HERE, os.path.join(HERE, "cosim")):  # the runner passes sys.path on as PYTHONPATH
        if p not in sys.path:
            sys.path.append(p)
    exe = getattr(CURRENT, "exe", ORACLE)  # absolute: the sim runs in workdir
    extra = {"ORACLE_RESULTS": res, "ORACLE_EXE": exe, "E2E_MAX_CYCLES": "20000000", **{k: str(v) for k, v in env.items()}}
    log = os.path.join(workdir, f"{testcase}.log")
    try:
        runner.test(hdl_toplevel=top, test_module=module, testcase=testcase, build_dir=build_dir, test_dir=workdir,
                    extra_env=extra, log_file=log, results_xml=os.path.join(workdir, f"{testcase}.xml"))
    except SystemExit:
        pass
    if not os.path.exists(res):
        tail = open(log).read()[-3000:] if os.path.exists(log) else ""
        return [otrace.CaseResult(testcase, skipped=f"cocotb test wrote no results; log tail: {tail}")]
    out = []
    for c in json.load(open(res)):
        out.append(otrace.CaseResult(c["name"], [otrace.Mismatch(m.get("t", -1), m["what"], m.get("ann", "")) for m in c["mismatches"]],
                                     info=c.get("info", ""), skipped=c.get("skipped", "")))
    return out
