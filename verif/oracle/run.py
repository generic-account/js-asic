"""The oracle runner: checks our protocol implementations (the core
interpreter running dsl/core/boards) against code written by
other people: sigrok's decoders (srd_shim.py) on the waveforms we transmit,
and cocotbext bus models (cosim.py) driving our receivers; on the
interpreter and on the barrel chip's RTL. The checks' and scenarios'
headers name the old DSL's sources they were first written against
(dsl/examples, dsl/fanout, dsl/interp/test): removed at W10c (2a9cbf0).

  python run.py [--target interp,rtl] [--n N] [--seed S] [--only PROTO,..]
                [--kind board,gen,reverse] [--jobs J] [--out DIR]

Targets: interp (the reference interpreter, bin/) and rtl (the barrel
chip's RTL in Cyclesim, closed loop in the bench, bin_rtl/).

Writes OUT/results.json and OUT/results.md (the table) and prints the
table; exits 1 if any mismatch is unclassified or a case could not run.
"""

import argparse
import concurrent.futures as cf
import glob
import importlib
import json
import os
import subprocess
import sys
import threading
import time
import traceback

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import otrace  # noqa: E402
from checks import CHECKS  # noqa: E402

ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
# the executables (dune: bin/ on the interpreter, bin_rtl/ on the barrel chip RTL)
# (ORACLE_DUNE_BUILD: another dune build dir, e.g. one built with --build-dir)
_B = os.path.abspath(os.environ.get("ORACLE_DUNE_BUILD", os.path.join(ROOT, "_build")))
EXES = {"interp": os.path.join(_B, "default", "verif", "oracle", "bin", "oracle_main.exe"),
        "rtl": os.path.join(_B, "default", "verif", "oracle", "bin_rtl", "oracle_main.exe")}
ORACLE = os.environ.get("ORACLE_EXE", EXES["interp"])


BROKEN = []


def load_checks():
    for f in sorted(glob.glob(os.path.join(HERE, "checks", "*.py"))):
        m = os.path.basename(f)[:-3]
        if m != "__init__":
            try:
                importlib.import_module("checks." + m)
            except Exception:
                print(f"warning: checks/{m}.py failed to import:\n{traceback.format_exc(limit=2)}", file=sys.stderr)
                BROKEN.append(m)


def run_oracle(exe, args, env=None):
    r = subprocess.run([exe] + args, capture_output=True, text=True, env=env)
    if r.returncode != 0:
        raise RuntimeError(f"{exe} {' '.join(args)}: {r.returncode}\n{r.stderr[-2000:]}")
    return r.stdout



def check_trace(c, path, target):
    try:
        tr = otrace.load(path)
    except Exception as ex:
        return otrace.CaseResult(os.path.basename(path), skipped=f"trace unreadable: {ex}")
    if target == "rtl" and tr.mode == "rtl" and not any(tr.rtl_chips()):
        return otrace.CaseResult(tr.name, skipped="no chip on the RTL: " + (tr.notes.get("rtl_missing") or "?")[:200])
    if tr.status != "ok":
        res = otrace.CaseResult(tr.name, [otrace.Mismatch(-1, f"{target} run failed: {tr.status}")])
    else:
        try:
            res = c.fn(tr)
        except Exception:
            res = otrace.CaseResult(tr.name, [otrace.Mismatch(-1, "check raised: " + traceback.format_exc(limit=3).replace("\n", " | "))])
    if target == "rtl":
        n, k = sum(tr.rtl_chips()), len(tr.rtl_chips())
        if n < k:
            res.info = (res.info + "; " if res.info else "") + f"{n}/{k} chips on the RTL ({tr.notes.get('rtl_missing', '')[:120]})"
        if tr.notes.get("rtl_faults"):
            res.info = (res.info + "; " if res.info else "") + "RTL faults: " + tr.notes["rtl_faults"][:160]
    otrace.classify(res.mismatches, c.known + (c.known_rtl if target == "rtl" else ()))
    if target == "rtl":
        rtl_residue(res.mismatches, tr.notes.get("rtl_faults"))
    return res


def rtl_residue(mismatches, faults=None):
    """On the RTL, what no known pattern explains: the chip disagrees with
    the standard where the interpreter (the reference) does not, since the
    interpreter's run of the same check is all classified. 'RTL known' if
    the RTL flags itself (a late port: the e2e fails the same way), else
    'RTL divergence': a finding for the compiler (docs/verification-oracles.md)."""
    for m in mismatches:
        if m.cause == "unclassified":
            # a run that raised is the harness's (open), not the chip's
            m.cause = "open" if "run failed" in m.what else "RTL known" if faults else "RTL divergence"


def run_check(c, opts, target):
    t0 = time.time()
    exe = EXES[target]
    out_dir = os.path.join(opts.out, target)
    capture_dir = os.path.join(out_dir, "capture")
    if c.kind == "board":
        results = []
        for t in c.tests:
            p = os.path.join(capture_dir, t + ".json")
            if not os.path.exists(p):
                results.append(otrace.CaseResult(t, skipped="no trace (board test missing?)"))
            else:
                results.append(check_trace(c, p, target))
    elif c.kind == "gen":
        n = opts.n or (c.cases if target == "interp" else max(1, c.cases // opts.rtl_div))
        d = os.path.join(out_dir, "gen", c.scen)
        os.makedirs(d, exist_ok=True)
        if opts.no_gen:  # traces made elsewhere (traces.sh)
            out = "(--no-gen)"
            n = len(glob.glob(os.path.join(d, "*.json"))) or n
        else:
            for f in glob.glob(os.path.join(d, "*.json")):
                os.remove(f)
            try:
                out = run_oracle(exe, ["gen", d, c.scen, str(n), str(opts.seed)], env=oracle_env(target))
            except Exception as ex:
                out = str(ex)
        results = [check_trace(c, p, target) for p in sorted(glob.glob(os.path.join(d, "*.json")))]
        if len(results) < n:
            results.append(otrace.CaseResult(c.scen, skipped=f"only {len(results)} of {n} traces: {out[-500:]}"))
    else:
        n = opts.n or (c.cases if target == "interp" else max(1, c.cases // opts.rtl_div))
        d = os.path.join(out_dir, "reverse", c.protocol.replace(" ", "_").replace("/", "_") + "_" + c.fn_name)
        os.makedirs(d, exist_ok=True)
        import cosim
        cosim.CURRENT.exe = exe
        cosim.CURRENT.env = oracle_env(target)
        try:
            results = c.fn(n, opts.seed, d)
        except Exception:
            results = [otrace.CaseResult(c.protocol, skipped="reverse run raised: " + traceback.format_exc(limit=4).replace("\n", " | "))]
        for r in results:
            otrace.classify(r.mismatches, c.known + (c.known_rtl if target == "rtl" else ()))
            if target == "rtl":
                rtl_residue(r.mismatches)
    return c, target, results, time.time() - t0


def oracle_env(target):
    env = dict(os.environ)
    if target == "rtl":
        # the RTL runs as long as the test (e2e's default stops at 400k)
        env.setdefault("E2E_MAX_CYCLES", "20000000")
    return env


def summarise(c, target, results, secs):
    cases = len(results)
    skipped = [r for r in results if r.skipped]
    failed = [r for r in results if r.mismatches]
    causes = {}
    for r in failed:
        for m in r.mismatches:
            causes.setdefault(m.cause, []).append((r.name, m))
    examples = {k: [f"{n}: t={m.t} {m.what}" + (f" [{m.ann}]" if m.ann else "") for n, m in v[:3]] for k, v in causes.items()}
    return {
        "protocol": c.protocol,
        "target": target,
        "oracle": c.oracle,
        "kind": c.kind,
        "direction": c.direction,
        "cases": cases,
        "passed": cases - len(failed) - len(skipped),
        "failed": len(failed),
        "skipped": len(skipped),
        "skip_reasons": sorted({r.skipped[:300] for r in skipped})[:3],
        "mismatches": {k: len(v) for k, v in causes.items()},
        "examples": examples,
        "note": c.note,
        "seconds": round(secs, 1),
    }


def table(rows):
    out = ["| protocol | target | direction | oracle | kind | cases | pass | fail | mismatches (cause: count) |",
           "|---|---|---|---|---|---|---|---|---|"]
    for r in rows:
        mm = ", ".join(f"{k}: {v}" for k, v in sorted(r["mismatches"].items())) or "-"
        if r["skipped"]:
            mm += f"; {r['skipped']} not run"
        out.append(f"| {r['protocol']} | {r.get('target', 'interp')} | {r['direction']} | {r['oracle']} | {r['kind']} | {r['cases']} | {r['passed']} | {r['failed']} | {mm} |")
    return "\n".join(out)


def capture(target, tests, opts):
    """The board tests' traces, in parallel chunks (one process each)."""
    d = os.path.join(opts.out, target, "capture")
    os.makedirs(d, exist_ok=True)
    k = max(1, min(opts.jobs, len(tests)))
    chunks = [tests[i::k] for i in range(k)]
    print(f"[{target}] capturing {len(tests)} board tests in {k} processes ...", flush=True)
    with cf.ThreadPoolExecutor(max_workers=k) as ex:
        list(ex.map(lambda ch: run_oracle(EXES[target], ["capture", d] + ch, env=oracle_env(target)), chunks))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--target", default="interp", help="interp,rtl")
    ap.add_argument("--n", type=int, default=0, help="cases per randomised check (default: each check's own)")
    ap.add_argument("--rtl-div", type=int, default=5, help="on the RTL, each check's own count / this (default 5)")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--only", default="", help="comma-separated protocol names (substring match)")
    ap.add_argument("--kind", default="board,gen,reverse")
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    ap.add_argument("--out", default=os.path.join(HERE, "out"))
    ap.add_argument("--no-capture", action="store_true", help="reuse OUT/<target>/capture")
    ap.add_argument("--no-gen", action="store_true", help="check the gen traces in OUT/<target>/gen (traces.sh)")
    ap.add_argument("--print-scens", action="store_true", help="print traces.sh's SCEN:N list for --target and exit")
    ap.add_argument("--merge", action="store_true", help="keep OUT/results.json rows of the checks not run")
    opts = ap.parse_args()
    opts.out = os.path.abspath(opts.out)
    load_checks()
    kinds = opts.kind.split(",")
    targets = opts.target.split(",")
    only = [s for s in opts.only.split(",") if s]
    sel = [c for c in CHECKS if c.kind in kinds and (not only or any(o in c.protocol for o in only))]
    if opts.print_scens:
        t = targets[0]
        print(" ".join(sorted({f"{c.scen}:{opts.n or (c.cases if t == 'interp' else max(1, c.cases // opts.rtl_div))}" for c in sel if c.kind == "gen"})))
        return
    os.makedirs(opts.out, exist_ok=True)
    for target in targets:
        if not os.path.exists(EXES[target]):
            sys.exit(f"{EXES[target]} not built: dune build ./verif/oracle/bin{'_rtl' if target == 'rtl' else ''}/oracle_main.exe")
        tests = sorted({t for c in sel if c.kind == "board" for t in c.tests})
        if tests and not opts.no_capture:
            capture(target, tests, opts)
    rows, details = [], []
    key = lambda r: (r["protocol"], r.get("target", "interp"), ["board", "gen", "reverse"].index(r["kind"]), r["direction"], r["oracle"])  # noqa: E731
    prev = os.path.join(opts.out, "results.json")
    kept = json.load(open(prev)) if opts.merge and os.path.exists(prev) else []
    lock = threading.Lock()

    def write():
        """results.json / results.md so far (after each check: a run
        stopped midway keeps what it did)"""
        with lock:
            fresh = {key(d["check"]) for d in details}
            ds = sorted(details + [d for d in kept if key(d["check"]) not in fresh], key=lambda d: key(d["check"]))
            with open(prev + ".tmp", "w") as f:
                json.dump(ds, f, indent=1)
            os.replace(prev + ".tmp", prev)
            with open(os.path.join(opts.out, "results.md"), "w") as f:
                f.write(table([d["check"] for d in ds]) + "\n\n")
                for d in ds:
                    s = d["check"]
                    if s["examples"] or s["skip_reasons"] or s["note"]:
                        f.write(f"- **{s['protocol']}** ({s.get('target', 'interp')}, {s['kind']}, {s['direction']}, {s['oracle']}): {s['note']}\n")
                        for cause, ex in s["examples"].items():
                            for e in ex:
                                f.write(f"  - {cause}: {e}\n")
                        for r in s["skip_reasons"]:
                            f.write(f"  - not run: {r}\n")
            return [d["check"] for d in ds]

    with cf.ThreadPoolExecutor(max_workers=opts.jobs) as ex:
        futs = [ex.submit(run_check, c, opts, target) for target in targets for c in sel]
        for f in cf.as_completed(futs):
            c, target, results, secs = f.result()
            s = summarise(c, target, results, secs)
            rows.append(s)
            details.append({"check": s, "cases": [{"name": r.name, "ok": r.ok, "skipped": r.skipped, "info": r.info,
                                                     "mismatches": [vars(m) for m in r.mismatches]} for r in results]})
            print(f"  [{target}] {c.protocol} [{c.kind}] {c.oracle}: {s['passed']}/{s['cases']} pass ({secs:.0f}s)", flush=True)
            write()
    rows = write()
    md = table(rows)
    print(md)
    # the gate: unclassified mismatches and checks that could not run, on
    # the interpreter; on the RTL, unclassified mismatches only (its
    # images and e2e state are docs/flow.md section 4's)
    bad = sum(r["mismatches"].get("unclassified", 0) + (r["skipped"] if r.get("target", "interp") == "interp" else 0) for r in rows)
    bad += len(BROKEN) * (not only)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
