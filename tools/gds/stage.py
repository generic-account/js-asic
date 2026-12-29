#!/usr/bin/env python3
"""Stage GDS runs for burst (burst/gds): a separate git repo with burst/gds's files and one designs/NAME per run.

  stage.py STAGE_DIR --design NAME=NETLIST.v,CONFIG.json[,OVERRIDES.json] [--design ...] [--test]

CONFIG is a merged LibreLane config (TT keys included). Files it references as dir::X are copied from
CONFIG's directory, else OVERRIDES' directory, else the repo's src/. OVERRIDES (a JSON object) is applied on top; a key "-KEY" deletes
KEY. The netlist is copied as src/<DESIGN_NAME>.v; info.yaml is the repo's. Then:
  cd STAGE_DIR && burst sweep grid.toml --backend gce --workers N --parallel 1 --max-hours H
"""
import argparse, json, os, shutil, subprocess

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
GDS = os.path.join(REPO, "burst", "gds")

def load(p):
    return json.loads(open(p).read(), object_pairs_hook=lambda kv: {k: v for k, v in kv if k != "//"})

def refs(x):
    if isinstance(x, str):
        if x.startswith("dir::") and not x.startswith("dir::../tt/"):
            yield x[5:]
    elif isinstance(x, list):
        for y in x: yield from refs(y)
    elif isinstance(x, dict):
        for y in x.values(): yield from refs(y)

ap = argparse.ArgumentParser()
ap.add_argument("stage")
ap.add_argument("--design", action="append", default=[])
ap.add_argument("--test", action="store_true", help="add the 1x1 counter smoke test (burst/gds/test)")
ap.add_argument("--root-file", action="append", default=[], help="NAME=PATH: copy PATH into designs/NAME/ (the run's cwd, e.g. a librelane_plugin_*.py)")
ap.add_argument("--flow-env", action="append", default=[], help="NAME=LINE for designs/NAME/flow.env")
a = ap.parse_args()

st = os.path.abspath(a.stage)
os.makedirs(st, exist_ok=True)
for f in ["burst.toml", "setup.sh", "env.sh", "task.sh", "summary.py"]:
    shutil.copy(os.path.join(GDS, f), st)
names = []
if a.test:
    shutil.rmtree(os.path.join(st, "designs", "test"), ignore_errors=True)
    shutil.copytree(os.path.join(GDS, "test"), os.path.join(st, "designs", "test"))
    names.append("test")
for spec in a.design:
    name, rest = spec.split("=", 1)
    parts = rest.split(",")
    netlist, config = parts[0], parts[1]
    c = load(config)
    if len(parts) > 2:
        for k, v in load(parts[2]).items():
            if k.startswith("-"): c.pop(k[1:], None)
            else: c[k] = v
    top = c["DESIGN_NAME"]
    c["VERILOG_FILES"] = [f"dir::{top}.v"]
    c["FP_DEF_TEMPLATE"] = "dir::../tt/tech/ihp-sg13cmos5l/def/tt_block_8x4_pgvdd.def"
    d = os.path.join(st, "designs", name)
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(os.path.join(d, "src"))
    shutil.copy(netlist, os.path.join(d, "src", f"{top}.v"))
    for r in set(refs(c)):
        if r == f"{top}.v": continue
        for base in [os.path.dirname(os.path.abspath(config))] + [os.path.dirname(os.path.abspath(p)) for p in parts[2:]] + [os.path.join(REPO, "src")]:
            if os.path.exists(os.path.join(base, r)):
                shutil.copy(os.path.join(base, r), os.path.join(d, "src", r)); break
        else:
            raise SystemExit(f"{name}: {r} not found")
    json.dump(c, open(os.path.join(d, "src", "config.json"), "w"), indent=1)
    shutil.copy(os.path.join(REPO, "info.yaml"), d)
    names.append(name)
for rf in a.root_file:
    n, p = rf.split("=", 1)
    shutil.copy(p, os.path.join(st, "designs", n))
for fe in a.flow_env:
    n, line = fe.split("=", 1)
    open(os.path.join(st, "designs", n, "flow.env"), "a").write(line + "\n")
with open(os.path.join(st, "grid.toml"), "w") as g:
    g.write('command = "bash task.sh {name}"\n')
    for n in names:
        g.write(f'[[tasks]]\nname = "{n}"\n')
if not os.path.isdir(os.path.join(st, ".git")):
    subprocess.run(["git", "init", "-q", st], check=True)
subprocess.run(["git", "-C", st, "add", "-A"], check=True)
subprocess.run(["git", "-C", st, "-c", "user.email=x@y", "-c", "user.name=stage", "commit", "-qm", "stage", "--allow-empty"], check=True)
print(st, names)
