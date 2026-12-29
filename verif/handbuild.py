#!/usr/bin/env python3
"""Build the OCaml pieces the verification pipeline needs without dune
(dune cannot run inside the job sandbox: it needs socket()). Mimics dune's
wrapped libraries: module M of library L compiles to L__M, plus an alias
module L. Output in _build/hand/. Outside a sandbox, use dune instead
(make prove does).

  python3 verif/handbuild.py [target ...]   targets: tv spec jsc all
"""
import os, subprocess, sys, re, shutil

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "_build", "hand")
JOBS = []

def run(cmd, cwd=None):
    r = subprocess.run(cmd, cwd=cwd or ROOT, capture_output=True, text=True)
    if r.returncode != 0:
        sys.stderr.write(" ".join(cmd) + "\n" + r.stdout + r.stderr)
        sys.exit(1)
    return r.stdout

def newer(target, srcs):
    if not os.path.exists(target):
        return True
    t = os.path.getmtime(target)
    return any(os.path.getmtime(s) > t for s in srcs if os.path.exists(s))

def cap(s):
    return s[0].upper() + s[1:]

def ppx_driver(name, packages, extra_srcs=()):
    """A standalone ppx driver executable linking [packages] (+ local sources)."""
    exe = os.path.join(OUT, "ppx_" + name + ".exe")
    d = os.path.join(OUT, "ppx_" + name)
    os.makedirs(d, exist_ok=True)
    main = os.path.join(d, "ppx_main.ml")
    if not os.path.exists(main):
        open(main, "w").write("let () = Ppxlib.Driver.standalone ()\n")
    srcs = [os.path.join(ROOT, s) for s in extra_srcs]
    if newer(exe, srcs + [main]):
        local = []
        for s in srcs:
            dst = os.path.join(d, os.path.basename(s))
            shutil.copy(s, dst)
            local.append(dst)
        pk = ",".join(packages + ["ppxlib"])
        pre = []
        if extra_srcs:  # the local ppx itself uses metaquot
            pre = ["-ppx", os.path.join(OUT, "ppx_metaquot.exe") + " --as-ppx"]
        # ocamlfind's own ppx handling trips over the ppx_deriving fallbacks in
        # the Jane Street METAs, so resolve the closure and call ocamlopt directly
        q = ["ocamlfind", "query", "-predicates", "ppx_driver,native,mt,mt_posix", "-r"]
        dirs = run(q + ["-i-format", pk]).split()
        arcs = run(q + ["-a-format", "-format", "%d/%a", pk]).split()
        run(["ocamlfind", "ocamlopt", "-linkall"] + dirs + ["-I", "+compiler-libs", "-I", d] + pre + arcs + local + [main, "-o", exe])
    return exe

def ocamldep_sort(files, incl):
    out = run(["ocamldep", "-sort", "-modules"] + files)
    return out.split()

def library(name, srcdir, packages, deps, ppx=None, extra_files=(), exclude=()):
    """Compile [srcdir]/*.ml(i) as wrapped library [name] into OUT/name/."""
    d = os.path.join(OUT, name)
    os.makedirs(d, exist_ok=True)
    srcs = sorted(f for f in os.listdir(os.path.join(ROOT, srcdir)) if re.match(r"^[a-z][a-z0-9_]*\.mli?$", f) and f not in exclude)
    files = [os.path.join(ROOT, srcdir, f) for f in srcs] + [os.path.join(ROOT, f) for f in extra_files]
    mods = sorted({cap(os.path.basename(f).split(".")[0]) for f in files})
    L = cap(name)
    alias = os.path.join(d, name + ".ml-gen")
    alias_ml = os.path.join(d, name + ".ml")
    text = "".join(f"module {m} = {L}__{m}\n" for m in mods)
    if not os.path.exists(alias_ml) or open(alias_ml).read() != text:
        open(alias_ml, "w").write(text)
    incl = []
    for dep in deps:
        incl += ["-I", os.path.join(OUT, dep)]
    incl += ["-I", d]
    pk = ["-package", ",".join(packages)] if packages else []
    pp = ["-ppx", ppx + " --as-ppx"] if ppx else []
    common = ["ocamlfind", "ocamlopt", "-g", "-w", "-a", "-thread"] + pk + incl
    any_rebuilt = False
    if newer(os.path.join(d, name + ".cmx"), [alias_ml]):
        run(common + ["-no-alias-deps", "-w", "-49", "-c", alias_ml, "-o", os.path.join(d, name + ".cmx")])
        any_rebuilt = True
    # a dependency library rebuilt since: rebuild everything
    if newer(os.path.join(d, name + ".cmxa"), [os.path.join(OUT, dep, dep + ".cmxa") for dep in deps]):
        any_rebuilt = True
    # copy sources under prefixed names so ocamldep sorts them and errors are clear
    copies = []
    for f in files:
        base = os.path.basename(f)
        dst = os.path.join(d, f"{name}__{cap(base)}")
        if newer(dst, [f]):
            shutil.copy(f, dst)
        copies.append((f, dst))
    # dependency order from the originals
    order = ocamldep_sort([f for f in files if f.endswith(".ml")], incl)
    ordered = []
    byname = {os.path.basename(f): (f, c) for f, c in copies}
    cmxs = []
    for o in order:
        base = os.path.basename(o)
        f, c = byname[base]
        mli = f + "i"
        cmx = c[:-3] + ".cmx"
        deps_changed = any_rebuilt
        srcs_ = [f] + ([mli] if os.path.exists(mli) else [])
        if deps_changed or newer(cmx, srcs_):
            if os.path.exists(mli):
                run(common + pp + ["-open", L, "-o", c[:-3] + ".cmi", "-c", "-intf", byname[base + "i"][1] if (base + "i") in byname else mli])
            run(common + pp + ["-open", L, "-o", cmx, "-c", "-impl", c])
            any_rebuilt = True
        cmxs.append(cmx)
    cmxa = os.path.join(d, name + ".cmxa")
    if any_rebuilt or not os.path.exists(cmxa):
        run(["ocamlfind", "ocamlopt", "-a", "-o", cmxa, os.path.join(d, name + ".cmx")] + cmxs)
    return cmxa

def executable(name, main_srcs, packages, libs, ppx=None, outname=None):
    d = os.path.join(OUT, "exe_" + name)
    os.makedirs(d, exist_ok=True)
    files = []
    for s in main_srcs:
        dst = os.path.join(d, os.path.basename(s))
        if newer(dst, [os.path.join(ROOT, s)]):
            shutil.copy(os.path.join(ROOT, s), dst)
        files.append(dst)
    order = ocamldep_sort(files, [])
    incl = []
    for l in libs:
        incl += ["-I", os.path.join(OUT, l)]
    exe = os.path.join(OUT, (outname or name) + ".exe")
    cmxas = [os.path.join(OUT, l, l + ".cmxa") for l in libs]
    if newer(exe, files + cmxas):
        pk = ["-package", ",".join(packages)] if packages else []
        pp = ["-ppx", ppx + " --as-ppx"] if ppx else []
        run(["ocamlfind", "ocamlopt", "-g", "-w", "-a", "-thread", "-linkpkg"] + pk + incl + pp + cmxas + order + ["-o", exe], cwd=d)
    return exe

# every protocol file (dsl/boards/dune's globs)
# (boards.ml, which places the examples, last: ocamldep does not see inside let%program)
EXAMPLES = sorted("dsl/examples/" + f for f in os.listdir(os.path.join(ROOT, "dsl/examples")) if f.endswith(".ml") and f not in ("check.ml", "boards.ml")) + ["dsl/examples/boards.ml"]
FANOUT = sorted("dsl/fanout/" + f for f in os.listdir(os.path.join(ROOT, "dsl/fanout")) if f.endswith(".ml"))

HW_PK = ["hardcaml", "ppx_hardcaml.runtime", "ppx_jane.runtime-lib" if False else "ppx_sexp_conv.runtime-lib", "sexplib0",
         "ppx_compare.runtime-lib", "ppx_hash.runtime-lib", "ppx_enumerate.runtime-lib", "ppx_expect.runtime", "ppx_inline_test.runtime-lib",
         "ppx_here.runtime-lib", "ppx_bench.runtime-lib", "ppx_module_timer.runtime", "ppx_log.types", "ppx_string.runtime", "ppx_stable_witness.runtime",
         "base", "base_quickcheck", "base_quickcheck.ppx_quickcheck.runtime",
         "ppx_assert.runtime-lib", "stdio", "base.md5"]

# the library graph is dune's (tools/dunelibs.py reads the dune files);
# the hand build compiles protoboards' files into each executable
sys.path.insert(0, os.path.join(ROOT, "tools"))
import dunelibs
LIBS = dunelibs.scan()
INLINE = {"protoboards"}

def link_libs(*roots):
    """roots (library names or DIR/dune[:EXE]) closed over dune's deps, link order"""
    rs = []
    for r in roots:
        rs += dunelibs.exe_libs(r) if "dune" in r else [r]
    return [l for l in dunelibs.link(LIBS, rs) if l not in INLINE]

def lib(name, packages, ppx=None):
    return library(name, LIBS[name][0], packages, link_libs(*sorted(LIBS[name][1])), ppx=ppx)

def base_libs():
    os.makedirs(OUT, exist_ok=True)
    hw_ppx = ppx_driver("hw", ["ppx_hardcaml", "ppx_jane"])
    ppx_driver("metaquot", ["ppxlib.metaquot"])
    proto_ppx = ppx_driver("proto", [], ["dsl/ppx/ppx_proto.ml"])
    # hw/src (js_asic) is the one under ppx_jane / ppx_hardcaml
    for l in link_libs("compile/bin/dune"):
        lib(l, HW_PK if l == "js_asic" else [] if l == "chip_pkg" else ["hardcaml"], ppx=hw_ppx if l == "js_asic" else None)
    return proto_ppx

def verif_srcs(d):
    if not os.path.isdir(os.path.join(ROOT, d)):
        return []
    return sorted(os.path.join(d, f) for f in os.listdir(os.path.join(ROOT, d)) if f.endswith(".ml"))

def main(targets):
    proto_ppx = base_libs()
    libs = link_libs("compile/bin/dune")
    pk = HW_PK + ["str", "unix"]
    boards = EXAMPLES + FANOUT + ["dsl/boards/all_boards.ml"]
    if "jsc" in targets or "all" in targets:
        executable("jsc", boards + ["compile/bin/jsc.ml"], pk, libs, ppx=proto_ppx)
    if "frames" in targets:  # the frame layer alone (frames_main.ml)
        lib("jsverif", pk)
        fs = [f for f in verif_srcs("verif/spec") if os.path.basename(f).startswith("frame")]
        executable("frames", boards + verif_srcs("verif/protocols") + fs, pk, link_libs("verif/spec/dune"), ppx=proto_ppx)
    if any(t in targets for t in ("lib", "tv", "spec", "all")):
        lib("jsverif", pk)
    if "tv" in targets or "all" in targets:
        executable("tv", boards + verif_srcs("verif/protocols") + verif_srcs("verif/tv"), pk, link_libs("verif/tv/dune"), ppx=proto_ppx)
    if "spec" in targets or "all" in targets:
        # spec_main only: frames_main is its own executable (as in verif/spec/dune);
        # linked in, it ran first and exited before the lines layer
        sp = [f for f in verif_srcs("verif/spec") if os.path.basename(f) != "frames_main.ml"]
        executable("spec", boards + verif_srcs("verif/protocols") + sp, pk, link_libs("verif/spec/dune"), ppx=proto_ppx)

if __name__ == "__main__":
    main(sys.argv[1:] or ["jsc"])
