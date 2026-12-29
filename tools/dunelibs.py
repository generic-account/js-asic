#!/usr/bin/env python3
"""The repo's library graph, read from the dune files: the one source the
hand builds (tools/obuild.sh, verif/handbuild.py, tools/rev/check.sh) take
their library lists from, so a library dune gains is a library they link.

  dunelibs.py dir LIB          the library's source directory
  dunelibs.py deps LIB         its local dependencies, closed, link order
  dunelibs.py link X...        X and their local dependencies, link order;
                               X a library name or DIR/dune[:EXE] (the
                               libraries of that dune file's executable
                               stanza named EXE, or its only one)
  --inline L,..                drop these libraries from the output (the
                               hand builds compile protoboards' files into
                               each executable)

Local: a library some dune file in the tree defines; others (hardcaml,
unix, ...) are left out. Sorted dependencies first, ties by name."""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SKIP = {"_build", ".git", "node_modules", "_opam"}


def sexps(text):
    """dune's s-expressions: lists of atoms and lists (comments dropped)."""
    text = re.sub(r";[^\n]*", "", text)
    toks = re.findall(r'\(|\)|"(?:[^"\\]|\\.)*"|[^\s()]+', text)
    stack = [[]]
    for t in toks:
        if t == "(":
            stack.append([])
        elif t == ")":
            x = stack.pop()
            stack[-1].append(x)
        else:
            stack[-1].append(t)
    return stack[0]


def field(stanza, key):
    for x in stanza[1:]:
        if isinstance(x, list) and x and x[0] == key:
            return [a for a in x[1:] if isinstance(a, str)]
    return []


def scan():
    libs = {}  # name -> (dir, deps)
    for d, ds, fs in os.walk(ROOT):
        ds[:] = [x for x in ds if x not in SKIP and not x.startswith("_")]
        if "dune" in fs:
            for st in sexps(open(os.path.join(d, "dune")).read()):
                if isinstance(st, list) and st and st[0] == "library":
                    n = field(st, "name")[0]
                    libs[n] = (os.path.relpath(d, ROOT), field(st, "libraries"))
    return libs


def exe_libs(spec):
    path, _, name = spec.partition(":")
    sts = [s for s in sexps(open(os.path.join(ROOT, path)).read()) if isinstance(s, list) and s and s[0] in ("executable", "executables")]
    if name:
        sts = [s for s in sts if name in field(s, "name") + field(s, "names")]
    if len(sts) != 1:
        sys.exit(f"dunelibs: {spec}: {len(sts)} executable stanzas")
    return field(sts[0], "libraries")


def link(libs, roots):
    out, seen = [], set()

    def visit(n, path):
        if n not in libs or n in seen:
            return
        if n in path:
            sys.exit(f"dunelibs: cycle at {n}")
        for d in sorted(libs[n][1]):
            visit(d, path + [n])
        seen.add(n)
        out.append(n)

    for r in roots:
        visit(r, [])
    return out


def main(argv):
    inline = set()
    if "--inline" in argv:
        i = argv.index("--inline")
        inline = set(argv[i + 1].split(","))
        argv = argv[:i] + argv[i + 2 :]
    libs = scan()
    cmd, args = argv[0], argv[1:]
    if cmd == "dir":
        print(libs[args[0]][0])
        return
    if cmd == "deps":
        r = link(libs, sorted(libs[args[0]][1]))
    elif cmd == "link":
        roots = []
        for a in args:
            roots += exe_libs(a) if "dune" in a else [a]
        r = link(libs, roots)
    else:
        sys.exit(__doc__)
    print(" ".join(x for x in r if x not in inline))


if __name__ == "__main__":
    main(sys.argv[1:])
