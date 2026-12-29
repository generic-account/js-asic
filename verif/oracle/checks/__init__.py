"""The checks, one module per protocol family. Each module calls `check()`
at import; run.py imports every module here.

kind:
  board    fn(trace) -> CaseResult, for each board test in `tests`
           (traces from oracle.exe capture)
  gen      fn(trace) -> CaseResult, for each randomised case of OCaml
           scenario `scen` (traces from oracle.exe gen)
  reverse  fn(n, seed, workdir) -> [CaseResult]: an independent model
           drives our receiver (cosim.py), n random cases
known: (regex, cause) pairs ('open': seen, not traced yet; listed in
docs/verification-oracles.md, not failing the run) matched against each mismatch's text and
annotation; cause is one of CAUSES. Mismatches that match none are
'unclassified' and fail the run.
"""

from dataclasses import dataclass, field

CAUSES = ("our bug", "oracle limitation", "DSL semantics", "test model", "RTL known", "RTL divergence", "open")


@dataclass
class Check:
    protocol: str
    oracle: str
    kind: str
    fn: object
    tests: tuple = ()
    scen: str = None
    cases: int = 50
    known: tuple = ()
    known_rtl: tuple = ()  # more, on the RTL target only
    note: str = ""
    direction: str = ""  # e.g. "our TX -> sigrok", "cocotbext -> our RX"


CHECKS = []


def check(**kw):
    c = Check(**kw)
    assert c.kind in ("board", "gen", "reverse"), c.kind
    for _, cause in c.known:
        assert cause in CAUSES, cause
    for _, cause in c.known_rtl:
        assert cause in CAUSES, cause
    c.fn_name = getattr(c.fn, "__name__", "fn") if c.kind != "reverse" else (getattr(c.fn, "testcase", None) or getattr(c.fn, "__name__", "fn"))
    CHECKS.append(c)
    return c
