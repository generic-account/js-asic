"""I2C (dsl/examples/i2c.ml: one i2c_node process, read_register as the
controller, target at my_addr).

Oracles: sigrok `i2c` on the SDA/SCL nets of our controller/target runs
(board tests and random cases), and cocotbext-i2c (I2cMaster driving our
target; I2cMemory, stretching SCL, as the target of our controller:
cosim/rev_i2c.py).
"""

from checks import check
from otrace import CaseResult, Mismatch, ann_near


def decode(bench, scl="scl", sda="sda", tail=2000):
    s = bench.session(tail=tail)
    d = s.add("i2c", {"scl": scl, "sda": sda})
    s.run()
    out = []
    for ss, es, (ptype, pdata) in d.python:
        if ptype == "BITS":
            continue
        out.append((ss, ptype if pdata is None else f"{ptype} {pdata:02X}"))
    return out, d


def read_register_seq(dev, reg, value, acked):
    """What a register read looks like on the bus (UM10204 3.1.10 combined format)."""
    if not acked:
        return ["START", f"ADDRESS WRITE {dev:02X}", "NACK", "STOP"]
    return ["START", f"ADDRESS WRITE {dev:02X}", "ACK", f"DATA WRITE {reg:02X}", "ACK", "START REPEAT",
            f"ADDRESS READ {dev:02X}", "ACK", f"DATA READ {value:02X}", "NACK", "STOP"]


def compare(want, got, d, what="bus"):
    mm = []
    g = [p for _, p in got]
    for i in range(max(len(want), len(g))):
        w = want[i] if i < len(want) else "nothing"
        x = g[i] if i < len(g) else "nothing"
        if w != x:
            t = got[i][0] if i < len(got) else -1
            mm.append(Mismatch(t, f"{what} item {i}: expected {w}, decoder gave {x}", ann_near(d, t)))
            break  # the rest is offset
    if d.error:
        mm.append(Mismatch(-1, f"decoder error: {d.error}"))
    return mm


def check_read_register(tr):
    """A trace with one controller (write device/register) and targets
    (write my_addr, push read_data): the bus vs the host, and the
    controller's result vs the decoded byte."""
    b = tr.benches[0]
    ctl = [h for h in tr.host("write", port="device")][-1]
    dev = ctl.value
    reg = tr.values("write", ctl.inst, "register", ctl.chip)[-1]
    targets = [h for h in tr.host("write", port="my_addr")]
    match = [t for t in targets if t.value == dev]
    acked = bool(match)
    value = None
    if acked:
        t = match[0]
        pushed = tr.values("push", t.inst, "read_data", t.chip)
        value = pushed[0] if pushed else 0xFF
    got, d = decode(b)
    mm = compare(read_register_seq(dev, reg, value or 0, acked), got, d)
    reads = tr.values("read", ctl.inst, "value", ctl.chip)
    if acked and reads and reads[-1] != value:
        mm.append(Mismatch(-1, f"controller's value {reads[-1]:#x}, the bus carried {value:#x}"))
    st = tr.notes.get("status")
    if st is not None:
        want = "done" if acked else "failed 1"  # Nack is error 1
        if st != want:
            mm.append(Mismatch(-1, f"controller status {st}, expected {want}"))
    return CaseResult(tr.name, mm, info=f"dev={dev:#x} reg={reg:#x} acked={acked} {tr.notes.get('stretches', '')}")


# On the RTL, i2c_node is a known compiler bug: its proof is refuted
# (Makefile TV_XFAIL i2c_pair/i2c_node#1,#2; docs/verification.md, Bugs B),
# and the chip reports FAIL before the first START (sigrok sees no bus
# activity). Every RTL mismatch of these checks is that bug until it is fixed.
I2C_RTL = ((".", "RTL known"),)

check(protocol="i2c", known_rtl=I2C_RTL, oracle="sigrok i2c", kind="board", tests=("i2c", "i2c_pair"), fn=check_read_register,
      direction="board tests: bus vs host", note="controller read_register vs our target; 'i2c' has a stretching target")
check(protocol="i2c", known_rtl=I2C_RTL, oracle="sigrok i2c", kind="gen", scen="i2c_read", fn=check_read_register, cases=150,
      direction="our controller+target -> decoder",
      note="random address/register/value, 20% absent target (NACK), 0..3 clock stretches of up to 25 us")


# ------------------------------------------------------------ reverse (cocotbext-i2c)


def reverse(testcase):
    def fn(n, seed, workdir):
        import cosim
        return cosim.run_cocotb("top_i2c.v", "rev_i2c", testcase, workdir, {"ORACLE_N": n, "ORACLE_SEED": seed})
    fn.testcase = testcase
    return fn


check(protocol="i2c", known_rtl=I2C_RTL, oracle="cocotbext-i2c I2cMaster", kind="reverse", fn=reverse("master_to_target"), cases=30,
      direction="model controller -> our target",
      note="random writes (register + 1..6 bytes), reads of 1..6 bytes, write+Sr+read, absent addresses; 100..800 kbit/s")
check(protocol="i2c", known_rtl=I2C_RTL, oracle="cocotbext-i2c I2cMemory", kind="reverse", fn=reverse("controller_to_memory"), cases=30,
      direction="our controller -> model target",
      note="read_register from a 256-byte I2cMemory that stretches SCL 0..40 us in each byte handler; absent address -> Nack")
