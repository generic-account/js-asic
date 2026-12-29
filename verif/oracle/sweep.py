"""Receiver tolerance sweeps: how far off the standard's nominal waveform
can a line be before our receiver gets it wrong, against what the
standard asks a receiver to take.

Waveforms are built here from the standards (not from our DSL), in
picoseconds, and sampled at 60 MHz the way the chip's input sees them
(the level at each cycle's start); `oracle_main.exe serve` runs the
receiver (cosim.Chip, open loop: no cocotb, the line is driven a run of
equal cycles at a time). On the RTL target (`--target rtl`) the receiver
is the barrel chip's RTL and its words are its own host's pops.

Per protocol and impairment, values are tried in increasing order; at
each, N random cases (random data, random signs and phases); the limit is
the largest value where all N pass. Each value is also tried at the
nominal (0) first: a failure there is a bug, not a tolerance.

  python sweep.py [--target interp|rtl] [--only uart,eth,..] [--n N] [--out DIR]

Writes OUT/<target>/sweep.json and prints a table (docs/verification-oracles.md).
"""

import argparse
import json
import os
import random
import sys
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import cosim  # noqa: E402

T_PS = 1e12 / 60e6  # one cycle


class Wave:
    """Pin levels as (time ps, pin, level) events, sampled per cycle."""

    def __init__(self, init):
        self.init = dict(init)  # pin -> level
        self.ev = []

    def at(self, t, pin, v):
        self.ev.append((t, pin, v))

    def drive(self, chip, pins, tail_cycles=0, idle=None, poll=None, poll_every=2000):
        """Step `chip` through the wave: each cycle's ext drive is the level
        of every pin at the cycle's start (pins not in the wave: z). A pin
        listed in `idle` is driven 'z' when its level is 1 (open drain)."""
        idx = cosim.PIN_INDEX
        lv = dict(self.init)
        if chip.mode == "rtl":
            # the setup (writes, start) goes over the test host's SPI and
            # takes some hundred cycles a call: hold the idle levels until
            # it is done, or the wave's first bits reach a stopped engine
            ext = ["z"] * 24
            for p in pins:
                v = lv.get(p, 1)
                ext[idx[p]] = "z" if (idle and p in idle and v) else str(v)
            chip.step("".join(ext), RTL_LEAD)
        ev = sorted(self.ev, key=lambda e: e[0])
        end = (ev[-1][0] / T_PS if ev else 0) + tail_cycles
        i, c, since = 0, 0, 0
        while c < end:
            while i < len(ev) and ev[i][0] <= c * T_PS:
                lv[ev[i][1]] = ev[i][2]
                i += 1
            nxt = int(-(-ev[i][0] // T_PS)) if i < len(ev) else int(end) + 1  # the first cycle that sees it
            n = max(1, min(nxt, int(end) + 1) - c)
            ext = ["z"] * 24
            for p in pins:
                v = lv.get(p, 1)
                ext[idx[p]] = "z" if (idle and p in idle and v) else str(v)
            chip.step("".join(ext), n)
            c += n
            since += n
            if poll and since >= poll_every:
                poll()
                since = 0


RTL_LEAD = 4000  # cycles


class NoRtl(Exception):
    pass


def results(chip, inst, fifo, acc):
    """The receiver's words: on the RTL its own pops (final), else the
    interpreter's drained."""
    if chip.mode == "rtl":
        why = chip.not_on_rtl()
        if why:
            raise NoRtl(why)
        return chip.final(inst, fifo)
    return acc + chip.drain(inst, fifo)


# ------------------------------------------------------------------ UART


def uart_case(rng, value, kind, target):
    """8E1 (the uart board's receiver: rx ui0, baud_divisor). kind: 'rate'
    = the sender's baud off by +-value %, 'jitter' = each edge moved by up
    to +-value % of a bit."""
    div = rng.choice([16, 20, 52, rng.randint(16, 200)])
    bit = div * T_PS
    err = value / 100 * rng.choice([-1, 1]) if kind == "rate" else 0
    jit = value / 100 * bit if kind == "jitter" else 0
    tb = bit * (1 + err)
    w = Wave({"ui0": 1})
    t = 2 * 11 * bit
    chars = [rng.randrange(256) for _ in range(rng.randint(3, 8))]
    for b in chars:
        bits = [0] + [(b >> i) & 1 for i in range(8)] + [bin(b).count("1") & 1, 1]
        last = 1
        for k, v in enumerate(bits):
            if v != last:
                w.at(t + k * tb + rng.uniform(-jit, jit), "ui0", v)
                last = v
        t += 11 * tb + rng.choice([0, 0, rng.uniform(0, 3) * bit])
    chip = cosim.Chip("uart")
    try:
        chip.write("receiver", "baud_divisor", div)
        chip.start("receiver", "receive_bytes")
        acc = []
        w.drive(chip, ["ui0"], tail_cycles=14 * div, poll=lambda: acc.extend(chip.drain("receiver", "rx_data")))
        got = results(chip, "receiver", "rx_data", acc)
    finally:
        chip.close()
    return got == chars, f"div {div} err {err*100:+.2f}% got {[hex(x) for x in got][:4]}.. want {[hex(x) for x in chars][:4]}.."


# ------------------------------------------------------------------ 10BASE-T


def eth_case(rng, value, kind, target):
    """A 10BASE-T frame (802.3 7.3.1.1: preamble 7 x 55, SFD D5, bit 0
    first, a 1 low then high), into eth_rx (rd ui0). kind 'jitter' = each
    transition moved by up to +-value ns (the clock +-100 ppm off);
    'ppm' = the clock off by value ppm (no jitter)."""
    n = rng.randint(46, 100)
    frame = bytes(rng.randrange(256) for _ in range(14 + n))
    fcs = zlib.crc32(frame).to_bytes(4, "little")
    wire = bytes([0x55] * 7 + [0xD5]) + frame + fcs
    bits = [(x >> i) & 1 for x in wire for i in range(8)]
    ppm = value if kind == "ppm" else 100
    err = rng.choice([-1, 1]) * ppm * 1e-6
    jit = value * 1000 if kind == "jitter" else 0
    half = 50_000 * (1 + err)
    w = Wave({"ui0": 1})
    t = 100 * T_PS + rng.uniform(0, T_PS)
    for b in bits:
        for lvl in (1 - b, b):
            w.at(t + rng.uniform(-jit, jit), "ui0", lvl)
            t += half
    w.at(t + half, "ui0", 1)  # idle
    chip = cosim.Chip("eth_rx_only")
    chip_mode = [chip.mode]
    try:
        chip.start("eth_rx", "receive_frames")
        acc = []
        w.drive(chip, ["ui0"], tail_cycles=1200, poll=lambda: acc.extend(chip.drain("eth_rx", "rx_bytes")), poll_every=300)
        got = results(chip, "eth_rx", "rx_bytes", acc)
    finally:
        chip.close()
    want = list(frame + fcs)
    if chip_mode[0] == "rtl":
        # the test host pops a byte in ~160 cycles over SPI (count, then
        # the word), the line brings one every 48: the 16-byte FIFO
        # overflows after ~24 bytes; on the RTL the first 20 are compared
        got, want = got[:20], want[:20]
    j = next((i for i in range(min(len(got), len(want))) if got[i] != want[i]), min(len(got), len(want)))
    return got == want, f"{len(frame)}B {err*1e6:+.0f}ppm: {len(got)} bytes, first diff at {j}"


# ------------------------------------------------------------------ DMX512


def dmx_case(rng, value, kind, target):
    """E1.11 packets into the dmx512_board's receiver (rx ui0): BREAK, MAB,
    START code 0, slots (8N2 at 250 kbit/s). kind 'rate' = +-value % baud
    error; 'mab' = the MAB value us (the receiver must take >= 8 us,
    E1.11 Table 6); 'break' = the BREAK value us (receivers: >= 88 us)."""
    bit = 4e6  # ps
    err = value / 100 * rng.choice([-1, 1]) if kind == "rate" else 0
    tb = bit * (1 + err)
    brk = (value if kind == "break" else 92) * 1e6
    mab = (value if kind == "mab" else 12) * 1e6
    footprint = rng.randint(1, 8)
    first = rng.randint(1, 4)
    nslots = first + footprint + rng.randint(0, 3)
    slots = [rng.randrange(256) for _ in range(nslots)]
    w = Wave({"ui0": 1})
    t = 50e6
    for _ in range(2):
        w.at(t, "ui0", 0)
        t += brk
        w.at(t, "ui0", 1)
        t += mab
        for b in [0] + slots:
            bits = [0] + [(b >> i) & 1 for i in range(8)] + [1, 1]
            last = 1
            for k, v in enumerate(bits):
                if v != last:
                    w.at(t + k * tb, "ui0", v)
                    last = v
            t += 11 * tb
        t += 200e6
    chip = cosim.Chip("dmx512_board")
    try:
        chip.write("receiver", "first_slot", first)
        chip.write("receiver", "footprint", footprint)
        chip.write("receiver", "start_code", 0)
        chip.start("receiver", "receive_packets")
        acc = []
        w.drive(chip, ["ui0"], tail_cycles=20000, poll=lambda: acc.extend(chip.drain("receiver", "rx_slots")))
        got = results(chip, "receiver", "rx_slots", acc)
    finally:
        chip.close()
    # slot numbers count from 1 (slot 0 is the START code)
    want = slots[first - 1:first - 1 + footprint]
    return got == want * 2, f"first {first} footprint {footprint}: got {[hex(x) for x in got]} want 2 x {[hex(x) for x in want]}"


# ------------------------------------------------------------------ SPI


def spi_case(rng, value, kind, target):
    """Mode 0, MSB first, into the spi_target (sck ui0, mosi ui1, cs_n ui2):
    write transfers (cmd < 0x80, then bytes). kind 'period' = SCK period
    value cycles (each phase value/2, jittered +-1 cycle at random);
    the target's declared minimum is 10."""
    period = value * T_PS
    w = Wave({"ui0": 0, "ui1": 0, "ui2": 1})
    t = 30 * T_PS
    want = []
    for _ in range(rng.randint(1, 3)):
        cmd = rng.randrange(0x80)
        data = [rng.randrange(256) for _ in range(rng.randint(1, 4))]
        want += [(cmd << 8) | b for b in data]
        w.at(t, "ui2", 0)
        t += period
        for byte in [cmd] + data:
            for i in range(7, -1, -1):
                w.at(t, "ui1", (byte >> i) & 1)
                t += period / 2 + rng.uniform(0, 0.9) * T_PS
                w.at(t, "ui0", 1)
                t += period / 2 + rng.uniform(0, 0.9) * T_PS
                w.at(t, "ui0", 0)
        t += period
        w.at(t, "ui2", 1)
        t += rng.randint(2, 50) * period
    chip = cosim.Chip("spi_target")
    try:
        chip.start("spi_target", "serve")
        acc = []
        w.drive(chip, ["ui0", "ui1", "ui2"], tail_cycles=200, poll=lambda: acc.extend(chip.drain("spi_target", "writes")))
        got = results(chip, "spi_target", "writes", acc)
    finally:
        chip.close()
    return got == want, f"period {value}: got {[hex(x) for x in got][:6]} want {[hex(x) for x in want][:6]}"


# ------------------------------------------------------------------ I2C


def i2c_case(rng, value, kind, target):
    """Register writes into our I2C target (i2c_pair, i2c_node#1: SDA uio0,
    SCL uio1, open drain) at 100 kbit/s. kind 'spike' = a spike of value
    ns on SCL in each SCL low and each SCL high phase (UM10204 Table 10:
    Fast-mode inputs suppress spikes up to 50 ns, t_SP)."""
    my = rng.randrange(0x08, 0x78)
    q = 2.5e6  # a quarter of 10 us
    sp = value * 1000
    w = Wave({"uio0": 1, "uio1": 1})
    t = 20e6
    want = []

    def spike(t0, lvl):
        if sp > 0:
            w.at(t0, "uio1", 1 - lvl)
            w.at(t0 + sp, "uio1", lvl)

    for _ in range(rng.randint(1, 2)):
        reg = rng.randrange(256)
        data = [rng.randrange(256) for _ in range(rng.randint(1, 3))]
        want += [(((reg + i) & 0xFF) << 8) | b for i, b in enumerate(data)]
        w.at(t, "uio0", 0)  # START
        t += 2 * q
        w.at(t, "uio1", 0)
        for byte in [my << 1, reg] + data:
            for bit in [(byte >> i) & 1 for i in range(7, -1, -1)] + [1]:  # 8 bits, then ACK (released)
                t += q
                w.at(t, "uio0", bit)
                spike(t + q / 2, 0)
                t += q
                w.at(t, "uio1", 1)
                spike(t + q / 2, 1)
                t += 2 * q
                w.at(t, "uio1", 0)
        t += q
        w.at(t, "uio0", 0)
        t += q
        w.at(t, "uio1", 1)  # STOP
        t += 2 * q
        w.at(t, "uio0", 1)
        t += 40e6
    chip = cosim.Chip("i2c_pair")
    try:
        chip.write("i2c_node#1", "my_addr", my)
        chip.start("i2c_node#1", "target")
        acc = []
        w.drive(chip, ["uio0", "uio1"], tail_cycles=600, idle={"uio0", "uio1"}, poll=lambda: acc.extend(chip.drain("i2c_node#1", "writes")))
        got = results(chip, "i2c_node#1", "writes", acc)
    finally:
        chip.close()
    return got == want, f"addr {my:#x} spike {value} ns: got {[hex(x) for x in got]} want {[hex(x) for x in want]}"


# ------------------------------------------------------------------ the sweeps

# protocol, impairment, case fn, values (increasing), the standard's
# requirement (for the table), the value the receiver must take
SWEEPS = [
    ("uart", "rate", uart_case, [0, 1, 2, 3, 3.5, 4, 4.5, 5, 6], "%",
     "no standard; a 16x-sampling 8E1 receiver takes about +-3.75 % (half a bit over 10.5 bits, less sampling)", 2.0),
    ("uart", "jitter", uart_case, [0, 10, 20, 24, 30, 40], "% of a bit",
     "no standard; a mid-bit sampler timed from the start edge takes up to +-25 % (two edges each off), less a sample", 20),
    ("ethernet", "jitter", eth_case, [0, 2, 4, 6, 8, 10, 12, 14, 16], "ns",
     "802.3 Clause 14 (10BASE-T): the receiver takes +-13.5 ns of edge jitter (as we read 14.3.1.3)", 13.5),
    ("ethernet", "ppm", eth_case, [0, 100, 500, 1000, 3000, 10000], "ppm",
     "802.3 14.3.1.2.1 / 7.3.1.2: +-0.01 % (100 ppm) per end, so 200 ppm between them", 200),
    ("dmx512", "rate", dmx_case, [0, 1, 2, 3, 4, 5], "%",
     "E1.11 Table 6: a slot bit 4 us -0/+... transmitted 3.92..4.08 us (+-2 %)", 2.0),
    ("dmx512", "mab", dmx_case, [12, 10, 9, 8.5, 8.1, 8, 6], "us (smaller is harder)",
     "E1.11 Table 6: receivers take MAB >= 8 us", 8),
    ("dmx512", "break", dmx_case, [176, 100, 88, 80], "us (smaller is harder)",
     "E1.11 Table 6: receivers take BREAK >= 88 us", 88),
    ("spi", "period", spi_case, [40, 20, 14, 12, 10, 8, 6], "cycles of SCK (smaller is harder)",
     "the target's declared ~min_period (spi.ml: 10 cycles)", 10),
    ("i2c", "spike", i2c_case, [0, 20, 33, 50, 70, 100], "ns",
     "UM10204 Table 10: Fast-mode inputs suppress spikes up to 50 ns (t_SP); Standard-mode: none required", 50),
]


def run_sweep(proto, kind, fn, values, n, seed, target):
    rows = []
    for v in values:
        ok = 0
        fails = []
        for k in range(n):
            rng = random.Random(hash((proto, kind, v, k, seed)) & 0xFFFFFFFF)
            try:
                good, info = fn(rng, v, kind, target)
            except NoRtl as ex:
                print(f"  {proto} {kind}: not on the RTL: {str(ex)[:300]}", flush=True)
                return [{"value": v, "pass": 0, "of": 0, "no_rtl": str(ex)[:300], "fail_examples": []}]
            except Exception as ex:  # a chip error is a failure
                good, info = False, f"raised {type(ex).__name__}: {str(ex)[:200]}"
            ok += good
            if not good:
                fails.append(info)
        rows.append({"value": v, "pass": ok, "of": n, "fail_examples": fails[:2]})
        print(f"  {proto} {kind} {v}: {ok}/{n}" + (f"  e.g. {fails[0][:160]}" if fails else ""), flush=True)
    return rows


def limit(rows, harder_is_smaller):
    """The furthest value (in sweep order) up to which every case passed."""
    best = None
    for r in rows:
        if r["pass"] == r["of"]:
            best = r["value"]
        else:
            break
    return best


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--target", default="interp")
    ap.add_argument("--only", default="")
    ap.add_argument("--n", type=int, default=8)
    ap.add_argument("--values", default="", help="instead of the sweep's own (with one --only), comma-separated")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--out", default=os.path.join(HERE, "out"))
    opts = ap.parse_args()
    cosim.ORACLE = cosim.EXES[opts.target]
    if opts.target == "rtl":
        os.environ.setdefault("E2E_MAX_CYCLES", "20000000")
    only = [s for s in opts.only.split(",") if s]
    out = []
    for proto, kind, fn, values, unit, std, need in SWEEPS:
        if only and not any(o in f"{proto}:{kind}" for o in only):
            continue
        if opts.values:
            values = [float(x) if "." in x else int(x) for x in opts.values.split(",")]
        print(f"[{opts.target}] {proto} {kind} ({unit})", flush=True)
        rows = run_sweep(proto, kind, fn, values, opts.n, opts.seed, opts.target)
        smaller = values[-1] < values[0]
        if rows and rows[0].get("no_rtl"):
            out.append({"protocol": proto, "impairment": kind, "unit": unit, "standard": std, "need": need,
                        "limit": None, "meets": False, "no_rtl": rows[0]["no_rtl"], "nominal_ok": False, "rows": []})
            continue
        lim = limit(rows, smaller)
        meets = lim is not None and ((lim <= need) if smaller else (lim >= need))
        out.append({"protocol": proto, "impairment": kind, "unit": unit, "standard": std, "need": need,
                    "limit": lim, "meets": meets, "nominal_ok": rows[0]["pass"] == rows[0]["of"], "rows": rows})
    d = os.path.join(opts.out, opts.target)
    os.makedirs(d, exist_ok=True)
    path = os.path.join(d, "sweep.json")
    prev = json.load(open(path)) if os.path.exists(path) and only else []
    keep = [p for p in prev if (p["protocol"], p["impairment"]) not in {(o["protocol"], o["impairment"]) for o in out}]
    json.dump(keep + out, open(path, "w"), indent=1)
    print("\n| protocol | impairment | tried | limit (all pass) | standard asks | meets |\n|---|---|---|---|---|---|")
    for o in keep + out:
        tried = " ".join(f"{r['value']}:{r['pass']}/{r['of']}" for r in o["rows"])
        print(f"| {o['protocol']} | {o['impairment']} ({o['unit']}) | {tried} | {o['limit']} | {o['standard']} | {'yes' if o['meets'] else 'NO'} |")


if __name__ == "__main__":
    main()
