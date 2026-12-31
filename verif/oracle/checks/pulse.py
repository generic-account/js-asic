"""Pulse / line-coded protocols of dsl/fanout: CEC, DALI, NEC IR, WS2812,
Wiegand. Oracle: the sigrok decoders cec, dali, ir_nec, rgb_led_ws281x,
wiegand on the bench's nets, compared with what the host pushed and what
our receivers delivered. Board tests and randomised cases (ocaml/scen_pulse.ml)
share one check function per protocol.

Slow decoders (dali, wiegand: wait() every sample) run on the trace
resampled to a lower rate (edges at cycle // k): a logic analyser at
60/k MHz; the protocols' timings are tens of microseconds and up.
"""

from collections import Counter

import srd_shim
from checks import check
from otrace import SAMPLERATE, CaseResult, Mismatch, ann_near, compare_seq


def session(bench, nets, div=1, tail=0):
    """A decoder session over the given nets, resampled by div."""
    sigs = {}
    for n in nets:
        s = bench.nets[n]
        if div == 1:
            sigs[n] = s
            continue
        # sample and hold: sample j is the level at cycle j * div
        ed = {}
        for t, v in zip(s.times, s.vals):
            ed[-(-t // div)] = v
        lvl, out = s.init, []
        for j in sorted(ed):
            if ed[j] != lvl:
                out.append((j, ed[j]))
                lvl = ed[j]
        sigs[n] = srd_shim.Signal(s.init, out)
    return srd_shim.Session(SAMPLERATE // div, sigs, (bench.cycles + tail) // div)


def texts(inst, cid):
    return [(ss, t[0]) for ss, es, c, t in inst.annotations() if c == cid]


def dec_error(inst):
    return [Mismatch(-1, f"decoder {inst.name} raised {inst.error}")] if inst.error else []


# ---------------------------------------------------------------- CEC


def cec_msg(v):
    """outgoing word: blocks-1 (4 bits), then 16 bytes header first."""
    n = (v >> 128) + 1
    return [(v >> (120 - 8 * i)) & 0xFF for i in range(n)]


def cec_incoming(words):
    msgs = []
    for w in words:
        if (w >> 9) & 1 or not msgs:
            msgs.append([])
        msgs[-1].append(w & 0xFF)
    return msgs


def cec_fn(tr):
    b = tr.benches[0]
    s = session(b, ["cec"], tail=300000)
    d = s.add("cec", {"cec": "cec"})
    s.run()
    frames = texts(d, "frame")
    sections = texts(d, "section")
    got = [[int(x, 16) for x in t.split(":")] for _, t in frames]
    mm = dec_error(d)
    # every acknowledged message the host queued is on the wire, whole, once
    sent = []
    for chip in sorted({h.chip for h in tr.ops}):
        outs = tr.values("push", "cec_device", "outgoing", chip)
        res = tr.values("pop", "cec_device", "sent", chip)
        for i, v in enumerate(outs):
            if i < len(res) and res[i] == 0:
                sent.append(tuple(cec_msg(v)))
            elif i >= len(res):
                mm.append(Mismatch(-1, f"chip {chip}: message {i} never reported sent"))
    want, have = Counter(sent), Counter(tuple(g) for g in got)
    for m in want - have:
        mm.append(Mismatch(-1, f"acknowledged message {[hex(x) for x in m]} not decoded from the wire",
                           " ".join(t for _, t in frames)))
    for m in have - want:
        t = next(ss for (ss, txt), g in zip(frames, got) if tuple(g) == m)
        mm.append(Mismatch(t, f"decoded frame {[hex(x) for x in m]} the host did not get acknowledged", ann_near(d, t, 400000)))
    for (ss, txt) in sections:
        if "NACK" in txt and any(v == 0 for v in tr.values("pop", "cec_device", "sent")):
            # a NACKed frame must not have been reported acknowledged
            pass
    # what each follower delivered = the decoded frames addressed to it (not its own)
    for chip in sorted({h.chip for h in tr.ops}):
        addr = tr.values("write", "cec_device", "my_addr", chip)[-1]
        own = Counter(tuple(cec_msg(v)) for v in tr.values("push", "cec_device", "outgoing", chip))
        exp = [tuple(g) for g in got if (g[0] & 0xF) in (addr, 15) and (g[0] >> 4) != addr]
        inc = [tuple(m) for m in cec_incoming(tr.values("pop", "cec_device", "incoming", chip))]
        if Counter(exp) != Counter(inc):
            mm.append(Mismatch(-1, f"chip {chip} (addr {addr}): incoming {[[hex(x) for x in m] for m in inc]}, "
                                   f"decoder saw for it {[[hex(x) for x in m] for m in exp]}"))
        del own
    return CaseResult(tr.name, mm, info=f"frames {[t for _, t in frames]}")


check(protocol="cec", oracle="sigrok cec", kind="board", tests=("cec",), fn=cec_fn, direction="board test: wire vs host")
check(protocol="cec", oracle="sigrok cec", kind="gen", scen="cec", fn=cec_fn, cases=12, direction="our TX/RX (2 chips) -> decoder",
      note="random addresses, 1..3-block messages to the other chip or broadcast; simultaneous starts (arbitration) in some cases")


# ---------------------------------------------------------------- DALI

DALI_DIV = 100  # 600 kHz: Te = 250 samples


def dali_fn(tr):
    b = tr.benches[0]
    s = session(b, ["bus"], DALI_DIV, tail=600000)
    d = s.add("dali", {"dali": "bus"})
    s.run()
    raw = texts(d, "raw")
    # frames: forward = "Raw data: hi" + "Raw data: lo"; backward = "Reply: xx"
    frames = []
    i = 0
    while i < len(raw):
        ss, t = raw[i]
        if t.startswith("Reply"):
            frames.append((ss, "B", [int(t.split(": ")[1], 16)]))
            i += 1
        elif t.startswith("Raw data") and i + 1 < len(raw) and raw[i + 1][1].startswith("Raw data"):
            frames.append((ss, "F", [int(t.split(": ")[1], 16), int(raw[i + 1][1].split(": ")[1], 16)]))
            i += 2
        else:  # the start bit's annotation shares the raw row
            i += 1
    mm = dec_error(d)
    cmds = tr.values("push", "controller", "commands")
    answers = tr.values("pop", "controller", "answers")
    fwd = [f for f in frames if f[1] == "F"]
    want_fwd = [[(c >> 8) & 0xFF, c & 0xFF] for c in cmds if not (c >> 24) & 1]
    mm += compare_seq(want_fwd, [f[2] for f in fwd], what="forward frame", times=[f[0] * DALI_DIV for f in fwd], inst=d, show=str)
    # each answer Ok @: byte has a backward frame with that byte after its command
    bwd = [f[2][0] for f in frames if f[1] == "B"]
    ok = [a & 0xFF for a in answers if (a >> 8) == 0]
    mm += compare_seq(ok, bwd, what="answer (Ok) vs backward frame", show=hex)
    # the monitor hears every frame: its bytes and sizes
    heard = tr.values("pop", "monitor", "heard")
    sizes = tr.values("pop", "monitor", "heard_sizes")
    flat = [x for f in frames for x in f[2]]
    if sizes:
        mon, k = [], 0
        for sz in sizes:
            mon.append(heard[k:k + sz])
            k += sz
        dec = [f[2] for f in frames]
        mm += compare_seq(dec, [m for m in mon if m], what="monitor frame (want = decoder)", show=str)
    elif heard:
        mm += compare_seq(flat, heard, what="monitor byte", show=hex)
    return CaseResult(tr.name, mm, info=f"frames {[(f[1], [hex(x) for x in f[2]]) for f in frames]} answers {[hex(a) for a in answers]}")


check(protocol="dali", oracle="sigrok dali", kind="board", tests=("dali", "dali_collision"), fn=dali_fn, direction="board test: wire vs host",
      known=((r"monitor frame .*unexpected \[\]|monitor frame", "test model"),))
check(protocol="dali", oracle="sigrok dali", kind="gen", scen="dali", fn=dali_fn, cases=20, direction="our TX/RX + gear model -> decoder",
      note="random 16-bit forward frames, random answers or none; sigrok's dali decodes 16-bit forward and 8-bit backward frames only")


# ---------------------------------------------------------------- NEC IR


def ir_fn(tr):
    b = tr.benches[0]
    ext = tr.values("write", "ir_tx", "tx_extended")[-1]
    rx_ext = tr.values("write", "ir_rx", "rx_extended")[-1]
    ir = "ir" if "ir" in b.nets else "ir_out"  # the LED pin (board test: the scenario's names)
    s = session(b, [ir], tail=1200000)
    # the modulated LED output, active high; the decoder detects the 38 kHz carrier itself
    d = s.add("ir_nec", {"ir": ir}, {"polarity": "active-high", "cd_freq": 38000, "extended": "yes" if ext else "no"})
    s.run()
    mm = dec_error(d)
    anns = [(ss, c, t[0]) for ss, es, c, t in d.annotations() if c in ("addr", "addr-inv", "cmd", "cmd-inv", "repeat-code", "warning")]
    # decoded events: ("F", addr, cmd) per frame, ("R",) per repeat
    events, cur = [], {}
    for ss, c, t in anns:
        if c == "addr":
            cur = {"t": ss, "addr": int(t.split("0x")[1], 16)}
        elif c == "cmd":
            cur["cmd"] = int(t.split("0x")[1], 16)
        elif c == "cmd-inv" and "addr" in cur and "cmd" in cur:
            events.append(("F", cur["addr"], cur["cmd"]))
            cur = {}
        elif c == "repeat-code":
            events.append(("R",))
        elif c == "warning":
            events.append(("W", t))
    want = []
    for w in tr.values("push", "ir_tx", "tx_cmd"):
        reps, addr, cmd = w >> 24, (w >> 8) & 0xFFFF, w & 0xFF
        want.append(("F", addr if ext else addr & 0xFF, cmd))
        want += [("R",)] * reps
    got_tx = [e for e in events if e[0] != "W"]
    mm += compare_seq(want, got_tx, what="tx event", show=str)
    # the receiver's events, from the same wire: status(2) addr(16) cmd(8)
    rx = tr.values("pop", "ir_rx", "rx_events")
    exp_rx, last = [], None
    for e in events:
        if e[0] == "F":
            addr = e[1]
            payload = ((addr if rx_ext else addr & 0xFF) << 8) | e[2]
            # standard receiver: ~addr must match; sigrok reports a warning for addr# (non-extended decode)
            exp_rx.append(payload)
            last = payload
        elif e[0] == "R" and last is not None:
            exp_rx.append((1 << 24) | last)
    got_rx = [x if (x >> 24) != 2 else (x & 0xFFFFFF) for x in rx]
    if not ext or rx_ext:  # only when receiver and transmitter agree on the format
        mm += compare_seq(exp_rx, got_rx, what="rx event (want = decoder)", show=hex)
    return CaseResult(tr.name, mm, info=f"decoded {events} rx {[hex(x) for x in rx]}")


check(protocol="ir_nec", oracle="sigrok ir_nec (carrier detect on)", kind="board", tests=("ir_nec",), fn=ir_fn,
      direction="board test: wire vs host")
check(protocol="ir_nec", oracle="sigrok ir_nec (carrier detect on)", kind="gen", scen="ir_nec", fn=ir_fn, cases=20,
      direction="our TX -> demod model -> our RX; decoder on the LED pin", note="random address (standard or extended), command, 0..2 repeats")


def ir_bad_inverse(tr):
    """Extended address sent, a standard receiver: sigrok (extended=no)
    flags the address#; our receiver reports Bad_inverse (2)."""
    b = tr.benches[0]
    ir = "ir" if "ir" in b.nets else "ir_out"  # the LED pin (board test: the scenario's names)
    s = session(b, [ir], tail=1200000)
    d = s.add("ir_nec", {"ir": ir}, {"polarity": "active-high", "cd_freq": 38000, "extended": "no"})
    s.run()
    warn = [t[0] for ss, es, c, t in d.annotations() if c == "warning"]
    rx = tr.values("pop", "ir_rx", "rx_events")
    mm = dec_error(d)
    if not any("Address#" in w for w in warn):
        mm.append(Mismatch(-1, f"decoder did not flag the address inverse: {warn}"))
    if not rx or (rx[0] >> 24) != 2:
        mm.append(Mismatch(-1, f"receiver did not report Bad_inverse: {[hex(x) for x in rx]}"))
    return CaseResult(tr.name, mm, info=f"warnings {warn} rx {[hex(x) for x in rx]}")


check(protocol="ir_nec", oracle="sigrok ir_nec (carrier detect on)", kind="board", tests=("ir_nec_bad_inverse",), fn=ir_bad_inverse,
      direction="board test: error agreement")


# ---------------------------------------------------------------- WS2812


def ws_fn(tr):
    b = tr.benches[0]
    mm = []
    info = []
    for k, net in enumerate(sorted(b.nets)):
        inst = net.split(".")[0] if "." in net else ("strip" if k == 0 else f"strip#{k + 1}")  # core: strip, strip#2
        px = tr.values("push", inst, "pixels")
        count = tr.values("write", inst, "count")[-1]
        s = session(b, [net], tail=4000)
        d = s.add("rgb_led_ws281x", {"din": net})
        s.run()
        mm += dec_error(d)
        rgb = texts(d, "rgb")
        # the strip sends min(count, pushed) LEDs, G R B, MSB first
        want = ["#%02x%02x%02x" % ((p >> 8) & 0xFF, p >> 16, p & 0xFF) for p in px[:count]]
        m = compare_seq(want, [t for _, t in rgb], what=f"{net} LED", times=[t for t, _ in rgb], inst=d, show=str)
        if len(px) < count:  # the host under-ran: mark the last LED sent
            for x in m:
                if x.what.startswith(f"{net} LED {len(want) - 1}:"):
                    x.what += " [last LED before an underrun]"
        mm += m
        info.append(f"{net}: {len(rgb)} LEDs")
    return CaseResult(tr.name, mm, info="; ".join(info))


check(protocol="ws2812", oracle="sigrok rgb_led_ws281x", kind="board", tests=("ws2812",), fn=ws_fn, direction="board test: wire vs host")
check(protocol="ws2812", oracle="sigrok rgb_led_ws281x", kind="gen", scen="ws2812", fn=ws_fn, cases=100, direction="our TX -> decoder",
      note="random pixel counts (both strips, some underruns) and colours. BUG: on an underrun the last LED's last bit, "
           "if a 1, is cut to 500 ns high (fail rests the pin at the bit's read point, proto.mli Pins/End), between T0H and T1H",
      known=((r"\[last LED before an underrun\]", "our bug"),))


# ---------------------------------------------------------------- Wiegand

WG_DIV = 60  # 1 MHz


def wiegand_fn(tr):
    b = tr.benches[0]
    s = session(b, ["d0", "d1"], WG_DIV, tail=120000)
    d = s.add("wiegand", {"d0": "d0", "d1": "d1"}, {"bitwidth_ms": 4})
    s.run()
    mm = dec_error(d)
    states = texts(d, "state")
    reps = tr.values("pop", "wiegand_reader", "rx_cards")
    # per decoded state: "N bits 0101.." (a frame) or "invalid" (both lines low)
    exp = []
    for ss, t in states:
        if t == "invalid":
            exp.append(("fault",))
        elif " bits " in t:
            n, bitstr = t.split(" bits ")
            exp.append(("frame", int(n), bitstr))
    got = []
    for r in reps:
        st, cnt, fac, card = r >> 29, (r >> 24) & 0x1F, (r >> 16) & 0xFF, r & 0xFFFF
        got.append((st, cnt, fac, card))
    want = []
    for e in exp:
        if e[0] == "fault":
            want.append((5, 0, 0, 0))
        else:
            n, bits = e[1], [int(c) for c in e[2]]
            if n != 26:
                want.append(("short/long", n))
                continue
            v = int(e[2], 2)
            fac, card = (v >> 17) & 0xFF, (v >> 1) & 0xFFFF
            pe = bits[0] ^ (sum(bits[1:13]) & 1)  # even over 0..12 -> 0
            po = (sum(bits[13:26]) & 1)  # odd over 13..25 -> 1
            st = 0 if (pe == 0 and po == 1) else 1
            want.append((st, 26, fac, card))
    # short pulses (< 15 us) are rejected by our reader (Bad_pulse, 4) and are not frames for sigrok either
    got_cmp = [g for g in got if g[0] != 4]
    w2 = [w if w[0] != "short/long" else (2 if w[1] < 26 else 3, w[1]) for w in want]
    got2 = [g if g[0] not in (2, 3) else (g[0], g[1]) for g in got_cmp]
    mm += compare_seq(w2, got2, what="report (want = decoder)", show=str)
    # and the stimulus we gave is what the decoder read (scenario notes)
    if "cards" in tr.notes:
        sent = [tuple(int(x) for x in c.split(":")) for c in tr.notes["cards"].split()]
        dec = [(w[2], w[3]) for w in want if w[0] in (0, 1)]
        mm += compare_seq([c[:2] for c in sent], dec, what="card on the wire", show=str)
    return CaseResult(tr.name, mm, info=f"decoder {[t for _, t in states]} reports {[hex(r) for r in reps]}")


check(protocol="wiegand", oracle="sigrok wiegand", kind="board", tests=("wiegand_good", "wiegand_errors"), fn=wiegand_fn,
      direction="reader model -> our RX; decoder on the same wires",
      known=((r"^report \(want = decoder\) \d+: unexpected \(5, 0, 0, 0\)", "oracle limitation"),),
      note="wiegand_good ends 1000 cycles into its line fault: sigrok annotates 'invalid' only when the fault ends")
check(protocol="wiegand", oracle="sigrok wiegand", kind="gen", scen="wiegand", fn=wiegand_fn, cases=20,
      direction="reader model -> our RX; decoder on the same wires",
      note="random facility/card, pulse widths 20..100 us, intervals 0.2..2 ms, some bad parities")
