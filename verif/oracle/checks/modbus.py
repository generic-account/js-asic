"""Modbus RTU master (dsl/fanout/modbus.ml: tx = uo0, de = uo1, rx = ui0).

Oracle: sigrok `uart` on both wires with `modbus` stacked on it
(scchannel = RX, the slave's reply; cschannel = TX, our request). Request
side: the bytes on tx are the host's request plus a CRC that sigrok's
modbus decoder finds correct, framed 8E1 or 8N2. Reply side (randomised
cases, a slave model in ocaml/scen_modbus.ml with injected faults): what
the host popped and the transaction's outcome must agree with what sigrok
reads on rx (bytes, parity errors, CRC verdict) and with the fault.
"""

from checks import check
from otrace import CaseResult, Mismatch, SAMPLERATE, compare_seq

ERRORS = ["Bad_length", "Bus_busy", "No_response", "Frame_error", "Parity_error", "Crc_error", "Too_short", "Too_long",
          "Wrong_function", "Exception_response", "Underrun"]


def decode(b, div, parity, tx="tx", rx="rx"):
    s = b.session(tail=40 * div)
    u = s.add("uart", {"tx": tx, "rx": rx}, {"baudrate": SAMPLERATE / div, "parity": "even" if parity else "none",
                                            "stop_bits": 1.0 if parity else 2.0})
    m = s.add("modbus", {}, {"scchannel": "RX", "cschannel": "TX"}, stack_on=u)
    s.run()
    data = {0: [], 1: []}
    perr = {0: 0, 1: 0}
    for ss, es, (ptype, rxtx, pdata) in u.python:
        if ptype == "DATA":
            data[rxtx].append((ss, pdata[0]))
        elif ptype == "PARITY ERROR":
            perr[rxtx] += 1
    anns = {k: [(ss, t[0]) for ss, es, cid, t in m.annotations() if cid.startswith(k)] for k in ("cs-", "sc-")}
    return data, perr, anns, u, m


def request_side(tr, b, chip, mm):
    m = "master"
    div = tr.values("write", m, "baud_divisor", chip)[-1]
    parity = not tr.values("write", m, "no_parity", chip)[-1]
    data, perr, anns, u, mod = decode(b, div, parity)
    pushed = tr.values("push", m, "request", chip)
    lengths = [h for h in tr.host(None, m, None, chip) if h.op in ("write", "start") and h.port in ("length", "transact")]
    # requests in order: each start takes `length` pushed bytes
    reqs, n, i = [], None, 0
    for h in lengths:
        if h.op == "write":
            n = h.value
        else:
            reqs.append(pushed[i:i + n])
            i += n
    want = [x for r in reqs for x in r]
    got = [v for _, v in data[1]]
    # drop the 2 CRC bytes after each frame (sigrok judges them)
    k, body = 0, []
    for r in reqs:
        body += got[k:k + len(r)]
        k += len(r) + 2
    mm += compare_seq(want, body, what="request byte", times=[t for t, _ in data[1]], inst=u)
    if len(got) != k:
        mm.append(Mismatch(-1, f"tx carried {len(got)} bytes, expected {k} (requests + CRCs)"))
    crc_ok = [t for t, a in anns["cs-"] if a == "CRC correct"]
    errs = [(t, a) for t, a in anns["cs-"] if "CRC should be" in a or "error" in a.lower()]
    if len(crc_ok) != len(reqs):
        mm.append(Mismatch(-1, f"sigrok modbus found {len(crc_ok)} correct request CRCs, expected {len(reqs)}: {errs[:3]}"))
    if perr[1]:
        mm.append(Mismatch(-1, f"sigrok uart: {perr[1]} parity error(s) on our tx"))
    if u.error or mod.error:
        mm.append(Mismatch(-1, f"decoder error: {u.error or mod.error}"))
    return data, perr, anns


def board(tr):
    mm = []
    for b in tr.benches:
        chip = b.chips[0]
        if not tr.host("start", "master", "transact", chip):
            continue
        request_side(tr, b, chip, mm)
    return CaseResult(tr.name, mm)


check(protocol="modbus", oracle="sigrok uart + modbus", kind="board", tests=("modbus", "modbus_errors", "modbus_start_bits"),
      fn=board, direction="board tests: our request on tx")


def expected_status(inject):
    return {"none": "done", "other_first": "done", "broadcast": "done", "crc": f"failed {ERRORS.index('Crc_error')}",
            "parity": f"failed {ERRORS.index('Parity_error')}", "exception": f"failed {ERRORS.index('Exception_response')}",
            "wrong_fn": f"failed {ERRORS.index('Wrong_function')}", "no_reply": f"failed {ERRORS.index('No_response')}",
            "gap": "failed"}[inject]


def gen(tr):
    mm = []
    b = tr.benches[0]
    chip = b.chips[0]
    data, perr, anns = request_side(tr, b, chip, mm)
    inject = tr.notes["inject"]
    st = tr.notes.get("status", "?")
    slave = [int(x) for x in tr.notes["slave_bytes"].split()] if tr.notes["slave_bytes"] else []
    rx = [v for _, v in data[0]]
    # the oracle reads the slave's wire as the model meant it
    if rx != slave:
        mm.append(Mismatch(-1, f"sigrok read {len(rx)} reply bytes, model sent {len(slave)} (decode of rx differs)"))
    want = expected_status(inject)
    if not (st == want or (want == "failed" and st.startswith("failed"))):
        mm.append(Mismatch(-1, f"inject {inject}: status {st}, expected {want}"))
    popped = tr.values("pop", "master", "reply", chip)
    sc_crc = [a for _, a in anns["sc-"] if a == "CRC correct"]
    if st == "done" and inject in ("none", "other_first"):
        ours = slave[-len(popped):] if popped else []
        frame = slave[len(slave) - len(popped):] if inject == "other_first" else slave
        if popped != frame:
            mm.append(Mismatch(-1, f"host popped {[hex(x) for x in popped]}, the reply on rx was {[hex(x) for x in frame]}"))
        if not sc_crc:
            mm.append(Mismatch(-1, "status done but sigrok found no reply with a correct CRC"))
    if inject == "parity" and not perr[0]:
        mm.append(Mismatch(-1, "parity injected but sigrok saw no parity error on rx"))
    if inject == "crc" and sc_crc and len(sc_crc) >= 1 and inject != "other_first":
        mm.append(Mismatch(-1, "CRC fault injected but sigrok finds the reply CRC correct"))
    return CaseResult(tr.name, mm, info=f"inject={inject} status={st} bit={tr.notes['bit']} parity={tr.notes['parity']}")


check(protocol="modbus", oracle="sigrok uart + modbus", kind="gen", scen="modbus", fn=gen, cases=60,
      direction="our master <-> slave model (faults), decoded",
      note="functions 1-6/15/16, 6 baud rates, 8E1/8N2; faults: bad CRC, parity, gap, exception, wrong function, another slave first, no reply, broadcast")
