"""USB 1.1 low speed device (dsl/fanout/usb_ls.ml: D+ uio0, D- uio1).

Oracle: sigrok `usb_signalling` (low-speed) with `usb_packet` stacked, on
the bus the host model and our device share (the chip is stepped without
a bench; the tap records its pins). Checked: every packet decodes with a
good SYNC, PID, CRC5/CRC16 and EOP; the packet sequence is the
transaction sequence (SETUP DATA0 ACK, IN DATA1 ACK, IN DATA0 ACK | NAK);
our DATA payloads are what the host queued (ep0_in, ep1_in), and the
out_bytes our device delivered are the host's DATA0 bytes and CRC16.
"""

from checks import check
from otrace import CaseResult, Mismatch, ann_near


def in_bytes(word):
    n = word >> 64
    return [(word >> (8 * i)) & 0xFF for i in range(n)]


def decode(b):
    s = b.session(tail=200)
    sig = s.add("usb_signalling", {"dp": b.net_for("uio0"), "dm": b.net_for("uio1")}, {"signalling": "low-speed"})
    pk = s.add("usb_packet", {}, {"signalling": "low-speed"}, stack_on=sig)
    s.run()
    packets, errors = [], []
    for ss, es, (ptype, pdata) in pk.python:
        if ptype == "PACKET":
            cat, name, info = pdata
            packets.append((ss, name, info))
        elif "ERROR" in ptype:
            errors.append((ss, ptype))
    for ss, es, cid, texts in pk.annotations():
        if "invalid" in texts[0].lower() or "error" in cid:
            errors.append((ss, texts[0]))
    for ss, es, cid, texts in sig.annotations():
        if cid in ("error",) or "error" in texts[0].lower():
            errors.append((ss, texts[0]))
    return packets, errors, pk, sig


def run(tr):
    mm = []
    b = tr.benches[-1]
    packets, errors, pk, sig = decode(b)
    for t, e in errors:
        mm.append(Mismatch(t, f"decoder: {e}", ann_near(pk, t)))
    for inst in (sig, pk):
        if inst.error:
            mm.append(Mismatch(-1, f"decoder error ({inst.name}): {inst.error}"))
    ep0 = [in_bytes(v) for v in tr.values("push", "usb_device", "ep0_in")]
    ep1 = [in_bytes(v) for v in tr.values("push", "usb_device", "ep1_in")]
    names = [n for _, n, _ in packets]
    want = ["SETUP", "DATA0", "ACK", "IN", "DATA1", "ACK", "IN"] + (["DATA0", "ACK"] if ep1 else ["NAK"])
    if names != want:
        mm.append(Mismatch(packets[0][0] if packets else -1, f"packets {names}, expected {want}"))
    else:
        setup = packets[1][2][2]
        if packets[0][2][2:4] != [0, 0]:
            mm.append(Mismatch(packets[0][0], f"SETUP token addr/ep {packets[0][2][2:4]}"))
        got0 = packets[4][2][2]
        if got0 != ep0[0]:
            mm.append(Mismatch(packets[4][0], f"EP0 IN data {[hex(x) for x in got0]}, host queued {[hex(x) for x in ep0[0]]}"))
        if ep1 and packets[7][2][2] != ep1[0]:
            mm.append(Mismatch(packets[7][0], f"EP1 IN data {[hex(x) for x in packets[7][2][2]]}, host queued {[hex(x) for x in ep1[0]]}"))
        crc = packets[1][2][3]
        out = tr.values("pop", "usb_device", "out_bytes")
        want_out = list(setup) + [crc & 0xFF, crc >> 8]
        if out != want_out:
            mm.append(Mismatch(packets[1][0], f"out_bytes {[hex(x) for x in out]}, SETUP data + CRC16 on the bus {[hex(x) for x in want_out]}"))
    if tr.notes.get("conflicts", "0") != "0":
        mm.append(Mismatch(-1, f"{tr.notes['conflicts']} bus conflicts (host and device driving at once)"))
    return CaseResult(tr.name, mm, info=f"packets {names}")


check(protocol="usb_ls", oracle="sigrok usb_signalling + usb_packet", kind="board", tests=("usb_ls",), fn=run,
      direction="board test: bus vs hosts")
check(protocol="usb_ls", oracle="sigrok usb_signalling + usb_packet", kind="gen", scen="usb_ls", fn=run, cases=40,
      direction="host model <-> our device, decoded", note="random SETUP data, EP0 IN 0..8 bytes, EP1 IN 0..8 bytes or empty (NAK)")
