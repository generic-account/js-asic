"""DMX512-A (dsl/fanout/dmx512.ml): transmitter (uo0) looped to the
receiver (ui0) on net `dmx`.

Oracle: sigrok `dmx512` (BREAK, MAB, START code, slots; it warns about
short BREAKs/MABs and errors on bad frames). The packets it reads must be
the host's (tx_lengths, tx_slots), with no warning or error; the receiver's
rx_slots must be the footprint's slots of the START-code-0 packets the
decoder read, and rx_status one word per packet (E1.11 8.5: other START
codes reported at once, code-0 packets at the next BREAK).
"""

from checks import check
from otrace import CaseResult, Mismatch, compare_seq

OTHER_CODE = 4  # type status = Packet | Framing_error | Short_mab | No_data | Other_code


def decoded_packets(b):
    s = b.session(tail=2000)
    # dmx512 is stacked on uart: 250 kbit/s, 8 bits, no parity, 2 stop bits
    u = s.add("uart", {"rx": "dmx"}, {"baudrate": 250000, "parity": "none", "stop_bits": 2.0})
    d = s.add("dmx512", {}, {}, stack_on=u)
    s.run()
    if u.error and not d.error:
        d.error = "uart: " + u.error
    packets, bad = [], []
    for ss, es, cid, texts in d.annotations():
        if cid == "startcode":
            packets.append((ss, int(texts[-1]), []))
        elif cid == "databyte" and packets:
            packets[-1][2].append(int(texts[-1]))
        elif cid in ("warning", "error"):
            bad.append((ss, texts[0]))
    return packets, bad, d


def run(tr):
    b = tr.benches[0]
    lengths = tr.values("push", "transmitter", "tx_lengths")
    slots = tr.values("push", "transmitter", "tx_slots")
    want, i = [], 0
    for n in lengths:
        want.append((slots[i], slots[i + 1:i + 1 + n]))
        i += n + 1
    packets, bad, d = decoded_packets(b)
    got = [(c, v) for _, c, v in packets]
    mm = compare_seq(want, got, what="packet (START code, slots)", times=[t for t, _, _ in packets], inst=d, show=str)
    for t, w in bad:
        mm.append(Mismatch(t, f"decoder: {w}"))
    if d.error:
        mm.append(Mismatch(-1, f"decoder error: {d.error}"))
    first = tr.values("write", "receiver", "first_slot")[-1]
    fp = tr.values("write", "receiver", "footprint")[-1]
    rx = tr.values("pop", "receiver", "rx_slots")
    want_rx = [x for c, v in got if c == 0 for x in v[first - 1:first - 1 + fp]]
    mm += compare_seq(want_rx, rx, what="receiver slot (want = decoder)")
    st = tr.values("pop", "receiver", "rx_status")
    want_st = []
    for k, (c, v) in enumerate(got):
        if c != 0:
            want_st.append((OTHER_CODE << 12) | c)
        elif k < len(got) - 1:
            want_st.append(len(v))
    mm += compare_seq(want_st, st, what="receiver status (want = decoder)")
    return CaseResult(tr.name, mm, info=f"{len(got)} packets, first_slot {first} footprint {fp}")


check(protocol="dmx512", oracle="sigrok dmx512", kind="board", tests=("dmx512",), fn=run, direction="board test: loopback, wire vs hosts")
check(protocol="dmx512", oracle="sigrok dmx512", kind="gen", scen="dmx512", fn=run, cases=40, direction="our TX -> decoder and our RX",
      note="1..3 packets of 0..40 slots, START code 0 or random, BREAK +0..50 us, MAB +0..10 us, random footprint")
