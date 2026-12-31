"""UART (dsl/examples/uart.ml: 8E1, LSB first, 60 MHz / baud_divisor).

Oracles: sigrok `uart` on every UART wire (what our transmitter sent, and
what our receiver should have delivered), and cocotbext-uart's UartSource
driving our receiver (reverse_uart, in cosim_uart.py).
"""

import otrace
from checks import check
from otrace import CaseResult, Mismatch, compare_seq


def decode(bench, net, div, parity="even", tail=None):
    """sigrok uart on `net` at 60 MHz/div: [(ss, receiver word)] where the
    word is what our receiver reports: the byte, 0x101 for a parity error,
    0x102 for a framing (stop bit) error."""
    s = bench.session(tail=tail if tail is not None else 14 * div)
    d = s.add("uart", {"rx": net}, {"baudrate": otrace.SAMPLERATE / div, "parity": parity, "data_bits": 8, "stop_bits": 1.0})
    s.run()
    frames, perr, serr = [], set(), set()
    start = None
    for ss, es, (ptype, _rxtx, pdata) in d.python:
        if ptype == "STARTBIT":
            start = ss
        elif ptype == "PARITY ERROR":
            perr.add(start)
        elif ptype == "INVALID STOPBIT":
            serr.add(start)
        elif ptype == "FRAME":
            v, _valid = pdata
            # FRAME's ss is the start bit's beginning; the STARTBIT packet's is half a bit later
            key = start
            if key in serr:
                w = 0x102
            elif key in perr:
                w = 0x101
            else:
                w = v
            frames.append((ss, w))
        elif ptype == "INVALID STARTBIT":
            pass
    return frames, d


def divisor(tr, chip, inst):
    w = tr.values("write", inst, "baud_divisor", chip)
    return max(16, w[-1]) if w else None


def wire_vs(tr, bench, net, div, want, what, inst_name="decoder"):
    frames, d = decode(bench, net, div)
    got = [w for _, w in frames]
    mm = compare_seq(want, got, what=what, times=[t for t, _ in frames], inst=d)
    if d.error:
        mm.append(Mismatch(-1, f"decoder error: {d.error}"))
    return mm, frames


# ------------------------------------------------------------ randomised TX


def gen_tx(tr):
    b = tr.benches[0]
    div = tr.note("baud_divisor", int)
    sent = tr.values("push", "transmitter", "tx_data")
    mm, _ = wire_vs(tr, b, "tx", max(16, div), sent, "char")
    return CaseResult(tr.name, mm, info=f"div={div} n={len(sent)}")


check(protocol="uart", oracle="sigrok uart", kind="gen", scen="uart_tx", fn=gen_tx, cases=200,
      direction="our TX -> decoder", note="random bytes, divisor 16..2000, random idle gaps")


# ------------------------------------------------------------ reverse (cocotbext-uart)


def reverse(testcase):
    def fn(n, seed, workdir):
        import cosim
        return cosim.run_cocotb("top_uart.v", "rev_uart", testcase, workdir, {"ORACLE_N": n, "ORACLE_SEED": seed})
    fn.testcase = testcase
    return fn


check(protocol="uart", oracle="cocotbext-uart UartSource", kind="reverse", fn=reverse("uart_source_to_rx"), cases=40,
      direction="model TX -> our RX",
      note="10-bit words carry the parity bit (UartSource has none); +-2.5% baud error, 1/1.5/2 stop bits, gaps, injected parity and framing errors")
check(protocol="uart", oracle="cocotbext-uart UartSink", kind="reverse", fn=reverse("tx_to_uart_sink"), cases=20,
      direction="our TX -> model RX", note="9-bit words (byte + parity); the sink does not check stop bits")


# ------------------------------------------------------------ board tests


def board(tr):
    """Every UART net of the test: decode it with the transmitter's
    divisor and compare with (a) the bytes the host pushed into that
    transmitter, (b) the words the host popped from receivers on that net."""
    mm = []
    info = []
    for b in tr.benches:
        for net, pins in b.pins.items():
            for chip, pin in pins:
                gid = b.chips[chip]
                if pin == "uo0" and tr.host("push", "transmitter", "tx_data", gid):
                    div = divisor(tr, gid, "transmitter")
                    m, _ = wire_vs(tr, b, net, div, tr.values("push", "transmitter", "tx_data", gid), f"{net}: tx char")
                    mm += m
                    info.append(f"{net} tx div {div}")
                if pin == "ui0" and tr.host("start", "receiver", "receive_bytes", gid):
                    div = divisor(tr, gid, "receiver")
                    frames, d = decode(b, net, div)
                    popped = tr.values("pop", "receiver", "rx_data", gid)
                    # the receiver delivers what it saw before the run ended
                    got = [w for _, w in frames]
                    mm += compare_seq(got, popped, what=f"{net}: receiver word (want = decoder)",
                                      times=[t for t, _ in frames], inst=d)
                    info.append(f"{net} rx div {div}")
    return CaseResult(tr.name, mm, info="; ".join(info))


check(protocol="uart", oracle="sigrok uart", kind="board", tests=("uart", "uart_duplex", "uart_proxy"), fn=board,
      direction="board tests: wire vs host",
      known=((r"^\w+: tx char 2: expected 0x1, got 0x101", "test model"), (r"^\w+: receiver word \(want = decoder\) 2: expected 0x1, got 0x101", "test model")),
      note="test 'uart' pulls the third character's parity bit low from outside (cycles 622-642): the wire differs from what the host sent by design (on the core the receiver replays the recorded line, the pull at the old cycles)")
