"""Our frame monitors vs sigrok (r5 W10c): the layer-3a monitors
(verif/spec/frames.ml, the one definition of each standard the proofs
use) and sigrok's decoders on the same random traces (ocaml/scen_frames.ml:
a random message, sometimes one fault, as the monitor's tokens and as the
waveform). The monitor's verdict is in the trace (note "verdict": accept,
or the claim it refutes); sigrok's here: the host words are the wire's
exactly, with no decoder error. They must agree, on every case.
"""

from checks import check
from checks.dmx512 import decoded_packets
from checks.spi import spi_transfers
from checks.uart import decode as uart_decode
from otrace import CaseResult, Mismatch


def words(tr, k):
    v = tr.notes.get(k, "")
    return [int(x, 16) for x in v.split()] if v else []


def agree(tr, sigrok_ok, why):
    mon = tr.notes.get("verdict", "?")
    mon_ok = mon == "accept"
    mm = []
    if mon_ok != sigrok_ok:
        mm.append(Mismatch(-1, f"disagree: monitor {mon}; sigrok {'accepts' if sigrok_ok else 'rejects: ' + why} (fault: {tr.notes.get('fault')})"))
    return CaseResult(tr.name, mm, info=f"fault {tr.notes.get('fault')}; monitor {'accepts' if mon_ok else 'rejects'}")


def uart_tx(tr):
    b = tr.benches[0]
    frames, d = uart_decode(b, "tx", tr.note("bit", int))
    got = [w for _, w in frames]
    want = words(tr, "pops")
    ok = got == want and not d.error
    return agree(tr, ok, f"decoded {[hex(x) for x in got]}, popped {[hex(x) for x in want]}{'; ' + d.error if d.error else ''}")


def uart_rx(tr):
    b = tr.benches[0]
    frames, d = uart_decode(b, "rx", tr.note("bit", int))
    got = [w for _, w in frames]
    want = words(tr, "pushes")
    ok = got == want and not d.error
    return agree(tr, ok, f"decoded {[hex(x) for x in got]}, pushed {[hex(x) for x in want]}{'; ' + d.error if d.error else ''}")


check(protocol="frames", oracle="sigrok uart vs Frames.Uart.tx", kind="gen", scen="frames_uart_tx", fn=uart_tx, cases=300,
      direction="monitor vs decoder (8E1 TX)", note="1..4 chars; faults: a wire bit flipped, a popped byte not the wire's, a character not popped")
check(protocol="frames", oracle="sigrok uart vs Frames.Uart.rx", kind="gen", scen="frames_uart_rx", fn=uart_rx, cases=300,
      direction="monitor vs decoder (8E1 RX)", note="1..4 chars, some with bad parity or a low stop bit; faults: a pushed word not the wire's, a word missing")


def dmx_tx(tr):
    b = tr.benches[0]
    packets, bad, d = decoded_packets(b)
    pops, n = words(tr, "pops"), tr.note("length", int)
    want = [(pops[0], pops[1:])] if len(pops) == n + 1 else None
    got = [(c, v) for _, c, v in packets]
    ok = want is not None and got == want and not bad and not d.error
    return agree(tr, ok, f"decoded {got}, popped {pops} length {n}{'; ' + str(bad) if bad else ''}{'; ' + d.error if d.error else ''}")


check(protocol="frames", oracle="sigrok dmx512 vs Frames.Dmx.tx", kind="gen", scen="frames_dmx_tx", fn=dmx_tx, cases=200,
      direction="monitor vs decoder (DMX512 TX)", note="0..6 slots, START code 0 or other; faults: a wire bit flipped, a popped slot not the wire's, the length one more than sent")


def spi_target(tr):
    """sigrok's view of a register target (spi.ml's interface): byte 0 the
    command (bit 7 read); a write's bytes go to the host as (command << 8
    | byte), MISO released (0xFF) throughout; a read's bytes come from the
    host's read_data words, in order, the command's MISO released."""
    b = tr.benches[0]
    trs, _, d = spi_transfers(b, "sck", "mosi", "miso", "cs_n")
    pushes, reads = words(tr, "pushes"), words(tr, "reads")
    if len(trs) != 1 or not trs[0][2]:
        return agree(tr, False, f"{len(trs)} transfers decoded")
    _, _, mo, mi = trs[0]
    cmd = mo[0]
    if cmd & 0x80:
        want_mi, want_w = [0xFF] + reads[:len(mo) - 1], []
    else:
        want_mi, want_w = [0xFF] * len(mo), [(cmd << 8) | v for v in mo[1:]]
    ok = mi == want_mi and pushes == want_w and not d.error
    return agree(tr, ok, f"MOSI {[hex(x) for x in mo]} MISO {[hex(x) for x in mi]}; host writes {[hex(x) for x in pushes]}, want {[hex(x) for x in want_w]}, MISO want {[hex(x) for x in want_mi]}")


check(protocol="frames", oracle="sigrok spi vs Frames.Spi.target", kind="gen", scen="frames_spi_target", fn=spi_target, cases=200,
      direction="monitor vs decoder (SPI target)", note="a read or a write of 0..3 bytes; faults: a write word not the wire's or missing, a MISO bit flipped, MISO driven during the command")
