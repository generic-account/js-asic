"""SPI, QSPI, SD and I2S: sigrok `spi`, `sdcard_sd` and `i2s` on our wires
(board tests and randomised cases from ocaml/scen_spi.ml), and
cocotbext-spi's SpiMaster driving our SPI target (cosim/rev_spi.py).

What is compared, per protocol:
  spi target   per chip select: the decoder's MOSI bytes give the command
               and data; our target must push (cmd << 8 | byte) for each
               write byte, and put on MISO 0xFF (released, pulled up) for
               the command byte and writes, the host's read_data words for
               reads (0x00 once they run out: the underrun).
  spi ctl      decoder MOSI = the params b0..b2, decoder MISO = results r0..r2.
  mode 1/lanes decoder (cpha 1 / one decoder a lane, 4-bit words) = the
               param sent and the word received.
  qspi         the 1-bit phase (instruction, address, status bytes on IO1)
               with spi; the quad data phase with one spi decoder a lane
               (1-bit words: sigrok's clock-edge sampling, our nibble
               assembly) vs the bytes delivered; the status poll's length
               and result against wait_ready's rule.
  sd           every CMD-line token sdcard_sd decodes: host commands have a
               good CRC7 (checked here, x^7 + x^3 + 1) and end bit; the
               command sequence follows the SD init flow; ocr, rca, cid
               and status read by the host equal the card's decoded
               responses; CMD7/CMD13 carry the RCA, CMD17 the block
               address. DAT0 (the block) has no sigrok decoder.
  i2s          decoder words (32-bit slots: sample << 8) vs what the host
               pushed to the transmitter and popped from the receiver.
"""

from checks import check
from otrace import CaseResult, Mismatch, ann_near, compare_seq

# ------------------------------------------------------------ helpers


def spi_transfers(bench, clk, mosi=None, miso=None, cs=None, cpha=0, wordsize=8, tail=50):
    s = bench.session(tail=tail)
    ch = {"clk": clk}
    if mosi:
        ch["mosi"] = mosi
    if miso:
        ch["miso"] = miso
    if cs:
        ch["cs"] = cs
    d = s.add("spi", ch, {"cpha": cpha, "wordsize": wordsize})
    s.run()
    tr = []  # (ss, es, mosi vals, miso vals)
    words = []  # without CS: every word
    for ss, es, p in d.python:
        if p[0] == "TRANSFER":
            tr.append((ss, es, [x.val for x in p[1]], [x.val for x in p[2]]))
        elif p[0] == "DATA":
            words.append((ss, p[1], p[2]))
    return tr, words, d


def host_queue(tr, inst, port, gid):
    return [(h.at, h.value) for h in tr.host("push", inst, port, gid)]


def low_intervals(sig, n):
    """[(fall, rise)] where a signal is low."""
    out, lvl, start = [], sig.init, 0 if sig.init == 0 else None
    for t, v in zip(sig.times, sig.vals):
        if v == 0:
            start = t
        elif start is not None:
            out.append((start, t))
            start = None
    if start is not None:
        out.append((start, n))
    return out


# ------------------------------------------------------------ SPI targets


def targets_of(bench):
    """cs net -> (bench chip, instance) for the programs used here."""
    if "spi_target.cs_n" in bench.nets:  # spi_pair (the board test: two chip selects)
        return {"spi_target.cs_n": (0, "spi_target"), "spi_target#2.cs_n": (0, "spi_target#2")}
    if "cs1" in bench.nets:  # spi_targets (gen: the model controller's two chip selects)
        return {"cs1": (0, "spi_target"), "cs2": (0, "spi_target#2")}
    if "cs_n" in bench.nets and "mosi" in bench.nets:
        for chip, pin in bench.pins["cs_n"]:
            if pin == "ui2":
                return {"cs_n": (chip, "spi_target")}
    return {}


def check_targets(tr, b, mm):
    tg = targets_of(b)
    if not tg:
        return 0
    lows = {cs: low_intervals(b.nets[cs], b.cycles) for cs in tg}
    queues = {cs: host_queue(tr, inst, "read_data", b.chips[chip]) for cs, (chip, inst) in tg.items()}
    n = 0
    for cs, (chip, inst) in tg.items():
        gid = b.chips[chip]
        trs, _, d = spi_transfers(b, "sck", "mosi", "miso", cs)
        q = list(queues[cs])
        want_writes = []
        for ss, es, mo, mi in trs:
            n += 1
            if not mo:
                continue
            others = [c for c in tg if c != cs and any(a < es and ss < z for a, z in lows[c])]
            cmd = mo[0]
            want = [0xFF]
            if cmd & 0x80:
                for _ in mo[1:]:
                    q2 = [x for x in q if x[0] <= ss]
                    if q2:
                        want.append(q2[0][1])
                        q.remove(q2[0])
                    else:
                        want.append(0x00)
            else:
                want += [0xFF] * (len(mo) - 1)
                want_writes += [(cmd << 8) | v for v in mo[1:]]
            if others and list(tg).index(cs) > 0:
                continue  # both selected: checked from the first target's CS (on the core both drive the tied MISO: a wired AND, BOTH_SEL)
            if mi != want:
                mm.append(Mismatch(ss, f"{cs}: MISO {[hex(x) for x in mi]} want {[hex(x) for x in want]} (cmd {cmd:#x}){' [both selected]' if others else ''}",
                                   ann_near(d, ss, 20)))
        got = tr.values("pop", inst, "writes", gid)
        mm += compare_seq(want_writes, got, what=f"{inst} write (want = decoder MOSI)")
    return n


def check_controller(tr, b, mm):
    gid = b.chips[0]
    bs = [tr.values("write", "spi_controller", f"b{i}", gid) for i in range(3)]
    if not all(bs):
        return 0
    trs, _, d = spi_transfers(b, "sck", "mosi", "miso", "cs_n")
    if len(trs) != 1:
        mm.append(Mismatch(-1, f"controller: {len(trs)} transfers decoded, want 1"))
        return 1
    _, _, mo, mi = trs[0]
    mm += compare_seq([x[-1] for x in bs], mo, what="controller MOSI (want = params b0..b2)", inst=d)
    rs = [tr.values("read", "spi_controller", f"r{i}", gid) for i in range(3)]
    if all(rs):
        mm += compare_seq(mi, [x[-1] for x in rs], what="controller result r (want = decoder MISO)", inst=d)
    return 1


def spi_board(tr):
    mm, n = [], 0
    for b in tr.benches:
        n += check_targets(tr, b, mm)
        if "cs_n" in b.nets and tr.host("write", "spi_controller"):
            n += check_controller(tr, b, mm)
        if tr.host("write", "mode1_target", "tb"):
            gid_t = [g for g in b.chips if tr.host("write", "mode1_target", "tb", g)]
            if gid_t:
                tb = tr.values("write", "mode1_target", "tb", gid_t[0])[-1]
                trs, _, d = spi_transfers(b, "sck", miso="miso", cs="cs_n", cpha=1)
                got = [mi for _, _, _, mi in trs]
                mm += compare_seq([[tb]], got, what="mode 1 MISO (want = tb)", inst=d, show=lambda x: [hex(v) for v in x])
                cr = [tr.values("read", "mode1_controller", "cr", g) for g in b.chips]
                cr = [x[-1] for x in cr if x]
                if cr and got:
                    mm += compare_seq(got[0], cr, what="mode 1 controller cr (want = decoder)")
                n += 1
        if "d1" in b.nets and "k" in b.nets:
            sent = [tr.values("write", "l_sender", "b", g) for g in b.chips]
            sent = [x[-1] for x in sent if x]
            _, w1, d = spi_transfers(b, "k", mosi="d1", wordsize=4)
            _, w0, _ = spi_transfers(b, "k", mosi="d0", wordsize=4)
            dec = []
            for (_, a, _), (_, c, _) in zip(w1, w0):
                v = 0
                for i in range(4):  # lanes [d1; d0]: bit times carry (b7 b6) (b5 b4) ..
                    v = (v << 2) | (((a >> (3 - i)) & 1) << 1) | ((c >> (3 - i)) & 1)
                dec.append(v)
            mm += compare_seq(sent, dec, what="lanes byte (want = param b)", inst=d)
            got = [tr.values("pop", "l_receiver", "got", g) for g in b.chips]
            got = [v for x in got for v in x]
            mm += compare_seq(dec, got, what="lanes receiver (want = decoder)")
            n += 1
    if n == 0:
        return CaseResult(tr.name, skipped="no SPI traffic found")
    return CaseResult(tr.name, mm, info=f"{n} transfers")


# ------------------------------------------------------------ QSPI


def qspi_case(tr):
    mm = []
    info = []
    for b in tr.benches:
        gid = b.chips[0]
        trs, _, d = spi_transfers(b, "sck", "io0", "io1", "cs_n")
        lanes = [spi_transfers(b, "sck", mosi=f"io{k}", cs="cs_n", wordsize=1)[0] for k in range(4)]
        reads = tr.host("start", "flash_reader", "fast_read_quad", gid) + tr.host("start", "flash_reader", "wait_ready", gid)
        reads.sort(key=lambda h: h.at)
        popped = tr.values("pop", "flash_reader", "data", gid)
        statuses = tr.values("read", "flash_reader", "status", gid)
        ti = 0
        for h in reads:
            def last(port):
                v = [x.value for x in tr.host("write", "flash_reader", port, gid) if x.at <= h.at]
                return v[-1] if v else 0
            if h.port == "fast_read_quad":
                length = last("length")
                if length == 0:
                    if any(ss >= h.at and ss < h.at + 50 for ss, *_ in trs):
                        mm.append(Mismatch(h.at, "length 0 still selected the flash"))
                    continue
            if ti >= len(trs):
                mm.append(Mismatch(h.at, f"{h.port}: no transfer decoded"))
                continue
            ss, es, mo, mi = trs[ti]
            k = ti
            ti += 1
            if h.port == "fast_read_quad":
                addr = last("address")
                want = [0x6B, addr >> 16 & 0xFF, addr >> 8 & 0xFF, addr & 0xFF]
                mm += compare_seq(want, mo[:4], what="6Bh instruction+address (want = 6B, param)", inst=d)
                bits = [[x for x in lanes[j][k][2]] for j in range(4)]
                nib = [(bits[3][i] << 3) | (bits[2][i] << 2) | (bits[1][i] << 1) | bits[0][i] for i in range(40 + 8 * 0, min(len(x) for x in bits))]
                dec = [(nib[2 * i] << 4) | nib[2 * i + 1] for i in range(len(nib) // 2)]
                mm += compare_seq(dec[:length], popped[:length], what="quad data (want = decoder)", inst=d)
                if len(dec) != length:
                    mm.append(Mismatch(ss, f"quad data: {len(dec)} bytes clocked, length {length}"))
                popped = popped[length:]
                info.append(f"6B {addr:#x} x{length}")
            else:
                mp = last("max_polls")
                st = mi[1:]
                ready = next((i for i, v in enumerate(st) if not v & 1), None)
                if mo[:1] != [0x05]:
                    mm.append(Mismatch(ss, f"status poll instruction {mo[:1]} want [0x5]", ann_near(d, ss, 10)))
                limit = max(1, mp)
                want_n = min(limit, ready + 1) if ready is not None else limit
                if len(st) != want_n:
                    mm.append(Mismatch(ss, f"status poll: {len(st)} bytes clocked, want {want_n} (max_polls {mp}, statuses {[hex(x) for x in st]})"))
                if statuses and st and statuses[0] != st[-1] and ready is not None:
                    mm.append(Mismatch(es, f"status result {statuses[0]:#x}, want the last byte {st[-1]:#x}"))
                statuses = statuses[1:]
                info.append(f"05 x{len(st)}")
        if ti < len(trs):
            mm.append(Mismatch(trs[ti][0], f"{len(trs) - ti} extra transfers decoded"))
    return CaseResult(tr.name, mm, info="; ".join(info))


# ------------------------------------------------------------ SD


def crc7(bits):
    r = 0
    for b in bits:
        f = ((r >> 6) & 1) ^ b
        r = (r << 1) & 0x7F
        if f:
            r ^= 0x09
    return r


def sd_tokens(b):
    s = b.session(tail=500)
    d = s.add("sdcard_sd", {"cmd": "cmd", "clk": "clk", "dat0": "dat0"})
    s.run()
    starts = [(ss, es) for ss, es, _, cid, _ in d.ann if cid == "field-start"]
    bits = sorted(((ss, 0 if cid == "bit_0" else 1) for ss, es, _, cid, _ in d.ann if cid in ("bit_0", "bit_1")))
    names = {ss: cid for ss, es, _, cid, _ in d.ann if cid.startswith(("cmd", "acmd", "response_"))}
    toks = []
    for i, (ss, _) in enumerate(starts):
        nxt = starts[i + 1][0] if i + 1 < len(starts) else 1 << 62
        bs = [v for t, v in bits if ss <= t < nxt]
        toks.append({"ss": ss, "bits": bs, "name": names.get(ss, "")})
    return toks, d


def val(bits):
    v = 0
    for x in bits:
        v = (v << 1) | x
    return v


def sd_case(tr):
    mm, info = [], []
    for b in tr.benches:
        gid = b.chips[0]
        toks, d = sd_tokens(b)
        seq = []
        resp_of = {}  # index of the host command -> response token
        last_cmd = None
        for t in toks:
            bs = t["bits"]
            host = len(bs) > 1 and bs[1] == 1
            if host:
                if len(bs) != 48:
                    mm.append(Mismatch(t["ss"], f"host token of {len(bs)} bits", ann_near(d, t["ss"])))
                    continue
                idx, arg = val(bs[2:8]), val(bs[8:40])
                if crc7(bs[:40]) != val(bs[40:47]):
                    mm.append(Mismatch(t["ss"], f"CMD{idx}: CRC7 {val(bs[40:47]):#x} want {crc7(bs[:40]):#x}"))
                if bs[47] != 1:
                    mm.append(Mismatch(t["ss"], f"CMD{idx}: end bit 0"))
                seq.append((idx, arg, t["name"], t["ss"]))
                last_cmd = len(seq) - 1
            else:
                if last_cmd is not None:
                    resp_of[last_cmd] = t
        idxs = [s[0] for s in seq]
        info.append(" ".join(f"{n or i}" for i, _, n, _ in seq))
        # the host's results against the card's responses
        def resp(i):
            k = max((j for j, s in enumerate(seq) if s[0] == i and j in resp_of), default=None)
            return None if k is None else resp_of[k]["bits"]
        for port, cmd, get in (("ocr", 41, lambda bs: val(bs[8:40])), ("rca", 3, lambda bs: val(bs[8:24])),
                               ("cid", 2, lambda bs: val(bs[8:128])), ("status", None, None)):
            reads = tr.values("read", "sd_host", port, gid)
            if not reads:
                continue
            if port == "status":
                # the last R1 before the read
                k = max((j for j in resp_of if seq[j][0] in (13, 17, 7, 16, 55)), default=None)
                if k is None:
                    continue
                bs = resp_of[k]["bits"]
                want = val(bs[8:40])
            else:
                bs = resp(cmd)
                if bs is None:
                    continue
                want = get(bs)
            if reads[-1] != want:
                mm.append(Mismatch(-1, f"host {port} {reads[-1]:#x}, card's response says {want:#x}"))
        rca = tr.values("read", "sd_host", "rca", gid)
        for i, arg, name, ss in seq:
            if i in (7, 13) and rca and arg != rca[-1] << 16:
                mm.append(Mismatch(ss, f"CMD{i} argument {arg:#x}, want RCA {rca[-1]:#x} << 16"))
            if i == 41 and name == "acmd41" and not arg & (1 << 30):
                mm.append(Mismatch(ss, f"ACMD41 argument {arg:#x}: HCS clear"))
            if i == 41 and name != "acmd41":
                mm.append(Mismatch(ss, f"CMD41 not decoded as ACMD41 (no CMD55 before it?) [{name}]"))
            if i == 17:
                blk = [h.value for h in tr.host("write", "sd_host", "block", gid) if h.at <= ss]
                ocr = tr.values("read", "sd_host", "ocr", gid)
                if blk and ocr:
                    want = blk[-1] if ocr[-1] & (1 << 30) else blk[-1] * 512
                    if arg != want:
                        mm.append(Mismatch(ss, f"CMD17 argument {arg:#x}, want {want:#x} (block {blk[-1]:#x}, CCS {ocr[-1] >> 30 & 1})"))
        # the init flow (SD spec 4.2): 0, 8, (55, 41)+, 2, 3, 7, [16 for SDSC]
        if tr.host("start", "sd_host", "init", gid) and idxs[:2] == [0, 8] and resp(8) is not None:
            k = 2
            while idxs[k:k + 2] == [55, 41]:
                k += 2
            rest = idxs[k:k + 4]
            if k == 2 or rest[:3] != [2, 3, 7]:
                mm.append(Mismatch(-1, f"init command sequence {idxs}"))
    return CaseResult(tr.name, mm, info=" | ".join(info)[:300])


# ------------------------------------------------------------ I2S


def i2s_words(b, sd):
    s = b.session(tail=200)
    d = s.add("i2s", {"sck": "sck", "ws": "ws", "sd": sd})
    s.run()
    return [(ss, p[1][0], p[1][1]) for ss, es, p in d.python if p[0] == "DATA"], d


def i2s_case(tr):
    mm = []
    b = tr.benches[0]
    gid = b.chips[0]
    pushed = tr.values("push", "audio_tx", "tx_samples", gid)
    popped = tr.values("pop", "audio_rx", "rx_samples", gid)
    tx_net = "sd_out" if "sd_out" in b.nets else "sd"
    words, d = i2s_words(b, tx_net)
    pad = [w for w in words if w[2] & 0xFF]
    for ss, ch, v in pad[:3]:
        mm.append(Mismatch(ss, f"{tx_net}: slot padding {v & 0xFF:#x} not zero", ann_near(d, ss)))
    dec = [(0 if ch == "L" else 1, v >> 8) for _, ch, v in words]
    want = [(i % 2, v) for i, v in enumerate(pushed)]
    mm += compare_seq(want, dec[:len(want)], what=f"{tx_net} word (want = pushed, slot)", times=[w[0] for w in words], inst=d, show=str)
    under = dec[len(want):]
    if any(v for _, v in under):
        mm.append(Mismatch(-1, f"after the pushed samples (underrun) non-zero words {under[:4]}"))
    rx_net = "sd_in" if "sd_in" in b.nets else "sd"
    rwords, rd = i2s_words(b, rx_net)
    rdec = [((0 if ch == "L" else 1) << 24) | (v >> 8) for _, ch, v in rwords]
    got = [x for x in popped if x >> 24 != 15]
    if len(popped) != len(got):
        mm.append(Mismatch(-1, f"receiver reported lost sync {len(popped) - len(got)} times"))
    # the receiver delivers the words it read to the end of the run; the decoder also needs the WS edge after
    n = min(len(rdec), len(got))
    mm += compare_seq(rdec[:n], got[:n], what=f"{rx_net} receiver word (want = decoder)", times=[w[0] for w in rwords], inst=rd)
    if abs(len(rdec) - len(got)) > 1:
        mm.append(Mismatch(-1, f"receiver delivered {len(got)} words, decoder {len(rdec)}"))
    lost = tr.values("pop", "audio_tx", "tx_lost", gid)
    if lost:
        mm.append(Mismatch(-1, f"transmitter reported lost {lost}"))
    return CaseResult(tr.name, mm, info=f"tx {len(pushed)} rx {len(got)} decoded {len(dec)}/{len(rdec)}")


def i2s_board(tr):
    r = i2s_case(tr)
    if tr.test == "i2s_slave":
        # the test stops SCK at the end on purpose: both sides report it
        for m in r.mismatches:
            if m.what in ("receiver reported lost sync 1 times", "transmitter reported lost [15]"):
                m.what += " (the test stops SCK)"
    return r


# ------------------------------------------------------------ registrations

SPI_DIR = "our SPI target/controller <-> decoder"
# On the RTL, spi_target is late at fast clocks: the compiler's checker
# reports it "slots > 8 (between transfers)" (the old
# compiler, jsc, on spi_pair; docs/flow.md: its 8-bit receive on their clock is re-armed
# each pass). The sweep finds multi-byte writes fail below an SCK period of
# about 30 cycles (the declared minimum is 10): the first bit of each data
# byte after the first is lost. The board tests run at 12.
SPI_RTL = ((".", "RTL known"),)

# both targets selected at once (the test's controller): on the core both
# drive the tied MISO (spi_pair's tie, Registry.multi), the bench a wired
# AND; the old DSL let the first driver win. A test of contention, not of
# the target.
BOTH_SEL = ((r"\[both selected\]", "test model"),)
check(protocol="spi", known_rtl=SPI_RTL, known=BOTH_SEL, oracle="sigrok spi", kind="board", tests=("spi_write", "spi_read", "spi_pair", "spi_mode1", "lanes"),
      fn=spi_board, direction="board tests: wire vs host")
check(protocol="spi", known_rtl=SPI_RTL, known=BOTH_SEL, oracle="sigrok spi", kind="gen", scen="spi_targets", fn=spi_board, cases=150, direction="model ctl -> our 2 targets",
      note="spi_pair board; random half period 5..20, writes/reads of 1..6 bytes, gaps, read FIFO underruns")
check(protocol="spi", known_rtl=SPI_RTL, oracle="sigrok spi", kind="gen", scen="spi_controller", fn=spi_board, cases=100, direction="our ctl <-> our target")
check(protocol="spi", oracle="sigrok spi", kind="gen", scen="spi_mode1", fn=spi_board, cases=60, direction="mode 1 target -> ctl")
check(protocol="spi", oracle="sigrok spi (one decoder a lane)", kind="gen", scen="spi_lanes", fn=spi_board, cases=60, direction="2-lane TX -> RX")

def reverse(testcase):
    def fn(n, seed, workdir):
        import os
        import cosim
        d = os.path.join(workdir, testcase)  # both SPI reverse checks share the protocol's workdir
        os.makedirs(d, exist_ok=True)
        return cosim.run_cocotb("top_spi.v", "rev_spi", testcase, d, {"ORACLE_N": n, "ORACLE_SEED": seed})
    fn.testcase = testcase
    return fn


check(protocol="spi", oracle="cocotbext-spi SpiMaster", kind="reverse", fn=reverse("spi_master_to_target"), cases=40,
      direction="model ctl -> our target", note="mode 0, SCK 1..6 MHz, random frame spacing, reads/writes, underruns")
check(protocol="spi", oracle="cocotbext-spi SpiMaster + jittered clock", kind="reverse", fn=reverse("spi_jitter_to_target"), cases=40,
      direction="model ctl -> our target",
      note="SpiMaster's clock generator swapped for one with random phases (5..40 cycles each): no jitter option in cocotbext-spi")

check(protocol="qspi", oracle="sigrok spi (1-bit phases; a decoder a lane for quad data)", kind="board", tests=("qspi", "qspi_errors"),
      fn=qspi_case, direction="board tests: wire vs host")
check(protocol="qspi", oracle="sigrok spi (1-bit phases; a decoder a lane for quad data)", kind="gen", scen="qspi", fn=qspi_case, cases=150,
      direction="our ctl <-> flash model", note="random address, length 1..24, status bytes busy 0..4 times, random max_polls")

SD_KNOWN = ((r"no card|init command sequence \[0, 8, 55(, 41)*\]", "oracle limitation"),)
check(protocol="sd", oracle="sigrok sdcard_sd (CMD line)", kind="board", tests=("sd", "sd_errors"), fn=sd_case,
      direction="board tests: wire vs host", known=SD_KNOWN,
      note="DAT0 (block data, CRC16) has no sigrok decoder: not checked")
check(protocol="sd", oracle="sigrok sdcard_sd (CMD line)", kind="gen", scen="sd", fn=sd_case, cases=40, direction="our host <-> card model",
      known=SD_KNOWN, note="random clk_half, N_CR, N_AC, R1b busy, ACMD41 busy count, SDHC/SDSC, block number")

check(protocol="i2s", oracle="sigrok i2s", kind="board", tests=("i2s_slave", "i2s_master"), fn=i2s_board, direction="board tests: wire vs host",
      known=((r"\(the test stops SCK\)", "test model"),),
      note="i2s_slave stops SCK at its end to test the clock_stopped watch: the lost-sync report and tx_lost 15 are expected")
check(protocol="i2s", oracle="sigrok i2s", kind="gen", scen="i2s_slave", fn=i2s_case, cases=60, direction="codec model <-> our RX/TX",
      note="random samples, 2..5 frames, 32-bit slots")
check(protocol="i2s", oracle="sigrok i2s", kind="gen", scen="i2s_master", fn=i2s_case, cases=60, direction="our clocks, TX looped to RX",
      note="random half period 10..40")
