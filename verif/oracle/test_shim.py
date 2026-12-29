"""Self-test of srd_shim's wait(): its edge-skipping search against a
literal per-sample transcription of libsigrokdecode's find_match()
(instance.c), on random traces, with real decoders (uart, spi, i2c,
onewire_link, can) and with random condition lists. Run: python test_shim.py"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import srd_shim  # noqa: E402

fast_wait = srd_shim.Decoder.wait


ref_wait = srd_shim.wait_reference  # the literal transcription of find_match()


def random_signal(rng, n, mean_run):
    edges, t, v = [], 0, rng.randint(0, 1)
    init = v
    while True:
        t += max(1, int(rng.expovariate(1 / mean_run)))
        if t >= n:
            break
        v ^= 1
        edges.append((t, v))
    return srd_shim.Signal(init, edges)


def run(dec, chans, opts, sigs, n, wait):
    srd_shim.Decoder.wait = wait
    try:
        s = srd_shim.Session(1_000_000, sigs, n)
        i = s.add(dec, chans, opts)
        s.run()
        return i.ann, i.python, i.error
    finally:
        srd_shim.Decoder.wait = fast_wait


class Probe(srd_shim.Decoder):
    """A decoder that waits on random condition lists and logs each match."""
    channels = ({"id": "a"}, {"id": "b"})
    options = ()
    annotations = (("m", "match"),)

    def start(self):
        self.out = self.register(srd_shim.OUTPUT_ANN)

    def decode(self):
        rng = random.Random(self.options.get("seed", 0))
        terms = ["l", "h", "r", "f", "e", "n"]
        while True:
            conds = []
            for _ in range(rng.randint(0, 3)):
                c = {}
                for _ in range(rng.randint(1, 2)):
                    r = rng.random()
                    if r < 0.2:
                        c["skip"] = rng.randint(0, 40)
                    else:
                        c[rng.randint(0, 1)] = rng.choice(terms)
                conds.append(c)
            pins = self.wait(conds)
            self.put(self.samplenum, self.samplenum, self.out, [0, [f"{pins} {self.matched}"]])


def main():
    rng = random.Random(1)
    fails = 0
    # random condition lists
    for k in range(300):
        n = rng.randint(50, 3000)
        sigs = {"a": random_signal(rng, n, rng.choice([1, 3, 20])), "b": random_signal(rng, n, rng.choice([1, 5, 50]))}
        out = []
        for w in (fast_wait, ref_wait):
            srd_shim.Decoder.wait = w
            s = srd_shim.Session(1_000_000, sigs, n)
            inst = srd_shim.Instance.__new__(srd_shim.Instance)
            # build by hand (Probe is not an importable decoder module)
            inst.session, inst.name, inst.cls = s, "probe", Probe
            inst.dec = Probe()
            inst.dec._srd = srd_shim._Ctx(s, inst)
            inst.chan_ids = ["a", "b"]
            inst.chanmap = [sigs["a"], sigs["b"]]
            inst.dec.options = {"seed": k}
            inst.ann, inst.python, inst.binary, inst.meta, inst.stacked, inst._times, inst.error = [], [], [], [], [], {}, None
            s.insts.append(inst)
            # avoid infinite loops when only level conditions keep matching at the same sample
            steps = [0]
            orig = w

            def limited(self, conds=None, orig=orig):
                steps[0] += 1
                if steps[0] > 2000:
                    raise EOFError()
                return orig(self, conds)

            srd_shim.Decoder.wait = limited
            s.run()
            out.append(inst.ann)
        srd_shim.Decoder.wait = fast_wait
        if out[0] != out[1]:
            fails += 1
            print(f"probe case {k}: differ\n  fast {out[0][:5]}\n  ref  {out[1][:5]}")
    # real decoders on random traffic-like traces
    cases = [
        ("uart", {"rx": "a"}, {"baudrate": 50000}, 20),
        ("spi", {"clk": "a", "mosi": "b"}, {}, 5),
        ("i2c", {"scl": "a", "sda": "b"}, {}, 7),
        ("onewire_link", {"owr": "a"}, {}, 30),
        ("can", {"can_rx": "a"}, {"nominal_bitrate": 100000}, 10),
    ]
    for dec, chans, opts, run_len in cases:
        for k in range(20):
            n = rng.randint(500, 6000)
            sigs = {"a": random_signal(rng, n, run_len), "b": random_signal(rng, n, run_len * 2)}
            a = run(dec, chans, opts, sigs, n, fast_wait)
            b = run(dec, chans, opts, sigs, n, ref_wait)
            if a != b:
                fails += 1
                print(f"{dec} case {k}: differ ({len(a[0])} vs {len(b[0])} annotations; errors {a[2]} / {b[2]})")
    print("shim self-test:", "ok" if not fails else f"{fails} failure(s)")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
