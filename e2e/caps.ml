(* The RTL's cycle cap per test: the one table (e2e/interp.ml reads it;
   tools/rev/e2e.sh reads its lines, one entry a line, to run the long
   tests first). A test not here: 400k. An entry is the test's length (the
   cycle its last check reads, rounded up) where the RTL passes or fails
   on the protocol only then, or a cap past the first divergence the RTL
   shows. The RTL costs about 0.2 ms
   a cycle a chip (ir_nec: ~25 min). E2E_MAX_CYCLES overrides it for all;
   docs/flow.md section 3. *)
let default = 400_000

let caps =
  [
    ("ir_nec", 7_300_000);
    ("ir_nec_bad_inverse", 7_300_000);
    ("long_stable", 4_910_000);
    ("wiegand_good", 3_420_000);
    ("wiegand_errors", 3_420_000);
    ("dali_collision", 3_900_000) (* r5-w7c: the bench's length *);
    ("dali", 3_000_000) (* r5-w7c: the bench's length *);
    ("dali_long", 1_750_000) (* r4-fuzz2: the frame at Te 25000 *);
    ("modbus_errors", 1_400_000) (* 11 runs, 0.8-1.35M cycles *);
    ("modbus_start_bits", 2_000_000) (* INT2: two frames and a response timeout; the core done at 995412 (W7a), 1.2M cut the RTL before the bench's results *);
    ("cec", 8_510_000) (* r5-w7c: the bench's length (the core board passes) *);
    ("modbus", 1_000_000) (* r4-fit: done at 976651 (19200 baud, t3.5 121874) *);
    ("lin", 700_000) (* W5e: the bench's run (slot 2's response ends ~582k); at 400k both chips were cut inside it *);
    ("onewire_search", 1_800_000) (* W7c: three AN187 passes, the core done at 1795339 *);
    ("onewire_match", 1_200_000) (* W7c: two transactions, the core done at 1190536 *);
    ("sd", 900_000) (* W7b: init at 400 kHz, then the block read: ~830k *);
    ("dht22_limits", 510_000) (* W10c: the held-out bench's length (its recorded end) *);
    ("dht22_loop", 2_030_000) (* W10c: the held-out bench's length (its recorded end) *);
    ("knx_collision", 2_550_000) (* W10c: the held-out bench's length (its recorded end) *);
    ("knx_group_write", 1_280_000) (* W10c: the held-out bench's length (its recorded end) *);
    ("knx_no_ack", 4_270_000) (* W10c: the held-out bench's length (its recorded end) *);
    ("knx_no_group", 4_290_000) (* W10c: the held-out bench's length (its recorded end) *);
    ("knx_source_arbitration", 2_460_000) (* W10c: the held-out bench's length (its recorded end) *);
    ("mdb_ack", 830_000) (* W10c: the held-out bench's length (its recorded end) *);
    ("mdb_poll", 690_000) (* W10c: the held-out bench's length (its recorded end) *);
    ("mdb_ret", 970_000) (* W10c: the held-out bench's length (its recorded end) *);
    ("pt2262_fast", 2_410_000) (* W10c: the held-out bench's length (its recorded end) *);
  ]

let cap test = Option.value (List.assoc_opt test caps) ~default
