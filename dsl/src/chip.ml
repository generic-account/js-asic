(* The chip: which engines it has, and what each can hold. Plain data, the
   one source of every engine limit: the checker (Proto) places processes
   by it, and the hardware generator may build engines from it.

   The classes are the sizing study's (.hub context 483c1e5b, section 3),
   as hw/src/isa.ml's [of_class] sizes them. Its rate field is dropped:
   every engine runs at full rate. *)

type engine_class = {
  name : string;
  count : int; (* engines of this class on the chip *)
  rf_words : int; (* 16-bit register-file words: multi-bit params, results and vars (each whole words), run-time lengths, stable lengths and thresholds that are expressions, and the [temps] *)
  flags : int; (* 1-bit params, results and vars, and the [flag_temps] *)
  stables : int; (* stable timers *)
  stable_bits : int; (* a stable timer's length *)
  slots : int; (* watched conditions that combine inputs *)
  on_entries : int; (* machine ~on entries *)
  on_sets : int; (* distinct sets of armed ~on entries, the empty one included: isa.ml's set table *)
  lines : int;
  timer_bits : int; (* the step timer: hold and wait ~timeout lengths *)
  elapsed_bits : int; (* the wait ~elapsed counter *)
  crc_bits : int; (* the widest CRC (parity aside) *)
  crc_configs : int; (* CRCs wider than 1 bit: width, poly, init, xor_out *)
  channels : int; (* host FIFOs *)
  channel_entries : int; (* 16-bit entries of FIFO memory, over all its FIFOs *)
  program_words : int;
  local_pins : int; (* the engine's own pins (each wire of a lanes one) *)
  copies : int; (* register words of run-time line lengths, stable lengths and thresholds: isa.ml's CP copies *)
  contexts : int; (* distinct item contexts (line, regions, handlers): isa.ml's context table *)
  transactions : int; (* isa.ml's entry table *)
}

type chip = engine_class list (* smallest first: a process goes on the first free class it fits *)

(* The same on every engine. *)
let inputs = 4 (* inputs of one watched condition (the condition unit's LUT16) *)
let temps = 2 (* register-file words the engine keeps for itself *)
let flag_temps = 2 (* flags the engine keeps for itself *)
let fifo_entries = 16 (* 16-bit entries of a flop FIFO at most, of 2 words or more (fifo.ml); else a frame buffer *)
let latency_in = 2 (* a pin is seen this late (synchronisers) *)
let latency_out = 1 (* a drive reaches the pin this late (pin sharing registers outputs) *)

(* The same on every engine, from the engine instruction set (hw/src/isa.ml,
   its top comment). dsl does not depend on hw, so the numbers are copied
   here; each names what it comes from in isa.ml. *)
let word_bits = 16 (* a register word: isa.ml's RF words (rf_words x 16), PR, ACC *)
let shift_bits = 32 (* the widest log_shift: isa.ml's FSHP shifts A's window (two words) *)
let shift_amount_bits = 16 (* a log_shift amount: isa.ml's FSHP takes it from a register (32 or more: 0) *)
let selector_bits = 16 (* the selector of a mux not on a 1-bit var: isa.ml's PR *)
let mux_cases = 128 (* the cases of a mux: isa.ml MUX's PR >= k, k in its C field *)
let lanes = 4 (* pins of a lanes line: isa.ml's line slot LN *)
let hold_bits = 16 (* a clocked line's t_hold, in cycles: isa.ml's HOLD *)
let resync_max = 255 (* a period line's ~resync, in cycles: isa.ml's SJW *)
let stuff_after = 7 (* the most equal bits before a stuff bit: isa.ml's STF *)
let stop_bits = 3 (* the most stop bits of chars: isa.ml's CHR *)
let length_bits = 32 (* a run-time line length or ~within: one register or an even pair (isa.ml's R0/R1 TWO, HUNT TWO) *)
let count_bits = 16 (* a stream ~count var: isa.ml's UNTIL COUNT, one register *)
let thresholds = 1 (* has_data / has_room ~words thresholds (other than 1) per FIFO in a process: isa.ml's channel THR0 or TR *)
let threshold_bits = 16 (* a run-time ~words: isa.ml's THR0 / one CP copy *)
let hunt_bits = 16 (* a receive ~hunt pattern: isa.ml's HUNT PATTERN *)
let within_constant = 510 (* the largest constant ~within: isa.ml's HUNT N (bound + 1, 9 bits); more is loaded into a register *)
let symbol_segments = 2 (* (level, length) pairs of a Timing.pulses symbol: isa.ml's SYM *)
let symbol_bits = 20 (* a Timing.pulses segment's length, a constant: isa.ml's SYM *)
let fb_word_bits = 256 (* a frame-buffer FIFO's word, k = its 16-bit entries: isa.ml's channel FB (channel.ml) *)
let fb_busy = 16 (* a frame buffer's busy cycles running at most (a take: k, a push: 1): channel.ml's contract, isa.ml section 9 *)
let pushed_bits = 16 (* a stream word pushed to a host FIFO (a reader's, a sender's ~into): one entry (isa.ml section 6) *)
let constant_count = 240 (* a constant field ~bits under its width is less than this (wider fields: isa.ml DATA N in the first piece) *)
let timed_bits = 26 (* a TIMED word's TO, the smallest class's: a longer constant hold chains words (isa.ml CONT) *)
let crc_cycles = 2 (* cycles per bit (per lane) a CRC needs: isa.ml's CRC unit *)

(* Where the study gives no number (flags; TINY's timers and pins) the class
   keeps STD's. *)
let full =
  { name = "full"; count = 1; rf_words = 48; flags = 32 + flag_temps; stables = 6; stable_bits = 32; slots = 4; on_entries = 6;
    on_sets = 7; lines = 3; timer_bits = 32; elapsed_bits = 24; crc_bits = 32; crc_configs = 2; channels = 6;
    channel_entries = 1024; program_words = 512; local_pins = 6; copies = 8; contexts = 8; transactions = 8 }

let std = { full with name = "std"; rf_words = 32; stables = 5; channel_entries = 512; program_words = 256 }

let mid = { std with name = "mid"; rf_words = 24; stables = 2 }

let tiny =
  { std with name = "tiny"; rf_words = 12; stables = 2; stable_bits = 24; slots = 2; on_entries = 2; on_sets = 3; lines = 2;
    crc_bits = 16; crc_configs = 1; channels = 2; channel_entries = 256 }

(* Every class, smallest first: a process must fit one of them. *)
let classes = [ tiny; mid; std; full ]

(* Candidates of the two-engine search (not in [classes]; isa.ml has the
   same). [big]: the largest need of every process (real counts included);
   [partner]: of every process that is a two-engine board's second (the
   smaller half); [_p]: stables of 16 bits (a prescaler would count longer
   ones in coarse ticks); [big_d]: 4 contexts; [big_e]: 256 program words;
   [partner_lite]: the partner without i2c_pair's second node. *)
let big =
  { full with name = "big"; rf_words = 32; flags = 12; stables = 5; lines = 2; elapsed_bits = 20; copies = 7; transactions = 5 }

let partner =
  {
    big with
    name = "partner";
    rf_words = 9;
    flags = 8 (* 6 needed; see isa.ml's partner *);
    stables = 2;
    stable_bits = 26;
    slots = 3;
    timer_bits = 24;
    crc_configs = 1;
    channels = 3;
    program_words = 256;
    local_pins = 4;
    channel_entries = 272;
    copies = 1;
    contexts = 4;
    transactions = 4;
  }

let big_p = { big with name = "big_p"; stable_bits = 16 }
let partner_p = { partner with name = "partner_p"; stable_bits = 16 }
let big_d = { big_p with name = "big_d"; contexts = 4 }
let big_e = { big_p with name = "big_e"; program_words = 256 }
let partner_lite = { partner_p with name = "partner_lite"; flags = 9; slots = 2; on_entries = 2; on_sets = 3; lines = 1; contexts = 2 }
let candidates = [ big; partner; big_p; partner_p; big_d; big_e; partner_lite ]

(* [times 2 std]: two engines of the class. *)
let times n c = { c with count = n }

let default = [ times 2 std ]

(* Each limit, by its name. *)
let limits c =
  [ ("rf_words", c.rf_words); ("flags", c.flags); ("stables", c.stables); ("stable_bits", c.stable_bits); ("slots", c.slots);
    ("on_entries", c.on_entries); ("on_sets", c.on_sets); ("lines", c.lines); ("timer_bits", c.timer_bits);
    ("elapsed_bits", c.elapsed_bits); ("crc_bits", c.crc_bits); ("crc_configs", c.crc_configs); ("channels", c.channels);
    ("channel_entries", c.channel_entries); ("program_words", c.program_words); ("local_pins", c.local_pins);
    ("copies", c.copies); ("contexts", c.contexts); ("transactions", c.transactions) ]

(* The largest any class allows: what the language itself accepts. *)
let largest f = List.fold_left (fun m c -> max m (f c)) 0 classes
