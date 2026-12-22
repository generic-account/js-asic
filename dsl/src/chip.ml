(* The chip: which engines it has, and what each can hold. Plain data, the
   one source of every engine limit: the checker (Proto) places processes
   by it, and the hardware generator may build engines from it.

   The classes are the sizing study's (.hub context 483c1e5b, section 3).
   Its rate field is dropped: every engine runs at full rate. *)

type engine_class = {
  name : string;
  count : int; (* engines of this class on the chip *)
  rf_words : int; (* 16-bit register-file words: params, results and multi-bit vars (each whole words), the [temps] and the flag words *)
  flags : int; (* 1-bit vars, 16 to a flag word *)
  stables : int; (* stable timers *)
  stable_bits : int; (* a stable timer's length *)
  slots : int; (* watched conditions that combine inputs *)
  on_entries : int; (* machine ~on entries *)
  lines : int;
  timer_bits : int; (* the step timer: hold and wait ~timeout lengths *)
  elapsed_bits : int; (* the wait ~elapsed counter *)
  crc_bits : int; (* the widest CRC (parity aside) *)
  crc_configs : int; (* CRCs wider than 1 bit: width, poly, init, xor_out *)
  channels : int; (* host FIFOs *)
  channel_entries : int; (* 16-bit entries of FIFO memory, over all its FIFOs *)
  program_words : int;
  local_pins : int; (* the engine's own pins (each wire of a lanes one) *)
}

type chip = engine_class list (* smallest first: a process goes on the first free class it fits *)

(* The same on every engine. *)
let inputs = 4 (* inputs of one watched condition (the condition unit's LUT16) *)
let temps = 2 (* register-file words the engine keeps for itself *)
let fifo_depth = 16 (* 16-bit entries of a FIFO declared without ~depth *)
let latency_in = 2 (* a pin is seen this late (synchronisers) *)
let latency_out = 1 (* a drive reaches the pin this late (pin sharing registers outputs) *)

(* Where the study gives no number (flags; TINY's timers and pins) the class
   keeps STD's. FULL's FIFO memory is the study's 2048-entry option, not its
   1024: a FIFO word takes whole entries, so 10BASE-T's transmit (a
   1514-byte frame held whole) needs 2048. *)
let full =
  { name = "full"; count = 1; rf_words = 48; flags = 32; stables = 6; stable_bits = 32; slots = 4; on_entries = 6; lines = 3;
    timer_bits = 32; elapsed_bits = 24; crc_bits = 32; crc_configs = 2; channels = 6; channel_entries = 2048;
    program_words = 512; local_pins = 6 }

let std = { full with name = "std"; rf_words = 32; stables = 5; channels = 3; channel_entries = 512; program_words = 256 }

let mid = { std with name = "mid"; rf_words = 24; stables = 2 }

let tiny =
  { std with name = "tiny"; rf_words = 12; stables = 2; stable_bits = 24; slots = 2; on_entries = 2; lines = 2; crc_bits = 16;
    crc_configs = 1; channels = 2; channel_entries = 256 }

(* Every class, smallest first: a process must fit one of them. *)
let classes = [ tiny; mid; std; full ]

(* [times 2 std]: two engines of the class. *)
let times n c = { c with count = n }

let default = [ times 2 std ]

(* Each limit, by its name. *)
let limits c =
  [ ("rf_words", c.rf_words); ("flags", c.flags); ("stables", c.stables); ("stable_bits", c.stable_bits); ("slots", c.slots);
    ("on_entries", c.on_entries); ("lines", c.lines); ("timer_bits", c.timer_bits); ("elapsed_bits", c.elapsed_bits);
    ("crc_bits", c.crc_bits); ("crc_configs", c.crc_configs); ("channels", c.channels);
    ("channel_entries", c.channel_entries); ("program_words", c.program_words); ("local_pins", c.local_pins) ]

(* The largest any class allows: what the language itself accepts. *)
let largest f = List.fold_left (fun m c -> max m (f c)) 0 classes
