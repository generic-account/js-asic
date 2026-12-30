(* The clocked family's library (W7b: spi, qspi, jtag, swd, mdio, sd,
   i2s, biss / ssi): a clock we drive, as the core's Clock_out on the
   data port (tport co: the clock and the data change in the same cycle,
   the read at the sample edge), and a clock we follow (Clock_in). Plain
   functions returning core values; no semantics of their own. *)
open Core

(* [sample] the edge that reads a bit; a bit is the phase before that
   edge ([a]: [Rise] its low, [Fall] its high), then the phase after it
   ([b]); the clock rests at [idle] (default: the first phase's level).
   SPI modes 0..3: Rise, Fall ~idle:false, Fall, Rise ~idle:true.
   [stretch]: the most a pause (our own latency between items) may add
   to the clock's idle phase (None: the protocol allows any pause). *)
let clock_out ?idle ?(od_clock = false) ~stretch ~sample ~t_low ~t_high clock =
  let first_high = sample = Fall in
  let cpol = match idle with Some l -> l | None -> first_high in
  let a, b = if sample = Fall then (t_high, t_low) else (t_low, t_high) in
  Clock_out { clock; a; b; cpol; cpha = cpol <> first_high; od_clock; stretch }

(* a line on our clock: tx on [data]'s port, reads from [rx] (default: the
   data pin) *)
let line ?idle ?(data_idle = Core.High) ?(msb = true) ?rx ?od_clock ~stretch ~sample ~t_low ~t_high clock =
  Lib.coder ~idle:data_idle ~msb ?read_from:rx (clock_out ?idle ?od_clock ~stretch ~sample ~t_low ~t_high clock)

(* a word both sent and read (full duplex, or a read back) *)
let xfer_word ?(last = false) v n = Word { v; n = K n; drive = true; read = true; check = `No; rep = false; last; raw = false }

(* a pin moved only by segments (chip selects, resets): its coder *)
let seg_pin ?(idle = Released) () = Lib.coder ~idle (Lib.rate (K 1) (K 1))
let set_level pn level = Put (pn, Seg { level; len = K 0 }, None)
