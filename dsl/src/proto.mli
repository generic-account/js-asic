(** Protocol descriptions, v16. Start a file with [open Protodsl.Proto].

    {b Declare, then use.} Everything with a name is a top-level [let%kind]:
    {v
      let%pin sda = open_drain                 (* input | output | open_drain | inout *)
      let%param device = bits 7                (* host -> chip; written while idle *)
      let%result value = bits 8                (* chip -> host, the transaction's answer *)
      let%var rx_byte = bits 8 and n = bits 4  (* a register: 0 at reset, then kept until assigned *)
      let%from_host tx_data = bits 8           (* host FIFOs; bits 8 ~depth:n for n words *)
      let%to_host rx_data = bits 9
      let%transaction read = [ <steps> ]       (* the host starts it *)
      let%process controller = [ read; write ] (* one engine; one transaction at a time *)
      let%program board = chip [ place controller [ sda => uio 0; scl => uio 1 ] ]
    v}

    {b Expressions} are Hardcaml's: this module includes [Hardcaml.Comb.S]
    ([==:], [+:], [@:], [mux2], [of_int ~width], [.:[hi, lo]], ...) with
    Hardcaml's meaning, built by [Comb.Make] over our IR. The engine
    shifts in 0s: [log_shift] takes [srl] or [sll], of at most
    [Chip.shift_bits] bits by an amount of at most [Chip.shift_amount_bits]
    bits;
    a [mux] has at most [Chip.mux_cases] cases, a selector that is not a
    1-bit var at most [Chip.selector_bits] bits, and a mux of 1-bit values
    needs a 1-bit one.

    {b Steps} run in order; an assignment is visible to the next step.
    [send], [receive], [hold] and [wait] take time, and so does [pop]
    while it waits for a word; the others, [machine] included, take none. Control flow is [branch] and [machine] /
    [goto] (the only loop; each loop must take time). [fail e] ends the transaction and reports [e]
    to the host; to recover instead, [goto] a state.

    {b Build errors.} Mistakes OCaml's types cannot see raise
    [Invalid_argument] when the declaration is built, which [dune build]
    runs: e.g. a param in a received frame, two outputs on one pin, a
    width mismatch.

    {b Engine limits.} A process runs on one engine. Engines come in
    classes, with the numbers in [chip.ml]; each class limits a process's
    register words (multi-bit params, results and vars, each whole 16-bit
    words; run-time line lengths and [~within]s that are expressions; and
    the engine's own), flags (1-bit params, results and vars, and the
    engine's own), [stable] timers and their length, watched conditions
    that combine inputs, [~on] entries (a machine built twice counts once)
    and distinct sets of them armed at once (the machines with [~on] around
    a step; none is one), lines, step-timer and [~elapsed] bits, CRC width
    and configurations (parity aside), FIFOs and their 16-bit entries,
    program words, pins, copy words (of run-time line lengths, [stable]
    lengths and [~words] that are vars), item
    contexts (a line and the regions around an item, with their [~else_]
    and [~ok]; adjacent regions of a kind differ), and transactions. A
    process that fits no class is a build error; [program] places each on
    an engine of its chip. Every watched condition has at most
    [Chip.inputs] inputs. Limits that are the same on every engine are in
    [Chip] too, from the engine's instruction set (hw/src/isa.ml), each
    stated where its topic is: [~elapsed], [log_shift], [mux], [:=] and
    [pop] into a concatenation, temps (Time), [lanes], counts ([~bits],
    [skip], [~words], [cycles_of], [~within]: 2 bits or more if run-time),
    a line's run-time lengths, [Timing], [crc],
    [stuffed], [chars],
    [stream ~count], [~hunt] and [~within], FIFO thresholds, frame
    buffers, a [crc]'s line, and a [machine] with [~on] right after itself.

    {b Programs} build for [Chip.default], or the chip [chip ~engines] gives.

    {b Params} are written by the host only while no process that uses
    them runs a transaction. *)

module Chip = Chip (** engine classes and their limits *)

(** {1 Targets} What the build checks a program's timing and size against.

    [Engine] (the default): the microcode engines above, their per-bit
    room rule and classes.

    [Barrel { sram_words }]: the barrel engine (docs/barrel-rtl.md): 8
    threads share a pipeline through an 8-entry slot table, one timed port
    a pin (hw/src/tport.ml). Costs are op counts from [Barrel_model]: a
    thread with k evenly spaced slots issues an op every
    max 4 (ceil (8 / k)) cycles (8 at 1 slot, 4 at 2 or more: the
    interlock), each op's effect at its port 4 cycles later. Per transfer,
    at the line's top speed (its shortest bits):
    - send: each port item (a word of up to 16 bits, a pulse symbol) is
      accepted 2 cycles before its start, and only once the item before it
      is current (one item ahead); the word at bit [pos] starts at
      [start + pos * P];
    - receive: a word's result must be read before the next word's last
      read (its deposit); a word of a new size is a new item, due 2 cycles
      before its first bit; after a branch on bits this transfer read (a
      decision) it is queued only after that test;
    - a line this side clocks pauses instead (each word also writes the
      clock port's item); a loop's pass must also fit its bits' time.
    A process needs the fewest slots (1 or 2) with every check met; a miss
    at 2 slots is a build error, naming the check, the speed the line would
    fit at, and for a decision the slots it would need. Per thread: at most
    [Barrel.watches] watched conditions, [Barrel.flags] vars in them,
    [Barrel.ons] [~on] entries armed at once. Per chip ([program]): at most
    [Barrel.threads] instances, their slots summed at most [Barrel.slots],
    their ports (one per pin each uses) summed at most [Barrel.ports], and
    their program words (one copy per process) at most [sram_words]. The
    engine's per-bit room, CRC-unit and engine-class rules do not apply;
    the language's rules do.

    Set [target] before any declaration runs (the environment variable
    JS_ASIC_TARGET=barrel or barrel:WORDS does, at startup). *)

type target = Engine | Barrel of { sram_words : int }

val target : target ref
val default_sram_words : int (** 1024: the 1P 1024x32 program SRAM *)

(** {1 Expressions} *)

type t = private Ir.expr

include Hardcaml.Comb.S with type t := t

type width

val bits : ?depth:int -> int -> width
(** [bits 8 ~depth:1514]: a host FIFO of 1514 words (default: what fits 16
    entries of 16 bits, at least 1). A word takes whole entries (a 99-bit
    word 7); in a frame buffer (Host FIFOs) two words of at most 8 bits
    share one. *)

(** {1 Time} Exact counts of 60 MHz cycles ([ns] rounds up; a fraction of
    a bit rounds down). A pin is seen 2 cycles late (synchronisers), and a
    drive reaches the pin 1 cycle later (pin sharing registers outputs); a
    time counted from a pin counts from when the engine sees it. So a
    level this side drives is seen 3 cycles after the drive (Lines: pin
    time).

    {b Timed steps} take at least 1 cycle: [send], [receive], [hold],
    [wait], and a [pop] that finds no word. The steps between two timed
    steps are a {e run}: from the cycle after the one before ends (a
    transfer: see Lines), one after another, each for a fixed time:
    - [x := e], [push], [pop]: 1 cycle per 16 bits stored, plus [e]
      (into a concatenation: per var's 16-bit word; at most 2 words and 2
      flags of [x] that [e] reads after they are written, low word first,
      or high first without a [+:], [-:] or compare over 16 bits);
      [branch c]: 1, plus [c]; [drive], [goto]: 1; [fail]: 0;
    - an expression: 1 per operator per 16 bits of its widest input; a
      concatenation, 1 per piece: a part's bits that land in one 16-bit
      word of the result, none for a part of 0s ([a @: b @: c] of bytes
      is 3, [zero 8 @: a] 1); an n-way [mux], n - 1 per 16 bits, and 1
      more if its selector is not a 1-bit var (or its [~:]); constants to
      load, unless [:=] stores the mux into one var: a [mux2] of two
      constants on a 1-bit var, 1 per 16 bits where both are not 0, a mux
      on a wider selector, 1 per 16 bits above the low ones where case 0 is
      not 0; a select, 1 per 16 bits selected; [log_shift], 1 per 16 bits,
      and 1 more unless its amount is computed (an operator, not of a
      1-bit result) or a var of 2 bits or more; a [mux2] on a 1-bit var with
      a constant arm that needs no load and a [~:] var as the other, 1
      more per 16 bits; [~:], 0, but 1 per 16 bits on a var read in place
      (a timed length, [~bits], [~words], [skip], [~within], a line's
      length, a [log_shift]'s operand); a multiply is a build error;
    - temps: what ops work out for another op waits in one of the
      engine's [Chip.temps] words and [Chip.flag_temps] flags until it is
      read; at most that many at once, a build error otherwise. An operand
      worked out with its user a word at a time holds 1 word (2 under a
      concatenation, select or [log_shift]), but all its words if it is a
      [+:] or [-:] over 16 bits or a [mux] on a selector that is not a
      1-bit var; 1 bit holds a flag (none as a part of a concatenation);
      the costliest is worked out first; a destination [e] does not read
      holds the first; a sent [field] holds its whole value, a [push] a
      word, a [branch] its condition's flag.
    A timed step's run-time lengths, the [stable]s and [~words] it watches
    (nested ones too) and its first bit's work (Lines) cost as expressions
    at the end of the run before it, and a [receive] with a counted
    [stream] 1 more there; a run-time [stable] length or [~words] that is
    a var is copied (none), an expression costs its ops into a register
    of its own (also in a [branch] or an [~on]). A run's [drive]s land together as it ends (a pin driven
    twice in one run is a build error), but not before the transfer
    before it releases (Lines); the next timed step, or the transaction's
    end, starts then. [summary] shows each process's longest run and
    costliest step.

    {b In one cycle} the first of these wins and the rest do not happen:
    the host's stop; an [~on] (an outer machine's, then the first
    listed); the step's own end (an item's [~else_], a [wait]'s
    condition); a [wait]'s timeout. *)

type time

val ns : int -> time
val us : int -> time
val ms : int -> time
val cycles : int -> time

val cycles_of : ?min:time -> t -> time
(** A run-time length, e.g. a baud divisor, taken when the step or
    transfer that uses it starts; less than [min] (a constant), or than
    the length's own minimum, counts as that. A build check (Lines: due)
    that needs a length without [min] is a build error. Not of a 1-bit
    value. *)

(** {1 Pins and levels} A pin's type lists what it can do. A [drive]
    holds until the next one, or until a transfer drives the pin. Pins
    {e rest} at reset and whenever a transaction ends, however it ends
    (also when the host stops it): a line's tx and a clock we drive are
    idle (see Lines; an open-drain clock is released; the lines a pin is
    tx of have one [~idle], a build error otherwise), any other output
    low, other pins released. *)

type 'can pin
type 'can pin_kind

val input : [ `Read ] pin_kind
val output : [ `Low | `High ] pin_kind
val open_drain : [ `Read | `Low | `Released ] pin_kind
val inout : [ `Read | `Low | `High | `Released ] pin_kind

val min_gap : time -> ([> `Read ] as 'c) pin_kind -> 'c pin_kind
(** [let%pin a = min_gap (ns 500) input]: the other side's promise, the
    shortest time between two edges of the pin as the engine sees them (a
    constant; Anchors). A wait that can end on an edge of the pin ([rises],
    [falls]) must be followed by the next wait on its edges within the
    gap: the run between, plus the 1 cycle in which the wait acts, less
    than it; a build error otherwise (engine costs). *)

type +'can level

val low : [> `Low ] level
val high : [> `High ] level
val released : [> `Released ] level

val lanes : 'c pin list -> 'c pin
(** Several pins as one, first listed first, for a line that moves a bit
    on each per bit time (Quad SPI: [lanes [ io3; io2; io1; io0 ]]), at
    most [Chip.lanes], each once. Not in [drive] or a condition. A line's
    tx and rx lanes have as many pins. Each part of an item on its line (a
    var of a concatenation, a stream word, a [crc]'s width) is a whole
    number of bit times, and one over 16 bits starts its 16-bit words on
    one; no parity, [stuffed], [chars] or [~hunt] there. In a process each
    pin follows at most one pin and is followed by at most one, with no
    cycle (the engine takes them as consecutive pins). *)

(** {1 Conditions} 1-bit expressions; combine with [&:], [|:], [~:].

    {b Watched conditions} ([wait], [~on], [stable], [stream ~until]) are
    checked every cycle by the engine's condition unit, not its ALU. They
    combine at most 4 inputs (pins, [rises], [falls], [has_data],
    [has_room], [stable] and 1-bit vars, not params; [is p low] and [is p
    high] are one input) with [&:], [|:], [^:] and [~:]; store anything
    else into a 1-bit var first. One that combines inputs takes a slot of
    the condition unit; one input, or its [~:], takes none (Engine
    limits).

    A watched condition acts in the cycle after the one in which the
    engine sees it true (a [wait] ends, an [~on] fires; [stream ~until]);
    one true as its [wait], [machine] or [receive] starts acts at once.
    An edge holds only in the cycle the engine sees it, and is not
    remembered. *)

val is : [> `Read ] pin -> [< `Low | `High ] level -> t
val rises : [> `Read ] pin -> t
val falls : [> `Read ] pin -> t

val stable : t -> for_:time -> t
(** Has held without a break for the last [for_] (false until [for_] has
    passed since reset; transactions do not restart it). A store into a
    var it watches restarts it, even of the value the var has: [v := vdd]
    restarts [stable v]. A run-time [for_] has no [min]; a var is
    followed, an expression is worked out as its step starts, so a store into one of its vars while an [~on] watches it, or a frame
    reading into one while its [~until] does, is a build error. *)

(** {1 Host FIFOs} [push] into a full FIFO drops the word and sets the
    FIFO's overflow flag. A [stream] without [~else_] that finds no word
    to send sends a word of 0s and sets the underrun flag; one that finds
    no room drops the word and sets the overflow flag. The flags stay set
    until the host clears them.

    A FIFO of 2 words or more in at most [Chip.fifo_entries] entries is a
    flop FIFO. Any other is a frame buffer, of words of at most
    [Chip.fb_word_bits] bits, k entries each: a take (a stream word, a
    [pop]'s last word) and a [pop]'s read come k cycles or more after the
    take before, and it is busy (a take and the k - 1 cycles after, a
    pushed entry: one a cycle) at most [Chip.fb_busy] cycles running,
    counting a send's first takes as it starts, a frame's last push in
    its last cycle, and a take in the cycle before a run that follows a
    cut-off or an [~else_];
    a stream word has more than k cycles on the line: a build error
    otherwise. A reader's [stream] (or [~into]) pushes words of at most
    [Chip.pushed_bits] bits. *)

type +'dir channel

val has_data : ?words:t -> [ `From_host ] channel -> t
(** Holds at least [words] (default 1) whole words not yet removed (taken
    words count until the frame ends). A FIFO has one [words] besides 1
    in a process (also for [has_room]): a constant, or a run-time one of
    2 to [Chip.threshold_bits] bits. *)

val has_room : ?words:t -> [ `To_host ] channel -> t
(** Can take [words] (default 1) more whole words without dropping one. *)

(** {1 Nodes} *)

type (+'k, +'s, +'e) node
(** A frame item (['k = [`Item]]) or a step (['k = [`Step]]), in a machine
    whose states are ['s], that can fail with ['e]. *)

type ('s, 'e) item = ([ `Item ], 's, 'e) node
type ('s, 'e) step = ([ `Step ], 's, 'e) node

type no_machine
(** The states outside every machine: there are none, so [goto] there is a
    type error. *)

(** {1 Lines} Pins, a bit clock, and the bit order and coding of every
    frame sent on it (default MSB first, NRZ). A 1 is sent high, or
    released on an open-drain pin. Tx is {e idle} (its [~idle] level:
    default released, or high on an output) in bits this side does not
    send ([skip], the other side's items, after losing [arbitration]),
    and from a release until a [drive] or a transfer; a clock we drive
    then rests at its own [~idle] level (Timings), driven, also on an
    open-drain pin (Pins: only rest releases it).

    Each bit, whoever sends it, has a {e change}, where its sender sets
    the level, and a {e read}, where it is taken ([field ~into], [stream
    ~into] and [monitored] read rx there; a receive ignores [~into]); its
    timing places both where the wire sees them (Pin time). A bit is
    {e ours} if this side drives tx in it.
    - {b End.} The steps after a transfer start the cycle after its last
      bit's read, and after the work that follows it in the frame (a test
      after the last item, an item with no bits; see Due), which they add
      to their run; after an item's [~else_], the bit that set it off is
      the last. A transfer that drives tx or a clock in its last bit
      {e releases} them at the change of the bit that would follow (our
      clock: at that bit's first edge, which it then does not make; the
      other side's clock: if it makes one; in SPI modes 1 and 3 it does
      not, and tx releases as the next timed step that does not continue
      the grid starts, or the transaction ends); any other, as it ends. A
      [drive] landing in the cycle of a release wins.
    - {b Grid.} A transfer on the same line (same pins, timing, idle,
      bit order and coding) as the transfer before, with only a run
      between and that one not cut off, {e continues its grid}: its
      first bit is the one that would follow, tx does not go idle, and
      an Nrzi level and a resync carry over. A [drive] of the line's own
      pins in that run is a build error. Any other transfer starts
      {e fresh}: at once, unless its timing says otherwise.
    - {b Due.} A bit is due at its change if it is ours, else at its
      read; on a line we clock, at its first edge (our clock makes it
      only once the bit's item is ready). Its work (the run before a transfer that continues a grid;
      in a frame, a sent value, a test, [~bits], [~words], a stream
      word) starts after the bit before is read and must end before it
      is due, at the shortest bits the timing and [min]s allow: a build
      error otherwise. The work of one gap adds up: every test between
      the two bits, the bit's own item's, and 1 for each item before it
      in the gap that may have no bits (a run-time count that may be 0),
      unless nothing comes between that item and the bit before it; with
      no work, the bit before must be read (Pin time) by then. A [chars] start bit is never due for its sender
      (tx idles until it is ready); its reader must be waiting for its
      fall, so it is due at its change. Nothing else can be late.
    - {b Pin time.} Every read is where the wire sees it. Where this
      side's own edge times it (a clock it drives, but not the rise of
      an open-drain one, which starts when seen high; the bits of a send
      on a [period] or [pulses] line, also after losing arbitration),
      the engine sees the read 3 cycles after it issues the edge (1 out,
      2 in), and the work after a bit this side reads starts then: a
      next bit due at its change or at our clock's edge has 3 cycles less
      (one due at its read is seen as late). Elsewhere a time counts from when the engine
      sees the edge, and so does a read. A bit read back ([monitored],
      [arbitration]) must be seen before the next bit's change. A
      [by_receiver] answer starts when its sender sees the other side's
      change and reaches the pin 3 cycles later, so it must be steady
      by the read: a [period] read comes at least 3 cycles after the
      change; no [pulses] symbol changes level in the 3 cycles before
      [read]. A build error otherwise.
    - {b Cut off.} An [~on] or the host's stop cuts off a timed step at
      once, and a run as its current step ends: nothing the step would
      still do happens, the drives already issued in the run land, tx
      and our clock are released, and no grid continues.

    {b Timings} place the change and the read:
    - [period p]: a change every [p], read [~sample] after it (default
      [p/2]; [3p/4] with Manchester), both as a resync moves them.
    - [clocked]: a bit is the phase before its [~sample] edge, then the
      phase after it ([Rise]: low, then high); tx changes [t_hold] into
      the first. The clock rests at [~idle] (default the first phase's
      level): SPI modes 0 to 3 are [~sample:Rise], [Fall ~idle:low],
      [Fall], [Rise ~idle:high]. Fresh, the first phase starts at once.
      On an open-drain clock high is released, and the high phase starts
      when the clock reads high (a target stretches it; at least 3 cycles
      after the release) and ends early if someone else pulls it low
      (controllers synchronise); the low phase then counts from that fall.
    - [clocked_by]: read at the [sample] edge; tx changes [t_hold] after
      the other, the change edge. Fresh, the first bit changes [t_hold]
      after the last change edge if the clock still has the level it
      left (at once if that has passed, or there was none), else after
      the next.
    - [~sample:Both] (DDR): a bit per clock edge. On our clock each phase
      is a bit (its level's [t_low] or [t_high]), from the edge that
      starts it: tx changes [t_hold] after it, and rx is read [~read]
      after it (default the middle of the phase); the clock rests at
      [~idle] (default low), and fresh, the first bit is the phase at that
      level, from at once (as with one sample edge). On their clock every
      edge is the read of one bit and the change edge of the next; fresh,
      the first bit changes [t_hold] after the last edge (at once if that
      has passed, or there was none).
    - [pulses]: a bit changes as its symbol starts and is read [read]
      after; the next changes as the symbol read ends (a reader: at the
      next change to the first level, at least the shorter symbol on; a
      fresh receive waits for one).
    The other side's promises ([min_period], [~resync], Manchester's 3/4
    bit) are assumed; beyond them, what is read is unspecified. *)

type timing
type edge = Ir.edge = Rise | Fall | Both

module Timing : sig
  val period : ?sample:time -> ?resync:time -> time -> timing
  (** At least 4 cycles; [sample] and [resync] are constants, not for
      Manchester. [~resync:sjw] is CAN's, the cycle as time quantum: a
      fresh receive hard-syncs to its start, and every transfer (so its
      line needs [~rx]) resyncs as ISO 11898-1 11.3.2 says: on a
      recessive-to-dominant edge after a recessive read, at most once a
      bit, an edge [d] cycles after a bit's change and before its read
      lengthens the bit by [d] (the read and the next change move later),
      one [d] cycles before the next change shortens it by [d], [d] at
      most [sjw]; not while this side drives a dominant bit. [sjw] is 1
      to [sample - 1], [p - sample] and [Chip.resync_max]. CAN, 500 kbit/s sampled at 75 %:
      [period ~sample:(ns 1500) ~resync:(ns 100) (us 2)]. *)

  val clocked :
    sample:edge -> ?idle:[< `Low | `High ] level -> t_low:time -> t_high:time -> ?t_hold:time -> ?read:time -> [> `Low ] pin -> timing
  (** [t_hold] defaults to 0, and is a constant, less than the first
      phase's shortest (a run-time one's [~min]; on [Both], each phase's)
      and 2^[Chip.hold_bits]. [~read:t] (a constant): rx is read where the
      wire is [t] after the bit's first edge reaches the pin, so the
      engine sees it [3 + t] cycles after it issues that edge (Lines: pin
      time); 1 to the bit's shortest length less 1 (before the sample edge:
      a strobe-high read window). The work after a bit read so starts at
      the later of that and the sample edge. On [Both], [t] is from the
      phase's edge, and [3 + t] is at most the shortest phase. Not
      [Both] on an open-drain clock. *)

  val clocked_by :
    ?t_hold:time -> ?preload:bool -> ?release_at_edge:bool -> min_period:time -> sample:edge -> [> `Read ] pin -> timing
  (** [min_period], a constant: the other side's shortest period. The
      checks take each phase to be at least [min_period/2 - 1] cycles;
      tx reaches the pin [3 + t_hold] cycles after the change edge (seen
      2 late, the drive 1 more; [t_hold] a constant under
      2^[Chip.hold_bits]), which must be less than that: a build error
      otherwise. [~preload:true]: a fresh send drives its first bit as it
      starts and holds it to the first change edge, where the second bit
      changes: no sample edge reads the first (PS/2: the host's start bit,
      a request to send, set as it releases the clock; the device's first
      rise reads data bit 0). On [Both], the first edge reads it.
      [~release_at_edge:true]: tx driven in a transfer's last bit
      ([by_receiver] included: an I2C/SMBus target's ACK) releases only at
      the next change edge, [t_hold] after it; a timed step after the
      transfer, and the transaction's end, wait for it (without it, they
      release it as they start: Lines, End). The other side must make
      that edge. *)

  val pulses :
    zero:([< `Low | `High | `Released ] level * time) list ->
    one:([< `Low | `High | `Released ] level * time) list ->
    ?others:([< `Low | `High | `Released ] level * time) list list ->
    ?tol:time ->
    ?read:time ->
    unit ->
    timing
  (** Each bit is a run of at most [Chip.symbol_segments] levels
      ([released] on an open-drain or inout pin), each a constant less than
      2^[Chip.symbol_bits] cycles, both symbols starting with the same one: WS2812
      [~zero:[ (high, ns 400); (low, ns 850) ] ~one:[ (high, ns 800); (low, ns 450) ] ()].
      [read], a constant, is needed where this side reads the line (a
      receive, a [by_receiver] item, [field ~into], [monitored]); without
      it, a bit is read where the symbols first differ. In a [by_receiver]
      item the transmitter sends a 1's first level and the receiver its
      own symbol from the start it sees (on an open-drain pin a 0 wins:
      1-Wire's read slots, CEC's ACK), 3 cycles late (Lines: pin time).

      {b An alphabet} (a symbol of ~zero and ~one starting at other levels,
      or [~others], or [~tol]): symbols of constant segments of any number,
      each of a level other than the one before it, all distinct; [others]
      are sent and read by [sym] and [syms]. KNX: [~zero:[ (low, us 35);
      (high, us 69) ] ~one:[ (high, us 104) ]]. With [~tol:t] (a constant,
      less than every segment; not with [~read]) a reader matches lengths:
      a symbol starts at the end of the one before (fresh: at the first
      change of rx), and matches if each segment's level holds, and the
      change to the next segment comes [len - t] to [len + t] into it,
      each change re-anchoring the next segment; a last segment whose
      level the next symbol may share ends at its change if one comes by
      [len + t], else [len] in. Once each candidate (~zero and ~one for a
      data bit; a [syms]'s) matches or not, the reader takes the first in
      list order that matches ending at a change, else the first that
      matches (held); none: a code violation ([coded]). A
      [~tol] line is read only by a receive. Without [~tol] a reader
      samples at [~read], which needs ~zero and ~one to start alike, and
      reads only those two. A [released] level reads as high. *)
end

type bit_order = Ir.bit_order =
  | Msb_first
  | Lsb_first (** bit 0 first, so whole bytes go little-endian *)

type coding = Ir.coding = Nrz | Nrzi | Manchester | Cells of Ir.cells
(** [Nrzi]: a 0 changes the level, a 1 keeps it (USB, HDLC); items, [crc]
    and [stuffed] see the bits before coding. Fresh, a send starts from
    tx's level, a receive from the level read just before its first bit.
    [Manchester] (IEEE 802.3), on [period] lines only: 1 = low then high.
    The reader takes a receive's first transition, then each one at least
    3/4 bit after the last it took, as a bit's middle; the bit is the
    level 1/4 bit after it. No middle, no bit: a fresh receive waits.
    [Cells]: see [Coding]. *)

(** Cell codings, on [period] lines (no [~sample], [~resync]). *)
module Coding : sig
  val cells : n:int -> ?states:int -> (bit:bool -> state:int -> bool list * int) -> coding
  (** Each bit is [n] cells of a bit time / n (a constant bit a multiple of
      n; at least 2 cycles a cell), [f ~bit ~state] its cells (first
      first; true = high) and the state after, from state 0 as a transfer
      starts fresh (a continuing grid keeps it). The table is built once;
      in every state a 0 and a 1 differ. A sender issues each cell at its
      place; a reader reads each cell at its middle and decodes with the
      table in its state: a pattern in neither entry is a code violation
      ([coded]), else read as 0 with the state kept. Items, [crc],
      [chars] and [stuffed] see the bits before coding. Manchester as
      cells: [cells ~n:2 (fun ~bit ~state:_ -> ([ not bit; bit ], 0))]. *)

  val biphase_mark : coding
  (** S/PDIF, AES3: every bit starts with a change, a 1 has another in
      its middle; the state is the level. *)
end

type line

(** A run-time length has at most [Chip.length_bits] bits; the engine
    times the line from copies of its registers (one per 16 bits of each
    distinct [cycles_of]), and of an expression's own. A frame on the line
    may not read into them.

    [~inverted:true]: every level of a transfer on tx and rx is the other
    one on the wire (data, start and stop bits, raw cells, symbols, tx's
    idle and rest level); [released] stays released (on an open-drain pin
    a logical 1 drives low, a logical 0 releases). [~idle] is the logical
    level (SDI-12 marking: an inout line [~inverted:true ~idle:high] idles
    driven low). Clocks are not inverted. *)
val line :
  ?tx:[> `Low ] pin ->
  ?rx:[> `Read ] pin ->
  ?idle:[< `Low | `High | `Released ] level ->
  ?bit_order:bit_order ->
  ?coding:coding ->
  ?inverted:bool ->
  ?de:[> `Low | `High ] pin ->
  timing ->
  line
(** [~de:pin]: a driver enable (RS-485), a pin of its own: high in each bit
    this side drives tx in, and after its last such bit until tx releases
    (Lines: End); low in the other side's bits, between transfers and at
    rest. A process that drives the line drives it. *)

(** {1 Frame items}

    A frame lists every bit of a transfer, whoever drives it. [send] runs
    it as the transmitter, [receive] as the receiver. Items belong to the
    transmitter unless inside [by_receiver]. The side that reads an item
    stores it, checks it or ignores it, by its word:

    - [field x]: data. Sent from [x]; read into the var [x], 16 bits at a
      time (each var of a concatenation, each 16 bits of a wider var) as
      each one's last bit is read, so a cut-off or early end keeps the
      words already read (a param or an expression cannot be read: build
      error; a constant is not data: use [expect] or [reserved]).
    - [expect c ~else_]: a fixed value. Sent as [c]; read and compared, and
      [else_] runs on a difference.
    - [reserved c]: a fixed value. Sent as [c]; read and ignored.

    An item's [~else_] runs only on the side that reads it ([send] and
    [receive] drop the others, unless the frame has an [arbitration]; a
    [stream]'s runs on the side that streams): the transfer ends as if
    the bit that set it off were its last, and its steps run (see Lines
    for when). They must end in [fail] or [goto]. If one bit sets off
    several, the innermost runs.

    A test in a frame ([branch], [~bits], [~words], [skip]) may not use a
    var that this side reads later in the frame. It is worked out as the
    frame reaches it, and costs as in a step, inside the bit before. A
    sent expression is taken as its first bit is due. *)

val field : ?bits:t -> ?into:t -> ?order:bit_order -> t -> ('s, 'e) item
(** With [~bits:n], only the first n bits (in wire order) go on the wire
    (a larger n means all of them); a reader zeroes the rest. A count the
    bit unit reads ([~bits], [skip], [stream ~words]) is a constant less
    than 2^[Chip.word_bits], or one register (2 to [Chip.word_bits] bits).
    A constant [~bits] under [x]'s width is less than 255 and its width
    (than [Chip.constant_count] over 255 bits). [~into] has [x]'s parts,
    of the same widths (each part is read into its twin); see Lines.
    [~order] is the field's own bit order, in place of the line's (an
    LSB-first label in an MSB-first word); [~into] reads in it too. *)

val expect : else_:('s, 'e) step list -> t -> ('s, 'e) item
val reserved : t -> ('s, 'e) item

val skip : t -> ('s, 'e) item
(** [skip n]: n bit periods where neither side drives (a bus turnaround;
    a clock we drive keeps running). *)

val stream :
  ?words:t ->
  ?until:t ->
  ?count:t ->
  ?into:[ `To_host ] channel ->
  ?else_:('s, 'e) step list ->
  ?keep:bool ->
  _ channel ->
  ('s, 'e) item
(** [words] words (default 1) straight from / to a host FIFO. The
    sender reads each word from a [from_host] FIFO when its first bit is
    due (beyond the FIFO's depth it finds none), and removes the words it
    read once the frame ends. If the transaction leaves the frame before
    that (cut off, or by an [~else_] or [fail]), or loses arbitration,
    they stay, unread again, to be sent again ([pop] takes the oldest word
    not removed). The reader pushes to a [to_host] one. [else_] runs on an
    underrun (no word as the bit before the word's first bit is read: that
    bit is the last; for a transfer's first word, none as it starts) or an
    overrun (as its last bit is read); without it, see Host FIFOs.

    In a [send] whose frame has an [arbitration], a stream needs [~into]
    (and only there may it have one): a sender also reads each word back,
    and from the word in which it loses arbitration (its bits before the
    loss, read back, are the ones sent) pushes the words it reads to
    [into]; before, none.

    A reader with [~count] instead of [~words] reads words until [~until]
    holds (tested from the start of the receive, also during a [~hunt];
    true at the start, it ends at once) or an [~else_] around it ends the
    transfer (HDLC's closing flag is a stuffing error); a partial last
    word is dropped. Ended by [~until],
    the transfer's last cycle is the one after the engine sees it (a read
    due then does not happen).
    Such a stream is the last item of its frame (inside any [crc] or
    [stuffed]). The number of words goes into the var [count] (one var
    or result of 2 to [Chip.count_bits] bits), and a [crc]'s [ok] is
    stored, either way; words beyond what [count] can count are read but
    not pushed.

    [~keep:true] (a sender's, from a [from_host] FIFO): the words it read
    stay in the FIFO after the frame ends, kept. The next stream on the
    FIFO, kept or not, reads again from the oldest not removed, so a
    retransmit sends them again; a plain stream's frame removes all it
    read, kept ones included. [commit] removes the kept words (the most
    any kept stream read since the last commit or removal); [pop] removes
    the oldest, kept or not. [has_data], [has_room], [peek] and the
    host's level count the kept words: they are in the FIFO. In a frame
    with a kept stream on a FIFO, every stream on it keeps. Kept words
    stay across transactions until removed. *)

val crc :
  ?init:int -> ?xor_out:int -> ?ok:t -> width:int -> poly:int -> ('s, 'e) item list -> ('s, 'e) item
(** The items, then their CRC. For each bit [b] in wire order:
    [f = b xor reg[width-1]; reg = (reg << 1) xor (f ? poly : 0)], from
    [reg = init]; the CRC sent is [reg xor xor_out], x^(width-1) first.
    [poly] is odd (its x^0 term set) where the items end in a [stream
    ~count].
    The side that reads it stores whether it matched into the 1-bit var
    [ok] (needed there); test it with [branch]. A line with a [crc] has
    at least [Chip.crc_cycles] cycles a bit per lane. Parity is [~width:1 ~poly:1] (even;
    [~xor_out:1] for odd). If the items end in a [stream ~count], the CRC
    is the last [width] bits of the whole words read (pushed and counted
    like the rest); fewer than [width] bits do not match. Around a
    [stuffed] or [chars], it covers the data bits only, not the added
    ones. A [crc] may not be inside another of its kind (a parity may be
    inside a wider one, and the reverse): an engine runs one of each at a
    time. *)

val stuffed : ?value:t -> ?else_:('s, 'e) step list -> after:int -> ('s, 'e) item list -> ('s, 'e) item
(** A complement bit after [after] (1 to [Chip.stuff_after]) equal bits
    (of [value] only, if given, a constant: HDLC [~value:vdd ~after:5],
    USB [~after:6]), also after the region's last bit; it starts the next run. The reader drops it and runs [else_]
    (needed there) on [after + 1] equal bits. Not around another
    [stuffed], a [chars], a [skip] or a [by_receiver]; not right after one
    alike (same [after] and [value], no bit between on some path). *)

val chars :
  ?data:int -> ?parity:[ `Even | `Odd ] -> ?ok:t -> ?else_:('s, 'e) step list -> stop:int -> ('s, 'e) item list -> ('s, 'e) item
(** Asynchronous characters (UART, LIN, DMX, Modbus): every [data] bits
    (5 to 9, default 8: MDB 9, SDI-12 7) of the items go as a 0 start bit,
    those bits, the parity bit (over them) if any and
    [stop] (1 to [Chip.stop_bits]) 1s. Sent back to back; the reader waits for each start bit's
    fall and resyncs to it, so any idle may come between characters. The
    reader stores into the 1-bit var [ok] whether every character's
    parity and stop bits were good; a stop bit read as 0 runs [else_],
    and so does a wrong parity without [ok]. The reader needs [ok] or
    [else_]. Not inside or around a [stuffed], nor with [~ok] right after
    one alike (same data, parity and stop, no bit between on some path); the
    items must be whole characters (a run-time count must be a multiple
    of 8, e.g. [n @: zero 3]; with another [data], constant counts). A [wait] that can end on rx's fall right before a fresh [chars] receive takes its start bit: a build error (let the receive wait; bound it with a [machine ~on]). *)

(** {2 Raw cells and symbols} *)

val cells : ?else_:('s, 'e) step list -> string -> ('s, 'e) item
(** [cells "111000"]: cells sent as given ([1] high), bypassing the line's
    coding (sync patterns, code violations, preambles: the 1553 sync), on
    a [period] line with [Nrz] (a cell is a bit) or [Coding.cells] (a cell
    is a bit time / n; the grid goes on after the last cell, the coding's
    state kept). Logical levels: [~inverted] flips them. Not data: no
    [crc], [chars] or [stuffed] sees them (not inside the last two). Read:
    each cell at its middle, compared; [else_] on a difference (without
    it, ignored). *)

val sym : ?else_:('s, 'e) step list -> ([< `Low | `High | `Released ] level * time) list -> ('s, 'e) item
(** One symbol of the line's alphabet (Timing.pulses: ~zero, ~one or one
    of ~others; a build error otherwise): sent; read, the reader matches
    it ([~tol]) or samples a ~zero or ~one at [~read], and runs [else_] if
    it is another (without it, ignored). PT2262's sync: [sym sync]. *)

val syms : into:t -> ?else_:('s, 'e) step list -> ([< `Low | `High | `Released ] level * time) list list -> ('s, 'e) item
(** One of these symbols (2 or more, of the alphabet): sent, the one [into]
    indexes (past the end: the last); read, the first that matches, its
    index into the var [into]; none matches: [else_] (without it, 0).
    PT2262's trits: [syms ~into:t [ zero_pair; one_pair; float_pair ]]
    on an alphabet whose symbols are the pulse pairs. *)

val coded : else_:('s, 'e) step list -> ('s, 'e) item list -> ('s, 'e) item
(** The items, whose code violations (a [Coding.cells] pattern in no
    entry of its state; on a [~tol] line, a data bit that matches neither
    symbol) run [else_] on the reader: the transfer ends as if the bit
    with the violation were its last. Only on such lines; [else_] ends in
    [fail] or [goto]. *)

(** {2 Checksum accumulators} (lang-ext F3)

    A checksum over items that are not one frame: [let%acc pec =
    crc_acc ~width:8 ~poly:0x07 ()]. Its state is a var of [width] bits
    (named as the accumulator: [Interp.read] reads it), 0 at reset, kept
    across frames, transfers and transactions until [reset]. A process
    owns it, as a var. *)

type acc
type acc_kind

val crc_acc : ?init:int -> ?xor_out:int -> width:int -> poly:int -> unit -> acc_kind
(** As [crc] (1 to 32 bits; [poly] without the x^width term), each bit
    fed stepping it; [xor_out] is applied by [value] and [checksum], not
    kept in the state. *)

val sum_acc : ?init:int -> ?word:int -> ?op:[ `Add | `Add_carry | `Xor ] -> width:int -> unit -> acc_kind
(** A sum of [width] (1 to 32) bits over words of [word] bits (default
    [width]; at most [width]), each word's bits taken in the line's bit
    order (as a [field] of [word] bits) and added as its last bit comes:
    [`Add] (default) modulo 2^width (MDB, PROFIBUS FCS), [`Add_carry] with
    the carry out added back in (LIN's checksum before its inversion),
    [`Xor] (KNX TP1, IO-Link). *)

val feed : acc -> ('s, 'e) item list -> ('s, 'e) item
(** The items, with their data bits fed to the accumulator as this side
    takes them: what is sent, what is read (by_receiver bits, the bits
    read after an arbitration loss), in wire order. Not fed: [chars]
    start, parity and stop bits and [stuffed]'s stuff bits (inside or
    around the feed), and items outside it, so [feed pec [ field a ];
    by_receiver [ ack ]; feed pec [ field b ]] leaves the ACK slot out.
    Fed: a [crc]'s own bits inside it, and another accumulator's
    [checksum]. Nested [feed]s of other accumulators each get the bits.
    Not over a [skip], nor around a [feed] or [checksum] of the same
    accumulator. A sum's items are whole words on every path (data bits:
    as the items' without stuffing and character framing). *)

val checksum : ?ok:t -> ?else_:('s, 'e) step list -> acc -> ('s, 'e) item
(** Its [value] as [width] bits: a CRC's x^(width-1) first (as [crc]), a
    sum's as a [field] in the line's bit order. Not fed to the
    accumulator itself. The reader compares the bits it reads: the 1-bit
    var [ok] gets whether they matched, and [else_] runs after its last
    bit if they did not; it needs one of them. *)

val reset : acc -> ('s, 'e) step (** back to its [~init] (default 0): [x := init] *)

val value : acc -> t
(** Its current value, [width] bits: the state, a CRC's with [xor_out]. *)

(** {2 Clocks we drive} (lang-ext F4) *)

val park : t -> ('s, 'e) item
(** [park c]: fixed bits, each driven only until its read: tx changes as
    usual, then releases at the read (a line we clock: as it issues the
    sample edge; [period]: at the read point; [clocked_by]: as it sees the
    sample edge), so the other side may drive from the next change (RFFE's
    bus park, a turnaround inside a bit). The reader ignores them. tx is
    open-drain or inout, one wire; not on a [pulses] line. *)

val by_receiver : ('s, 'e) item list -> ('s, 'e) item
(** Driven by the receiver (an ACK slot). Not covered by an enclosing
    [monitored] or [arbitration], and has none inside. *)

val monitored : else_:('s, 'e) step list -> ('s, 'e) item list -> ('s, 'e) item
(** The side that drives these bits reads each back, and runs [else_] on
    a difference (inside an [arbitration], a 1 sent and a 0 read is a loss
    instead). *)

val arbitration : won:t -> ('s, 'e) item list -> ('s, 'e) item
(** A transmitter that sends a 1 here and reads a 0 has lost: another
    transmitter won. From that bit on, including its stuff bits, the frame
    is a receive: the 0 read is what fields, [crc] and [stuffed] get, and
    the frame ends as a receive does. So such a frame must also be valid
    as a received frame. The 1-bit var [won] gets 1 when a send starts and
    0 at the bit where it loses, and 0 when a receive starts. At most one
    per frame; no [field ~into] inside (after a loss a field is read into
    itself). *)

(** {1 Items and steps} *)

val branch : ?else_:('k, 's, 'e) node list -> t -> ('k, 's, 'e) node list -> ('k, 's, 'e) node
(** [branch c [..] ~else_:[..]] *)

val seq : ('k, 's, 'e) node list -> ('k, 's, 'e) node (** a group, to name it *)

(** {1 Steps} *)

(** {2 Anchors} A run takes the target's time (Time), so a step that must
    start at a time says so against an {e anchor}, not by counting the
    run's cycles. An anchor is a point in time:
    - [previous]: the end of the timed step before (the first cycle of the
      run after it; the transaction's start), where [~elapsed] counts from;
    - a named one, [let%anchor slot = anchor], set by [~mark:slot] on a
      timed step to that step's start: a [hold] or [wait]'s first cycle; a
      send's first change as issued; a receive's first bit's change as
      seen (a start it waits for: where it is seen; a grid this side
      times: where it starts). Marked again, it moves: [~from:a ~mark:a]
      counts from where it was (a slot every t: [send ~from:a ~mark:a
      ~at:(exactly t)]).

    [~from:a] counts from [a] (default [previous]): [hold ~from:a t] ends
    [t] after it (the run after starts at a + t), [wait ~from:a ~timeout:t]
    times out [t] after it, and [~at:(window lo hi)] places a transfer's
    first bit, [lo] and [hi] constants: a send's first change, or the
    first bit of a receive whose grid this side times, at a + lo, or as
    the run before ends if later; a receive whose first bit the other side
    starts ([theirs]: a chars start bit, [~on_edge], a Manchester middle,
    a [pulses] symbol, a [clocked_by] clock) takes only a start from
    a + lo on, and none by a + hi runs its [~else_] (needed there, and
    only there) instead, as [~within] does. A [~from] names an anchor
    marked on every path before the step in its transaction (the states
    an [~on] goes to: those marked before the machine). [~at] and
    [~on_edge] are for a fresh transfer (Lines: grid); a build error on
    one that continues a grid.

    A step whose run alone (with its setup, engine costs) passes its
    time — [hi], or a hold's or timeout's [t] less 1 — is a build error;
    an anchor further back can be passed by the steps between, which only
    the run shows (Interp's [Timing_violation]). An anchored step costs
    as the bare one; a process has a register word per anchor it marks. *)

type anchor
type anchor_decl
type window

val anchor : anchor_decl (** [let%anchor slot = anchor] *)

val previous : anchor
val window : time -> time -> window (** [window lo hi]: from [lo] to [hi] after the anchor *)

val exactly : time -> window (** [window t t] *)

val send : ?mark:anchor -> ?from:anchor -> ?at:window -> line -> ('s, 'e) item list -> ('s, 'e) step
(** [~from] needs [~at] (Anchors). *)

val receive :
  ?mark:anchor ->
  ?from:anchor ->
  ?at:window ->
  ?on_edge:t ->
  ?hunt:t ->
  ?within:t ->
  ?else_:('s, 'e) step list ->
  line ->
  ('s, 'e) item list ->
  ('s, 'e) step
(** Starts now. With [~hunt:c], it first skips bits until the last ones
    read equal the constant [c] (at most [Chip.hunt_bits] bits, in the
    line's bit order), e.g. Ethernet's SFD; then the frame (which may be
    empty) follows. With [~within:n] (a run-time length of at most
    [Chip.length_bits] bits; a constant over [Chip.within_constant] is
    loaded into a register, 1 per 16 bits), if they do not by the [n]th
    bit read (0: at once), that bit is the last and [else_] runs instead
    of the frame, then the steps after the receive unless it jumps (as
    [wait]'s [~else_]). [~mark], [~from], [~at]: Anchors ([~else_] without
    [~within] is then the window's). With [~on_edge:c] (a watched 1-bit
    condition, e.g. [falls rx]), a fresh receive on a [Timing.period] line
    (not Manchester, not a frame starting with [chars], no [~hunt]) waits
    for [c]: its first bit's change is the cycle the engine sees [c] true,
    and the grid runs from there, not from the end of the run. *)

val drive : 'l pin -> 'l level -> ('s, 'e) step

val ( := ) : t -> t -> ('s, 'e) step
(** Into a var, a result, or a concatenation of distinct ones. *)

val hold : ?mark:anchor -> ?from:anchor -> time -> ('s, 'e) step
(** Exactly this long; with [~from] (a constant time), until that long
    after the anchor (Anchors). *)

val wait : ?mark:anchor -> ?from:anchor -> ?timeout:time -> ?else_:('s, 'e) step list -> ?elapsed:t -> t -> ('s, 'e) step
(** Until the condition holds; [timeout] after the wait starts (as [hold]
    counts), run [else_] instead (then the steps after the [wait], unless
    [else_] jumps). [~elapsed:v] (one var or result of 2 bits or more;
    the widest is the process's [~elapsed] bits) stores (all 1s if more) the
    cycles since the timed step before it ended (or the transaction
    started), unless cut off: back-to-back waits measure edge to edge, a
    wait after a receive the silence. [~from] (with a constant
    [~timeout]): the timeout counts from the anchor (Anchors). *)

val fail : 'e -> ('s, 'e) step
(** End the transaction and report the error to the host, as the index of
    its constructor. Errors are constant constructors ([type e = A | B]),
    one type per transaction. The host can also stop a transaction. *)

val goto : 's -> ('s, 'e) step (** go to a state of the enclosing [machine] *)

val forever : (no_machine, 'e) step list -> ('s, 'e) step
(** The steps, again and again: a machine of one state. *)

val code : 'e -> width:int -> t
(** The index of a constructor, as [fail] reports it: [push status
    (code Framing ~width:2 @: count)]. *)


val machine : ?on:(t * 's) list -> 's -> ('s -> ('s, 'e) step list) -> ('s0, 'e) step
(** [machine ~on start (function A -> [ ..; goto B ] | B -> ..)]. Runs the
    start state's steps; [goto s] runs state [s] next. A state that ends
    without [goto] ends the machine. States are constant constructors
    ([type state = A | B]). When a condition of [~on] goes from 0 to 1,
    or is true as the machine starts (checked every cycle, also inside
    inner machines), the machine cuts off what it is doing (Lines) and
    goes to that state. The first listed wins, an outer machine's
    before an inner one's. A machine with [~on] right after itself (or
    one built alike) is a build error: its entries stay armed, so one
    true as it starts again would not act; put a step between. The
    function is called at build time, once for each state reached. *)

val pop : [ `From_host ] channel -> into:t -> ('s, 'e) step
(** The oldest word not removed, as [x := e] if one is there; else a
    timed step that waits for one, so a transfer after it starts fresh
    and [~elapsed] counts from its end. Into a concatenation, no 16-bit
    word of a var may span two 16-bit entries of the FIFO word (bits 16k
    to 16k + 15). *)

val push : [ `To_host ] channel -> t -> ('s, 'e) step

(** {2 FIFO peek and commit, tables, loop} (lang-ext F3) *)

val peek : ?at:t -> [ `From_host ] channel -> into:t -> ('s, 'e) step
(** The word [at] places after the oldest not removed (default 0: the
    one [pop] would take), into [into] as [pop], without removing it;
    words kept by a [stream ~keep] count. If the FIFO has fewer than
    [at + 1] words, a timed step that waits for them, as [pop]. [at] is a
    constant below the FIFO's depth, or a register (past the words
    there: it waits). *)

val commit : [ `From_host ] channel -> ('s, 'e) step
(** Removes the words kept streams have read and left (see [stream]
    [~keep]); none kept: nothing. 1 cycle. *)

(** A table: [let%table crc_lo = table ~width:8 [ ... ]], constants in
    the program; [let%table buf = array ~len:16 (bits 8)], a var of
    elements, 0 at reset and kept, stored only by the process;
    [array ~host:true], a param of elements the host writes while idle
    ([Interp.write_elt]) and the process only reads. A process owns its
    arrays (constant tables may be read by several). *)

type table
type table_decl

val table : width:int -> int list -> table_decl
(** At least one element; each fits in [width] bits. *)

val array : ?host:bool -> len:int -> width -> table_decl
val ( .%() ) : table -> t -> t
(** [t.%(i)]: element [i] (any width of index), its elements' width; an
    index past the end reads 0. *)

val ( .%()<- ) : table -> t -> t -> ('s, 'e) step
(** [buf.%(i) <- v]: a step that stores [v] (the elements' width) into
    element [i] of a var array; past the end it stores nothing. *)

val loop : ?index:t -> t -> ('s, 'e) step list -> ('s, 'e) step
(** [loop ~index:i n steps]: the steps [n] times, [n] a constant or a
    register (of at most 20 bits) read as the loop starts, the var [i]
    set to 0, 1, .. n - 1 before each pass (wide enough for n - 1; after
    the loop it keeps its last value). The steps take no time: no
    transfer, [hold], [wait], [machine], [goto] or [drive] in them, so a
    loop is bounded and the rule that a machine's loop must take time
    does not apply; [pop] and [peek] may wait, [branch] and [fail] are
    fine. A run's cost counts the most passes the count allows. *)

(** {1 Programs} What is loaded onto the chip: placed processes, each on its
    own engine, with its pins on physical pins. *)

type phys = Ir.phys

val ui : int -> phys (** dedicated inputs 0..7 *)

val uo : int -> phys (** dedicated outputs 0..7: always driven *)

val uio : int -> phys (** bidirectional 0..7 *)

type placement

val ( => ) : _ pin -> phys -> placement

type process
type instance

val place : ?on:string -> process -> placement list -> instance
(** [~on:"full"] puts it on an engine of that class (else [program] picks
    the first class in the chip's order that it fits and has one free).

    Every pin the process uses goes on its own physical pin, once; the
    engine reads that pin, and drives it if the pin's kind can. An input
    goes on ui or uio, an output on uo or uio, open_drain and inout on
    uio, or on a uo pin that copies another (where they are not read).
    Placing a process twice gives two engines with their own registers and
    FIFOs.

    {b Sharing.} Engines may put pins on one physical pin; how their
    drives combine follows the kind they all declare there (inputs only
    read, and go with any):
    - open_drain: anyone pulling low wins (a wired AND);
    - output and inout ({e push-pull}): the one enabled driver drives. Only
      on a uio pin, and only inouts (an output always drives). Two
      enabled at once is a bus conflict: the first in [chip]'s order
      drives, and the chip sets the pin's conflict flag, which stays set
      until the host clears it (the processes do not see it).
    Open-drain and push-pull drivers on one pin are a build error. *)

type copy

val copy : ?inverted:bool -> from:phys -> phys -> copy
(** [copy (uo 0) ~from:(ui 0)]: wherever no engine drives it, the pin
    drives what [from] does (its complement if [~inverted:true]): the
    chip's drive of [from] if an engine can drive it there (landing with
    it, released when it is); else its level, as seen (3 cycles late). An engine that
    drives the pin overrides the copy, so its pin there must be able to
    release (open_drain or inout). Not onto a ui pin or from a copy. *)

type chip

val chip : ?engines:Chip.chip -> ?copies:copy list -> instance list -> chip
(** [~engines:Chip.[ full; times 2 tiny ]]: the engines it has (default
    [Chip.default]); each instance takes one, and one that fits none free
    is a build error, listing per class the limits it breaks. *)

type needs = Chip.engine_class
(** What a process asks of an engine, in a class's terms (named for the
    process; program words are an estimate of what the microcode compiler
    (compile/) lowers, meant to be at least its count: called code as the
    compiler finds it, a piece of 3 or more words met again after a word
    that can take the CALL, one level; the compiler checks its real counts
    against the class) *)

val needs : process -> needs

val fits : Chip.engine_class -> needs -> string list
(** each limit broken, e.g. ["rf_words 42 > 32"] *)

(** {1 Declarations} What the [let%kind] ppx calls. *)

type transaction
type program

module Declare : sig
  val pin : string -> 'c pin_kind -> 'c pin
  val param : string -> width -> t
  val result : string -> width -> t
  val var : string -> width -> t
  val from_host : string -> width -> [ `From_host ] channel
  val to_host : string -> width -> [ `To_host ] channel
  val anchor : string -> anchor_decl -> anchor
  val shared : string -> width -> t
  (** [let%shared link = bits 1]: a var of the program, not of a process
      (lang-ext F3): one process (one engine) stores into it, any reads
      it. The writer sees its store at once, the others from the cycle
      after. Watched only by [wait] (not [~on], [stable] or
      [stream ~until]); [branch] and expressions read it. On an engine,
      a register word of each process that uses it. *)

  val acc : string -> acc_kind -> acc
  val table : string -> table_decl -> table
  val transaction : string -> (no_machine, 'e) step list -> transaction
  val process : string -> transaction list -> process (** checks the process *)

  val program : string -> chip -> program (** checks placement, sharing and copies *)
end

val ir : program -> Ir.program (** for backends *)

(** The barrel target's numbers (Targets, above), for any build. *)
module Barrel : sig
  val threads : int
  val slots : int
  val ports : int
  val watches : int
  val flags : int
  val ons : int

  (** A transfer (sends and receives on a line with no timed step between
      are one): its line, the slots it needs (None: none meets its top
      speed), the cycles its clock pauses at 2 slots (our clock), its
      tightest check and the cycles to spare there (negative: missed), the
      shortest bit time it fits at 2 slots if it misses, and why it is an
      error, if it is. *)
  type xfer = {
    line : string;
    recv : bool;
    p : int option;
    slots : int option;
    pause : int;
    tightest : string;
    slack : int;
    max_p : int option;
    problem : string option;
  }

  (** What a process asks of a barrel thread; [problems]: its build errors. *)
  type needs = {
    process : string;
    slots : int option;
    pauses : bool;
    xfers : xfer list;
    ports : int;
    clocks : int;
    watches : int;  (** condition entries (chip-wide: at most 8) *)
    low : int;  (** of those, with a counter or a net (entries 0-3) *)
    flags : int;
    ons : int;
    words : int;
    problems : string list;
  }

  val needs : ?sram_words:int -> process -> needs

  val of_ir : ?sram_words:int -> Ir.process -> needs
  (** [needs] of an IR process (a backend's, e.g. xcheck/) *)

  val show_needs : needs -> string

  val tight : needs -> xfer option
  (** the transfer with the least to spare *)

  val chip_problems : ?sram_words:int -> string -> instance list -> string list
  (** a program's (named) build errors on the barrel chip: its threads', and
      the chip's limits *)

  val report : ?sram_words:int -> program -> string
  (** per instance its needs and transfers, then whether the chip fits;
      for a program built for either target *)
end

val lint : program -> string list
(** Fresh receives whose grid this side times from the end of the run (a
    [period] line, not Manchester, no [~at], [~on_edge], [~hunt], [chars] or
    [~resync]): their bits land where the run's cost puts them (M1 rule 1,
    docs/studies/lang-ext.md). Not an error; a receive after a transfer
    on its line in the same list is taken to continue that grid. *)

val summary : program -> string
(** the chip, and per instance its engine class (barrel: thread and barrel
    needs), pins and needs, and its
    process's params, results, FIFOs, longest run and costliest step,
    register words and flags *)

(**/**)

(** The checker's cycle costs (Time; Lines: due), for the reference
    interpreter (dsl/interp), which must not re-derive them. [assign_ops x
    e] is [x := e]'s for [e]; [setup] a timed step's, at the end of the run
    before it. *)
module Cost : sig
  val ops : Ir.expr -> int
  val stores : Ir.expr -> int
  val assign_ops : Ir.expr -> Ir.expr -> int
  val timer_ops : Ir.expr -> int
  val setup : Ir.node -> int
  val own_work : sending:bool -> Ir.node -> int

  val store_cost : Ir.table -> Ir.expr -> Ir.expr -> int
  (** a [t.%(i) <- v] step's cycles *)

  val repeat_pass : Ir.expr option -> int
  (** a loop's cycles a pass besides its body's (its count, its [~index]) *)

  type gap = { work : int; words : int; queued : bool }

  val frame_start : gap
  val after_bit : gap
  val gap_cost : gap -> int -> int
  val after_item : gap -> Ir.node -> int -> gap
  val after_test : gap -> Ir.expr -> gap

  val needs : Ir.process -> Chip.engine_class
  (** [needs] of an IR process (the compiler's real counts are checked
      against the same class limits) *)

  val program_words : ?share:bool -> Ir.process -> int
  (** the program-words estimate, an upper bound of the compiler's count
      (compile/test checks it on every case and board); [~share:false]: no
      called code *)
end
