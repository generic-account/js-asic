(* The bit unit's ports (isa.ml sections 3, 5, 6): to and from the control
   core (core.ml), and to and from the channels (chan_port.ml). Widths come
   from [Isa.params]. Every signal is for the current cycle t; strobes are
   high for one cycle. The bit unit decodes item words itself with
   [Isa.layout], and holds the queue, UD, AV, the line slots, contexts,
   CRC configs and their host-map bytes ([Core.Map] "line", "context",
   "crc").

   Core -> bit unit ([To_bit]):
     word       the current word, every cycle
     pc         its address (an item's leaf column PC+1 is pc + 1)
     push       the current ITEM word acts in t and no cut takes t: an
                item enters the queue (a START begins its transfer, fresh
                or continuing as [continues] said); an UNTIL header (HD =
                1, not queued) loads UD. Not gated by an event: an event in
                t (which may come of this very push: an underrun as the
                item becomes current, a HUNT of bound 0) drops the queue
     finish     the current word is one S1 holds (RUN/IMM with INF = 0, a
                TIMED but CONT, a START, an UNTIL header, a pure end word)
                and has not acted: no item comes after those queued, so the
                transfer's R is its last item's completion (or t, if done)
     s2         the current word waits on S2 in t (a TIMED but CONT, a fresh
                START, a POP found waiting, the end; S1 met, not a cut's
                target): a release kept for the next timed step (SPI modes
                1, 3) happens in t
     cut        a cut in t (stop or ~on): t is the step's last cycle; do
                nothing in t (no read, push, take, write, CRC step); drop the
                queue and UD, rewind takes, release tx and our clock at t+1
     stop       X, the end: stop, rewind takes, drop UD; the pins rest
                (not gated by an event: the end word acts with the queue
                empty, where no event comes)
     rf_a       port A's window, reg[a+1]:reg[a] at [rf_a_addr] (tagged
                words read 0)
     rf_b       port B, reg[rf_b_addr]
     flags      FL as seen
     sources    every condition source in t, raw (Isa.groups order; the
                pins' levels are its level group). A watched use takes it
                in its start cycle, else its value in t-1 (register a pick)
     cp         the copy words CP
     drive_value drive_enable
                the core's drive of each pin as of t-1 (a fresh NRZI send
                starts from it where the bit unit did not own the pin)
     step       a timed step that is not a transfer reaches S in t (a
                TIMED but CONT acts, a waiting POP's S): no grid continues
                past it
     pd_commit  per pin: a PD commit drives it in t (the bit unit lets go
                of a pin it owns there)
     pin_od     the pin table's OD bits

   Bit unit -> core ([Of_bit]). [room], [continues], [active], [released]
   and [event] must not depend on [push], [cut] or [stop] in the same cycle
   ([released] may depend on [s2]; [hs_done] and [e] may depend on [push]):
     room       the queue has room for an item (else S3)
     continues  the current word is a START that continues its line slot's
                grid (read while it is current and S1 met)
     released   tx and our clock are released, in t or before (S2 ends)
     active     an item of the transfer is queued, one completing in t
                included (S1 holds until it falls: R + 1)
     hs_done    an item with HS = 1 completes in t (S4 ends: the next word
                acts at t+1)
     e          a candidate E in t: an item completes (its last bit's r; an
                item with no bits as it becomes current), or an event's E
                (its read; an until end; an underrun's read before the word,
                or S): EC := 1 at t+1. The last before R is the transfer's E
     event      an event takes the step in t (leaf, reg, mon, an until end,
                an underrun's vector): [vector] issues at t+1
     vector     its target, the bit unit having ordered several
     rf_a_addr rf_b_addr       port A (window) and B indices; the core's own
                               while a RUN/IMM word executes or a TIMED acts
     rf_we rf_waddr rf_wdata   RF write port W (an RF word; others drop); a
                               core write in t wins
     tag tag_lo tag_n          zero-tag RF words tag_lo .. tag_lo + tag_n - 1
     fl0_* fl1_*               FL's two bit-unit write ports (DATA of a
                               flag, OK, won, chars OK)
     pin_own    per pin: the bit unit drives it in t (tx in its bits, our
                clock): [pin_value], [pin_enable] are the engine's output
                there (it wins a tie with a drive commit)
     pin_rel    per pin: a release in t: [pin_value], [pin_enable] give its
                level from t on (tx: IDLE, our clock: CKI) until a later
                drive commit; a commit in t wins

   Bit unit -> channels ([To_chan]), and back ([Of_chan]):
     ch         the stream's channel (selects [data])
     take       take the word at ch's cursor (a sender's word at its first
                bit's D, AV at the read before)
     push push_data  a reader's word (one entry) to ch; a push finding no
                room drops (OVF)
     commit     commit every channel's takes (R)
     rewind     rewind every channel's takes (cut, event, lost
                arbitration, X)
     unf        per channel: an underrun without ELSE (the word went as 0s)
     avail      per channel: a word available at the cursor (AV's input);
                0 for to_host channels (their room: the "has" sources)
     data       the word at ch's cursor (bit 0 first entry's bit 0), 0
                past its width *)
open! Base

let data_bits = 256 (* the widest channel word (dsl Chip.fb_word_bits) *)

module Make (P : sig
    val p : Isa.params
  end) =
struct
  let p = P.p
  let rb = p.reg_bits
  let fb = Isa.flag_bits p

  module To_bit = struct
    type 'a t =
      { word : 'a [@bits Isa.word_bits]
      ; pc : 'a [@bits p.pc_bits]
      ; push : 'a
      ; finish : 'a
      ; s2 : 'a
      ; cut : 'a
      ; stop : 'a
      ; rf_a : 'a [@bits 32]
      ; rf_b : 'a [@bits 16]
      ; flags : 'a [@bits p.flags]
      ; sources : 'a [@bits Isa.source_count p]
      ; cp : 'a list [@length p.copies] [@bits 16]
      ; drive_value : 'a [@bits p.pins]
      ; drive_enable : 'a [@bits p.pins]
      ; step : 'a
      ; pd_commit : 'a [@bits p.pins]
      ; pin_od : 'a [@bits p.pins]
      }
    [@@deriving hardcaml]
  end

  module Of_bit = struct
    type 'a t =
      { room : 'a
      ; continues : 'a
      ; released : 'a
      ; active : 'a
      ; hs_done : 'a
      ; e : 'a
      ; event : 'a
      ; vector : 'a [@bits p.pc_bits]
      ; rf_a_addr : 'a [@bits rb]
      ; rf_b_addr : 'a [@bits rb]
      ; rf_we : 'a
      ; rf_waddr : 'a [@bits rb]
      ; rf_wdata : 'a [@bits 16]
      ; tag : 'a
      ; tag_lo : 'a [@bits rb]
      ; tag_n : 'a [@bits 5]
      ; fl0_we : 'a
      ; fl0_waddr : 'a [@bits fb]
      ; fl0_wdata : 'a
      ; fl1_we : 'a
      ; fl1_waddr : 'a [@bits fb]
      ; fl1_wdata : 'a
      ; pin_own : 'a [@bits p.pins]
      ; pin_rel : 'a [@bits p.pins]
      ; pin_value : 'a [@bits p.pins]
      ; pin_enable : 'a [@bits p.pins]
      }
    [@@deriving hardcaml]
  end

  let chb = Isa.clog2 p.channels

  module To_chan = struct
    type 'a t =
      { ch : 'a [@bits chb]
      ; take : 'a
      ; push : 'a
      ; push_data : 'a [@bits 16]
      ; commit : 'a
      ; rewind : 'a
      ; unf : 'a [@bits p.channels]
      }
    [@@deriving hardcaml]
  end

  module Of_chan = struct
    type 'a t =
      { avail : 'a [@bits p.channels]
      ; data : 'a [@bits data_bits]
      }
    [@@deriving hardcaml]
  end
end
