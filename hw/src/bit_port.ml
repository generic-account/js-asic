(* The port between the engine's control core (core.ml) and its bit unit
   (isa.ml sections 3, 5, 6), as two records named from the core's side.
   Widths come from [Isa.params]. Every signal is for the current cycle t;
   strobes are high for one cycle; the bit unit decodes item words itself
   with [Isa.layout].

   Core -> bit unit ([To_bit]):
     word, pc   the current word and its address, every cycle (a leaf
                event's PC+1 column is the item's pc + 1)
     push       the ITEM [word] acts: it enters the queue (not cut, no
                event); a START begins a transfer (fresh) or continues
     finish     a word S1 holds is current: no item comes before the
                transfer ends, so the queue's last item is its last
     cut        a cut in t (stop or ~on): t is the step's last cycle; drop
                the queue, rewind takes, release tx and our clock in t+1,
                no grid continues, store nothing (COUNT, OK, ~elapsed)
     stop       the end cycle X: stop, rewind takes, every pin rests
     step       a timed step that is not a transfer starts (a TIMED's or a
                waiting POP's S): no grid continues past it
     ports      the core uses RF ports A, B and W in t (a RUN/IMM op
                executes, or a TIMED acts); else they are the bit unit's
     rf_a rf_b  ports A and B, read at [rf_a_addr] / [rf_b_addr] when not
                [ports] (a tagged word reads 0)
     flags      FL as seen
     sources    every condition source as seen in t (Isa.groups order)
     watched    the same, registered: a watched use (UNTIL's condition)
                takes [watched] (seen in t-1, acts in t)
     cp         the copy words CP (line lengths at run time)
     pin_level  the local pins' synchronised levels

   Bit unit -> core ([Of_bit]); room, continues, released and active
   depend only on the bit unit's state and [word], not on the core's
   strobes in the same cycle:
     room       the queue has room for an item (else S3)
     continues  [word] is a START that continues its line slot's grid
     released   the transfer before has released tx and our clock, in t
                or earlier (else S2; t is S)
     active     an item of a transfer is queued, one completing in t
                included (else the transfer has reached E: S1 is over)
     hs_done    an item with HS = 1 completes in t (its read r): S4 ends
     event      an event at a read in t (E = r; underrun: at D), an until
                end with a header included ...
     vector     ... and its target, the bit unit having ordered several
     rf_a_addr rf_b_addr       indices for ports A and B
     rf_we rf_waddr rf_wdata   RF write (an RF word; others dropped), only
                               when not [ports]; clears the zero tag
     tag tag_lo tag_n          zero-tag the RF words tag_lo .. +tag_n-1
     fl_we fl_waddr fl_wdata   FL's bit-unit write port (DATA of a flag,
                               OK, won, chars OK)
     ovf unf    per channel: an overrun / underrun (the sticky status)
     pin_own pin_value pin_enable
                the pins the bit unit drives (tx, our clock, while a grid
                is live) and their drives; any other pin shows the core's

   The bit unit's configuration (line slots, contexts, CRC configs) sits
   at its own offsets of the engine's host map ([Core.Map]). *)
open! Base

module Make (P : sig
    val p : Isa.params
  end) =
struct
  let p = P.p
  let rb = p.reg_bits

  module To_bit = struct
    type 'a t =
      { word : 'a [@bits Isa.word_bits]
      ; pc : 'a [@bits p.pc_bits]
      ; push : 'a
      ; finish : 'a
      ; cut : 'a
      ; stop : 'a
      ; step : 'a
      ; ports : 'a
      ; rf_a : 'a [@bits 16]
      ; rf_b : 'a [@bits 16]
      ; flags : 'a [@bits p.flags]
      ; sources : 'a [@bits Isa.source_count p]
      ; watched : 'a [@bits Isa.source_count p]
      ; cp : 'a list [@length p.copies] [@bits 16]
      ; pin_level : 'a [@bits p.pins]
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
      ; event : 'a
      ; vector : 'a [@bits p.pc_bits]
      ; rf_a_addr : 'a [@bits rb]
      ; rf_b_addr : 'a [@bits rb]
      ; rf_we : 'a
      ; rf_waddr : 'a [@bits rb]
      ; rf_wdata : 'a [@bits 16]
      ; tag : 'a
      ; tag_lo : 'a [@bits rb]
      ; tag_n : 'a [@bits 4]
      ; fl_we : 'a
      ; fl_waddr : 'a [@bits Isa.flag_bits p]
      ; fl_wdata : 'a
      ; ovf : 'a [@bits p.channels]
      ; unf : 'a [@bits p.channels]
      ; pin_own : 'a [@bits p.pins]
      ; pin_value : 'a [@bits p.pins]
      ; pin_enable : 'a [@bits p.pins]
      }
    [@@deriving hardcaml]
  end
end
