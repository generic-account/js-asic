(* The port between the engine's control core (core.ml) and its bit unit:
   what the sequencer asks of the bit unit (hw/src/isa.ml, sections 3-5),
   as two records, named from the core's side. Widths come from
   [Isa.params]. Every signal is for the current cycle t; strobes are high
   for one cycle; the bit unit decodes item words itself with [Isa.layout].

   Core -> bit unit ([To_bit]):
     word       the current word (the program store's output), every cycle
     push       the ITEM [word] enters the queue in this cycle (it issues:
                not stalled, not cut, no event)
     finish     a word S1 holds is current: no item comes before the
                transfer ends, so the queue's last item is its last (E = r)
     cut        a step cut (host stop, ~on) in this cycle (E = t): release
                tx and our clock, drop the grid and the queue
     stop       the end cycle X: stop, every line pin rests
     rf_a rf_b  RF ports A and B, read at [rf_a_addr]/[rf_b_addr] in cycles
                where the core does not use them (no RUN/IMM word executes,
                no TIMED word reads its length)
     flags      every flag (DATA of a flag, sent values)
     sources    every condition source as the condition unit sees it in t
                (Isa.groups order: UNTIL's condition)
     pin_level  the local pins' synchronised levels

   Bit unit -> core ([Of_bit]):
     room       the queue has room for an item word (else S3)
     continues  [word] is a START that continues the grid on its line
                (combinational from [word]: the grid is live there)
     released   the bit unit does not hold its lines (else S2)
     hs_done    an item with HS=1 completes in this cycle (its last read
                r): the word after it acts at r+1 (S4)
     ended      the transfer ends in this cycle (E), with nothing queued
                after it; not with a [push] in the same cycle
     event      an event at a read in this cycle (E = r) ...
     vector     ... and its target, the bit unit having ordered several
                (leaf, then mon/reg by the context's MON_IN)
     rf_a_addr rf_b_addr       register indices for ports A and B
     rf_we rf_waddr rf_wdata   RF write port (any register index; ZERO
                               drops it), only in cycles where no RUN/IMM
                               word executes; clears the word's zero tag
     tag tag_lo tag_n          zero-tag the registers tag_lo .. +tag_n-1
     fl_we fl_waddr fl_wdata   flag write port
     crcv_we crcv              CRCV := crcv (crc ~reg copy)
     pin_own pin_value pin_enable
                the pins the bit unit drives (line tx, our clock, side
                pins) and their drives; a pin it owns shows its drive,
                any other pin the core's

   The bit unit's own configuration (contexts, lines, CRC configs) is
   behind its own register-bus range; it is not part of this port. *)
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
      ; push : 'a
      ; finish : 'a
      ; cut : 'a
      ; stop : 'a
      ; rf_a : 'a [@bits 16]
      ; rf_b : 'a [@bits 16]
      ; flags : 'a [@bits p.flags]
      ; sources : 'a [@bits Isa.source_count p]
      ; pin_level : 'a [@bits p.pins]
      }
    [@@deriving hardcaml]
  end

  module Of_bit = struct
    type 'a t =
      { room : 'a
      ; continues : 'a
      ; released : 'a
      ; hs_done : 'a
      ; ended : 'a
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
      ; fl_waddr : 'a [@bits rb]
      ; fl_wdata : 'a
      ; crcv_we : 'a
      ; crcv : 'a [@bits 32]
      ; pin_own : 'a [@bits p.pins]
      ; pin_value : 'a [@bits p.pins]
      ; pin_enable : 'a [@bits p.pins]
      }
    [@@deriving hardcaml]
  end
end
