(* Register bus: the host's view of every block's configuration.

   Master -> slave:
     addr   byte address
     wdata  byte to write
     write  one-cycle strobe: write [wdata] at [addr]
     read   one-cycle strobe: the byte at [addr] is taken (a FIFO pops)
   Slave -> master:
     rdata  the byte at [addr], shown in the cycle after [addr] is
            presented, whether or not [read] is set, and with no side
            effect; only [read] has one. (The SPI host port must fetch a
            byte before it knows the host will clock it out.)

   One byte per strobe. A block has a [base] address parameter and decodes
   its own range; outside it, writes do nothing and reads give 0 (so the
   rdata of several blocks can be ORed). *)
open! Base

module Master = struct
  type 'a t =
    { addr : 'a [@bits 16]
    ; wdata : 'a [@bits 8]
    ; write : 'a
    ; read : 'a
    }
  [@@deriving hardcaml]
end

module Slave = struct
  type 'a t = { rdata : 'a [@bits 8] } [@@deriving hardcaml]
end
