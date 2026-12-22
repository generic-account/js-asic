(* Byte bus. The slave accepts write/wdata or read at addr on the strobe
   edge. rdata is valid in the following cycle. For Host_spi, also preview
   the addressed value each cycle without side effects (see host_spi.ml). *)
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
