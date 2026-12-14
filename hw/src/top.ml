(* Placeholder: registered 8-bit adder with the Tiny Tapeout top interface. *)
open! Base
open Hardcaml
open Signal

let name = "tt_um_generic_account_js_asic"

module I = struct
  type 'a t =
    { ui_in : 'a [@bits 8]
    ; uio_in : 'a [@bits 8]
    ; ena : 'a
    ; clk : 'a
    ; rst_n : 'a
    }
  [@@deriving hardcaml]
end

module O = struct
  type 'a t =
    { uo_out : 'a [@bits 8]
    ; uio_out : 'a [@bits 8]
    ; uio_oe : 'a [@bits 8]
    }
  [@@deriving hardcaml]
end

let create (i : _ I.t) : _ O.t =
  let spec = Reg_spec.create ~clock:i.clk ~clear:~:(i.rst_n) () in
  { uo_out = reg spec ~enable:i.ena (i.ui_in +: i.uio_in)
  ; uio_out = zero 8
  ; uio_oe = zero 8
  }
