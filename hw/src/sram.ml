(* Functional A port of RM_IHPSG13_1P. Test/BIST pins belong in the
   technology adapter. BM is active high. The channel only uses whole
   byte masks and never asserts REN and WEN together. *)
open! Base
open Hardcaml
open Signal

type port =
  { a_clk : t
  ; a_men : t
  ; a_ren : t
  ; a_wen : t
  ; a_addr : t
  ; a_din : t
  ; a_bm : t
  }

let model p =
  let lane lo =
    ram_rbw
      (1 lsl width p.a_addr)
      ~write_port:
        { write_clock = p.a_clk
        ; write_address = p.a_addr
        ; write_data = select p.a_din (lo + 7) lo
        ; write_enable = p.a_men &: p.a_wen &: bit p.a_bm lo
        }
      ~read_port:
        { read_clock = p.a_clk
        ; read_address = p.a_addr
        ; read_enable = p.a_men &: p.a_ren
        }
  in
  lane 8 @: lane 0
;;

let instance ~name p =
  Instantiation.create
    ()
    ~name
    ~inputs:
      [ "A_CLK", p.a_clk
      ; "A_MEN", p.a_men
      ; "A_REN", p.a_ren
      ; "A_WEN", p.a_wen
      ; "A_ADDR", p.a_addr
      ; "A_DIN", p.a_din
      ; "A_BM", p.a_bm
      ]
    ~outputs:[ "A_DOUT", 16 ]
  |> fun ports -> Map.find_exn ports "A_DOUT"
;;
