(* The program store: a single-port synchronous SRAM of 64-bit words
   (IHP RM_IHPSG13_1P_512x64 for pc_bits = 9), the functional A port as in
   sram.ml. A read of [a_addr] in cycle t (MEN, REN) shows in t+1; a write
   (MEN, WEN) stores [a_din] under the bit mask. The core reads every cycle
   while it runs and the host writes only while it is idle, so REN and WEN
   are never set together. *)
open! Base
open Hardcaml
open Signal

let word_bits = Isa.word_bits

type port =
  { a_clk : t
  ; a_men : t
  ; a_ren : t
  ; a_wen : t
  ; a_addr : t
  ; a_din : t
  ; a_bm : t
  }

(* Whole-word writes only: the mask is all ones or all zeros. *)
let model p =
  ram_rbw
    (1 lsl width p.a_addr)
    ~write_port:
      { write_clock = p.a_clk
      ; write_address = p.a_addr
      ; write_data = p.a_din
      ; write_enable = p.a_men &: p.a_wen &: lsb p.a_bm
      }
    ~read_port:{ read_clock = p.a_clk; read_address = p.a_addr; read_enable = p.a_men &: p.a_ren }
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
    ~outputs:[ "A_DOUT", word_bits ]
  |> fun ports -> Map.find_exn ports "A_DOUT"
;;
