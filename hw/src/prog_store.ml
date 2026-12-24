(* The program store: a single-port synchronous SRAM of 64-bit words
   (IHP RM_IHPSG13_1P_256x64 for pc_bits = 8, 512x64 for 9), the
   functional A port as in sram.ml. A read of [a_addr] in cycle t (MEN,
   REN) shows in t+1; a write (MEN, WEN) stores [a_din] under the bit mask
   [a_bm] (active high). The core reads every cycle while it runs and the
   host writes single bytes (whole byte masks) only while it is idle, so
   REN and WEN are never set together. *)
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

(* Byte lanes: the mask is read at each byte's bit 0. *)
let behavioural p =
  let lane b =
    let lo = 8 * b in
    ram_rbw
      (1 lsl width p.a_addr)
      ~write_port:
        { write_clock = p.a_clk
        ; write_address = p.a_addr
        ; write_data = select p.a_din (lo + 7) lo
        ; write_enable = p.a_men &: p.a_wen &: bit p.a_bm lo
        }
      ~read_port:{ read_clock = p.a_clk; read_address = p.a_addr; read_enable = p.a_men &: p.a_ren }
  in
  concat_lsb (List.init (word_bits / 8) ~f:lane)
;;

(* The macro's instance name (src/config.json's MACROS instances). *)
let macro_instance = "prog_sram"

(* What the core calls: the behavioural RAM, or on silicon (Sram.silicon)
   RM_IHPSG13_1P_256x64_c2_bm_bist (512x64 for pc_bits 9). *)
let model p =
  match !Sram.target with
  | Simulation -> behavioural p
  | Silicon ->
    Sram.macro
      ~name:(Sram.macro_name ~rows:(1 lsl width p.a_addr) ~bits:word_bits)
      ~instance:macro_instance
      { Sram.a_clk = p.a_clk
      ; a_men = p.a_men
      ; a_ren = p.a_ren
      ; a_wen = p.a_wen
      ; a_addr = p.a_addr
      ; a_din = p.a_din
      ; a_bm = p.a_bm
      }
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
