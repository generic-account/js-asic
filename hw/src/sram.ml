(* Functional A port of RM_IHPSG13_1P. Test/BIST pins belong in the
   technology adapter ([macro] below ties them). BM is active high. The
   channel only uses whole byte masks and never asserts REN and WEN
   together.

   [model] is what the engines call: the behavioural RAM, or on silicon
   ([target] = Silicon, see [silicon]) the IHP macro of that size. *)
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

(* What [model] (and Prog_store.model) build: read while a circuit is
   built, so set it around the build ([silicon]). *)
type target =
  | Simulation
  | Silicon

let target = ref Simulation

(* Channel macros built so far in this build (their instance names). *)
let instances = ref 0

let silicon f =
  let before = !target in
  target := Silicon;
  instances := 0;
  Exn.protect ~f ~finally:(fun () -> target := before)
;;

(* An instance of an IHP 1P bm_bist macro: the A port, BIST off (A_BIST_EN
   0, its port 0) and A_DLY 1, as the datasheet requires. *)
let macro ~name ~instance (p : port) =
  let w = width p.a_din
  and aw = width p.a_addr in
  Instantiation.create
    ()
    ~name
    ~instance
    ~inputs:
      [ "A_CLK", p.a_clk
      ; "A_MEN", p.a_men
      ; "A_WEN", p.a_wen
      ; "A_REN", p.a_ren
      ; "A_ADDR", p.a_addr
      ; "A_DIN", p.a_din
      ; "A_DLY", vdd
      ; "A_BM", p.a_bm
      ; "A_BIST_CLK", gnd
      ; "A_BIST_EN", gnd
      ; "A_BIST_MEN", gnd
      ; "A_BIST_WEN", gnd
      ; "A_BIST_REN", gnd
      ; "A_BIST_ADDR", zero aw
      ; "A_BIST_DIN", zero w
      ; "A_BIST_BM", zero w
      ]
    ~outputs:[ "A_DOUT", w ]
  |> fun ports -> Map.find_exn ports "A_DOUT"
;;

(* The IHP macro of [rows] x [bits] (sg13cmos5l_sram: the bm_bist ones). *)
let macro_name ~rows ~bits =
  let mux =
    match rows, bits with
    | (256 | 512 | 1024), 16 | (256 | 512 | 1024 | 2048), 64 | (256 | 512 | 1024 | 2048), 32 -> Some "c2"
    | 4096, 16 -> Some "c3"
    | 64, 64 -> Some "c2"
    | _ -> None
  in
  match mux with
  | Some c -> Printf.sprintf "RM_IHPSG13_1P_%dx%d_%s_bm_bist" rows bits c
  | None -> raise_s [%message "Sram: no IHP macro of this size" (rows : int) (bits : int)]
;;

let behavioural p =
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

let model p =
  match !target with
  | Simulation -> behavioural p
  | Silicon ->
    let k = !instances in
    Int.incr instances;
    macro
      ~name:(macro_name ~rows:(1 lsl width p.a_addr) ~bits:16)
      ~instance:(Printf.sprintf "chan_sram_%d" k)
      p
;;

(* A named blackbox of the A port only (area estimates: hw/bin/blocks.ml). *)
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
