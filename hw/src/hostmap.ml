(* The host address map (reg bus): the one definition. The RTL decoders
   (barrel.ml, bchan.ml, bchip.ml) and the host writer (bhost.ml) read
   it; the registers themselves are documented next to their decoders
   (barrel.ml and bchip.ml headers, bchan.ml). Dependency-free. *)

let prog_end = 0x2000 (* program words 0x0000.., 4 bytes each *)
let data_base = 0x2000 (* data SRAM words, 2 bytes each *)

(* barrel control: [ctrl_base], 0x100 bytes; offsets *)
let ctrl_base = 0x3000
let ctrl_size = 0x100
let off_slots = 0x00 (* 4 bytes, the staged slot table *)
let off_commit = 0x04
let off_running = 0x08 (* read: running / done / failed vectors at 08 09 0A *)
let off_done = 0x09
let off_thread t = 0x10 + (4 * t)
let off_page t = 0x40 + t
let off_poly k = 0x50 + (4 * k)

(* channels: [chan_base] + [chan_stride] * ch *)
let chan_base = 0x3100
let chan_stride = 8

(* room thresholds (the thresh token, bchan.ml): channel 2 + j's at
   [chan_thr_base] + 2j (low byte, then bits 11:8), j < 2; write only *)
let chan_thr_base = 0x3140

let ck_src_base = 0x3210

(* the chip ID (read-only; Bhost [chip_id], bchip "ID"): [id_base] + k *)
let id_base = 0x32E0
let pin_drv_base = 0x3220

(* pin mux packages (hw/pkg/pkg.ml): port p's pin at mux_in_base + p, pin
   q's driving port at mux_out_base + q *)
let mux_in_base = 0x3240
let mux_out_base = 0x3260

(* cond commands: CFG entry k field f at cond_base + 8k + 2f; CLR SFLG PAD
   at cond_clr + 0/2/4 *)
let cond_base = 0x3280
let cond_clr = 0x32C0
let cond_end = 0x32C6
let cond_rd_base = 0x3400 (* reads: entry state, vectors, stamps, counters *)
let cond_rd_end = 0x3430

(* channel data windows: [win_base] + [win_stride] * ch *)
let win_base = 0x4000
let win_stride = 0x100
