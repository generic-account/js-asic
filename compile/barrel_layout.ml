(* What the image builder (barrel_image.ml) needs from one instance's
   lowering besides its code: Barrel_lower.result.layout, filled in at the
   end of Barrel_lower.lower. *)

type home = Reg of int | Page of int

(* a condition entry's source (Cond_net.src): a chip port's pin_s, the
   instance's soft flag k, its entry k, 0 *)
type csrc = Cpin of int | Cflag of int | Cent of int | Czero

(* a condition entry as the instance has it (local numbers): sources,
   LUT, held (else plain), thr, ts (the counter's tick select: u = 1,
   16, 256, Cond.tick_unit); [low]: needs entries 0-3 (a counter, a
   net); [owned]: its thread clears its fired bit or counter or writes
   its thr (not shared with another thread's) *)
type cond = { a : csrc; b : csrc; lut : int; held : bool; thr : int; ts : int; low : bool; owned : bool; count_to : bool (* r3-g: count-to mode (a long stable's) *) }

(* lx-data: var and host arrays in the thread's page, read and written
   with LDX / STX at page-relative offsets ([page_rel] + offset: the image
   makes them absolute); shared vars at absolute data-SRAM words, read and
   written with LD / ST at [shared_base] + j (the instance's shared word j:
   the image makes it the program's word, relative to the thread's page) *)
let page_rel = 0x8000
let shared_base = 0x4000
let is_page_rel off = off >= page_rel
let is_shared off = off >= shared_base && off < page_rel

type lx = {
  arrays : (string * int * int * int * bool) list; (* name, element bits, length, page offset of element 0 (chunks a word), host-written *)
  shared : (int * int) list; (* the instance's shared word j -> (IR reg id, 16-bit word k) *)
  flag_ids : int list; (* each local soft flag's var id (Cond_net.flags): a shared var's is the program's flag *)
}

let lx_empty = { arrays = []; shared = []; flag_ids = [] }
(* /lx-data *)

type t = {
  homes : ((int * int) * home) list; (* (IR reg id, 16-bit word k) -> where it lives *)
  chans : int list; (* the code's channel index i -> the IR chan_id *)
  depths : (int * int) list; (* IR chan_id -> its ring's depth in 16-bit words, where the code sets it (a core process's channel; else the IR's) *)
  ports : (int list * int list * int option) list; (* the code's line k -> (tx pins, rx pins, clock pin), chip ports (Bisa.port_of_pin) *)
  tables : (int * int list) list; (* LDX tables: offset from [table_base], the words *)
  nets : int list; (* the code's chip net k (PCFG mode csel, rnet) -> its condition entry (a plain copy of the pin) *)
  follow : int option;
    (* the local entry a Seg Follow follows (core_lower): it must be chip
       entry 3, as tport's follow reads chip net 3, a wire, with no PCFG
       field the image could renumber the way it does [nets]' *)
  conds : cond list; (* the condition entries, local entry k (the code's pseudo-port 24 + k, sources 120 + k ...) *)
  flags : int; (* soft flags, local k (SFLG masks) *)
  co : (int * int) list; (* clock-out: (clock pin's chip port, the data port whose ck_o drives it) *)
  boot : (int * int * (int * int) list) list; (* per port: its first mode's idle bits (idle_lvl, idle_drv, od) and its clock-out ext register (number, value) *)
  lx : lx; (* lx-data *)
  cond_init : Js_asic.Bisa.op list; (* r3-de: ops at the head of each pre-run: run-time tick selects (local cond ports, page offsets; Barrel_lower.cond_init_ops) *)
  pneeds : (int * int * int list) list; (* per pin the code configures: the OR of its modes (Barrel_lower.Pm bits), the extended registers it sets: what its port needs (Barrel_image's pin allocation, pin mux packages) *)
}

(* LDX table words: [table_base + off] (Barrel_lower.mux) *)
let table_base = 0x200

let empty = { homes = []; chans = []; depths = []; ports = []; tables = []; nets = []; follow = None; conds = []; flags = 0; co = []; boot = []; cond_init = []; pneeds = []; lx = lx_empty }
