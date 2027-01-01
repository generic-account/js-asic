(* The chip miter's scenarios: the whole chip (Bchip.create) running a
   board's jsc image (compile/barrel.ml, barrel_image.ml: what
   jsc -target barrel-a emits), set up by the e2e harness's host sequence
   (e2e/rtl.ml, replayed: env.ml), against a monitor / adversary of the
   protocol's standard. README.md lists what each proves and assumes. *)
open! Base
open Hardcaml
open Signal
open Env
module Bc = Js_asic.Bchip
module H = Js_asic.Bhost

type chip =
  { o : Signal.t Bc.O.t
  ; probe : string -> Signal.t
  ; obs : mem_obs
  }

(* the data words the threads use: the image's data runs, the pages, the
   channel rings *)
(* gen.ml's second build: only the words the threads read in its first
   build's simulations (a word only written need not be kept); a read of
   any other word fails mem_a_reads_tracked, so the claims stay sound *)
let tracked_only : int list option ref = ref None

let tracked (img : H.image) ~sym_init =
  let l =
    List.concat_map img.data ~f:(fun (a, ws) -> List.init (Array.length ws) ~f:(fun i -> a + i))
    @ List.concat_map img.threads ~f:(fun t -> List.init H.page_words ~f:(fun i -> (H.page_words * t.page) + i))
    @ List.concat_map img.chans ~f:(fun c -> List.init c.size ~f:(fun i -> c.base + i))
  in
  let l = List.dedup_and_sort l ~compare:Int.compare in
  match !tracked_only with
  | None -> l
  | Some keep -> List.filter l ~f:(fun a -> sym_init a || List.mem keep a ~equal:Int.equal)
;;

(* The chip in the miter. [ui_ports] the pads ui[0..4] after the setup,
   [uio_ext] what the world drives on uio[k] when the chip does not (a
   driven pad reads back its own level); the host's SPI pins idle (cs_n
   high) unless [host] gives (cs_n, sclk, mosi). *)
let chip ctx (img : H.image) ~sym_init ~ui_ports ~uio_ext ?host () =
  let obs = { a = None; b = None; cells = [] } in
  (* the ports no thread of the image binds: cut, their outputs free (an
     over-approximation: sound for every claim here; no program op
     selects them) *)
  let used = List.concat_map img.threads ~f:(fun t -> List.concat_map t.ports ~f:snd) in
  Bc.port_models
  := Some
       (fun p ->
         if List.mem used p ~equal:Int.equal
         then None
         else Some (fun n w -> free ctx (Printf.sprintf "port%d_%s" p n) w));
  Bc.mem_models
  := Some { prog = prog_rom ~ctx img.prog; data = data_model ctx ~tracked:(tracked img ~sym_init) ~sym_init obs };
  let b_rst_n = input "b_rst_n" 1
  and b_ui = input "b_ui" 8
  and b_uio = input "b_uio" 8 in
  let cs_n, sclk, mosi = Option.value host ~default:(vdd, gnd, gnd) in
  let uio_in = wire 8 in
  let ui_in = mux2 ctx.boot b_ui (concat_msb [ cs_n; mosi; sclk; ui_ports ]) in
  let rst_n = mux2 ctx.boot b_rst_n vdd in
  let o = Bc.create { ui_in; uio_in; ena = vdd; clk = ctx.clock; rst_n } in
  Bc.mem_models := None;
  Bc.port_models := None;
  let probes = !Bc.probes in
  uio_in <== mux2 ctx.boot b_uio ((o.uio_oe &: o.uio_out) |: (~:(o.uio_oe) &: uio_ext));
  let probe n = List.Assoc.find_exn probes n ~equal:String.equal in
  { o; probe; obs }
;;

let port_flags (c : chip) pt =
  let nf = Js_asic.Tport.nflags in
  select (c.probe "p_flags") ((nf * pt) + nf - 1) (nf * pt)
;;

(* the port at a pin (chip pin numbers, as the default chip's ports): in
   a pin mux package (R5) the one the image allocates (Bhost pinmux) *)
let port_at (img : H.image) pin =
  match img.pinmux with
  | [] -> pin
  | l -> Option.value_exn ~message:(Printf.sprintf "no port at pin %d" pin) (List.find_map l ~f:(fun (p, q) -> if q = pin then Some p else None))
;;

let fault_flags (c : chip) (img : H.image) pin =
  let f = port_flags c (port_at img pin) in
  List.map Js_asic.Tport.[ fl_under; fl_over; fl_late ] ~f:(bit f) |> reduce ~f:( |: )
;;

let muxl sel = function
  | [ x ] -> x
  | l -> mux sel l
;;

(* ------------------------------------------------------------------ *)

type t =
  { name : string
  ; doc : string
  ; board : string
  ; prog : Jscore.Board.t (* a core board: Registry.multi *)
  ; setup : E2e.Rtl.t -> unit (* host calls before go *)
  ; depth : int
  ; covers : string (* what the depth covers *)
  ; build : H.image -> built
  }

let thread_of (img : H.image) inst = Option.value_exn (H.thread img inst)

let fifo_of (img : H.image) inst name =
  let th = thread_of img inst in
  let f = List.find_exn th.fifos ~f:(fun f -> String.equal f.f_name name) in
  List.find_exn img.chans ~f:(fun c -> c.ch = f.f_ch)
;;

let multi name = List.find_exn Jscore_boards.Registry.multi ~f:(fun (b : Jscore.Board.t) -> String.equal b.b_name name)
let uart_prog = multi "uart"
let tx_port = 8 (* uo[0] *)
let rx_port = 15 (* ui[0] *)

(* UART TX, the whole path from the host pins: after cycle 0 the host
   writes one SPI frame pushing [n] symbolic bytes into the transmitter's
   tx_data channel (its window, 2 bytes a word: Bhost push_ops), starting
   at any cycle; the transmitter (baud_divisor p, set in the setup, its
   POP already waiting) sends them. Claims: the line is n 8E1 characters
   (monitor: start, parity, stop, exact bit edges, idle high between),
   character j's byte the j-th byte pushed, none before the frame
   starts, the first start edge within [first] cycles of its start, each next one exactly 11p after the
   previous (back to back: the DSL's grid), no character before the frame
   ends nor after the n-th, no port fault, the thread running. *)
let uart_tx ~p ~n ~first =
  let tail = 3 * p in
  let frame = 2 + (4 * (24 + (16 * n))) + 5 in
  let build (img : H.image) =
    let ctx = new_ctx () in
    let ring = fifo_of img "transmitter" "tx_data" in
    let bytes = List.init n ~f:(fun j -> sym ctx (Printf.sprintf "byte%d" j) 8) in
    let cs_n, sclk, mosi, started, _finished =
      host_write ctx ~name:"host" ~addr:(H.window ring.ch) (List.concat_map bytes ~f:(fun b -> [ b; zero 8 ]))
    in
    let c =
      chip ctx img ~sym_init:(fun _ -> false) ~ui_ports:(free ctx "ui" 5) ~uio_ext:(free ctx "uio" 8)
        ~host:(cs_n, sclk, mosi) ()
    in
    let line = bit c.o.uo_out 0 in
    let valid, byte, start, (data, bi) = Uart_mon.monitor ctx ~name:"tx" ~p ~line in
    let nf = counter ctx ~w:4 valid in
    let ns = counter ctx ~w:4 start in
    let expect = muxl nf bytes in
    assert_ ctx "tx_byte_exact" ~:(valid &: (byte <>: mutate expect));
    (* each data bit as it is read (the same check, early: shallower
       counterexamples) *)
    assert_ ctx "tx_bit_exact" ~:(data &: (line <>: mux (select bi 2 0) (bits_lsb (mutate expect))));
    assert_ ctx "tx_no_extra_char" ~:(start &: (ns >=:. n));
    let fin = wire 1 in
    fin <== reg (espec ctx) (fin |: started);
    assert_ ctx "tx_no_char_before_frame" ~:(start &: ~:fin);
    let since_fin = reg_fb (espec ctx) ~width:12 ~f:(fun x -> mux2 (fin &: (x <>:. 4095)) (x +:. 1) x) in
    assert_ ctx (Printf.sprintf "tx_first_start_by_%d" first) ~:((since_fin ==:. first + 1) &: (ns ==:. 0));
    (* back to back: from one start edge to the next exactly 11p *)
    let since = reg_fb (espec ctx) ~width:12 ~f:(fun x -> mux2 start (one 12) (mux2 (x ==:. 4095) x (x +:. 1))) in
    assert_ ctx "tx_back_to_back"
      ~:((ns >=:. 1) &: (ns <:. n) &: ((start &: (since <>:. 11 * p)) |: (since >:. 11 * p)));
    assert_ ctx "tx_port_no_fault" ~:(fault_flags c img tx_port);
    assert_ ctx "tx_thread_running" (bit (c.probe "running") (thread_of img "transmitter").tid);
    cover ctx "tx_all_chars" (nf ==:. n);
    finish ctx
  in
  let setup t =
    E2e.Rtl.write t "transmitter" "baud_divisor" p;
    E2e.Rtl.start t "transmitter" "send_bytes"
  in
  { name = Printf.sprintf "uart_tx_p%d_n%d" p n
  ; doc = Printf.sprintf "uart board, transmitter: host SPI frame pushing %d symbolic bytes at any time, 8E1 at %d cycles a bit" n p
  ; board = "uart"
  ; prog = uart_prog
  ; setup
  ; depth = 0
  ; covers = Printf.sprintf "the frame at cycles 0..%d, all %d characters and %d idle cycles after" frame n tail
  ; build
  }
  |> fun t -> { t with depth = first + (n * 11 * p) + tail }
;;

(* UART RX: an adversarial 8E1 transmitter on ui[0] (Uart_mon.adversary: up
   to [n] characters, any gaps, free byte, parity and stop bit, drift
   +-dmax, optional 1-cycle glitches, 0/1-cycle synchroniser delay) and the
   receiver (baud_divisor p). Claims: the k-th word the receiver writes
   into its rx_data ring is the k-th character's (0 @ byte; 0x101 bad
   parity; 0x102 bad stop: frames.ml), written within [lmax] cycles of the
   start of that character's stop bit and only after it (no phantom
   word), into ring slot base + k; no port fault; the receive stays armed
   (the port busy) and the thread running. *)
let uart_rx ?(brk = 2 * 16) ?(tag = "") ~p ~n ~dmax ~glitches ~lmax ~gap () =
  let build (img : H.image) =
    let ctx = new_ctx () in
    let ring = fifo_of img "receiver" "rx_data" in
    let g = dmax + 2 in
    let pad, stop_begin, word =
      Uart_mon.adversary ctx ~name:"rx" ~p ~dmax ~glitches ~w0:((p / 2) - g) ~w1:((p / 2) + g) ~brk ~frames:n
    in
    let c =
      chip ctx img ~sym_init:(fun _ -> false) ~ui_ports:(free ctx "ui_hi" 4 @: pad) ~uio_ext:(free ctx "uio" 8) ()
    in
    let a = Option.value_exn c.obs.a in
    let push = a.wen &: (a.addr >=:. ring.base) &: (a.addr <:. ring.base + ring.size) in
    let np = counter ctx ~w:4 push in
    (* characters whose stop bit has begun, and each one's word *)
    let nsent = counter ctx ~w:4 stop_begin in
    let exp = List.init n ~f:(fun k -> reg (espec ctx) ~enable:(stop_begin &: (nsent ==:. k)) word) in
    let want = mutate (uresize (muxl np exp) 16) in
    List.iter [ "push", push; "din", a.din; "want", want; "np", np; "nsent", nsent; "pad", pad; "stop", stop_begin ] ~f:(fun (n, x) -> ignore (x -- ("dbg_" ^ n) : Signal.t));
    assert_ ctx "rx_word_exact" ~:(push &: (a.din <>: want) &: (np <:. n));
    assert_ ctx "rx_no_phantom_word" ~:(push &: (np >=: nsent));
    assert_ ctx "rx_slot" ~:(push &: (a.addr <>: (of_int ~width:10 ring.base +: uresize np 10)));
    let age = reg_fb (espec ctx) ~width:10 ~f:(fun x -> mux2 (push |: (nsent ==: np)) (zero 10) (x +:. 1)) in
    assert_ ctx (Printf.sprintf "rx_word_within_%d" lmax) (age <:. lmax);
    assert_ ctx "rx_port_no_fault" ~:(fault_flags c img rx_port);
    assert_ ctx "rx_thread_running" (bit (c.probe "running") (thread_of img "receiver").tid);
    cover ctx "rx_all_words" (np ==:. n);
    finish ctx
  in
  let setup t =
    E2e.Rtl.write t "receiver" "baud_divisor" p;
    E2e.Rtl.start t "receiver" "receive_bytes"
  in
  { name = Printf.sprintf "uart_rx_p%d_n%d_d%d%s%s" p n dmax (if glitches then "_g" else "") tag
  ; doc =
      Printf.sprintf
        "uart board, receiver: %d adversarial 8E1 characters at %d cycles a bit, drift +-%d%s, %d idle after a 0 stop bit"
        n
        p
        dmax
        (if glitches then ", 1-cycle glitches" else "")
        brk
  ; board = "uart"
  ; prog = uart_prog
  ; setup
  ; depth = gap + (n * (11 * p + (2 * dmax))) + brk + lmax
  ; covers = Printf.sprintf "%d characters whose first starts by cycle %d (any later gaps that fit), each word checked" n gap
  ; build
  }
;;

(* SPI target (spi_pair board, target 1 alone: sck ui0, mosi ui1, cs_n
   ui2, miso uio0; target 2 deselected, not started): an adversarial mode-0
   controller (Spi_mon.controller) and [r] symbolic words in read_data.
   Claims (frames.ml Spi.target): byte 0 of a transfer is the command (bit
   7: read); in a write each whole data byte b gives the host word
   cmd @ b, the k-th such word the k-th the chip writes into its writes
   ring (at slot base + k, within [lmax] cycles of the byte's last rise,
   never before it); MISO released (not driven) at every rise of the
   command byte and of a write; in a read every data bit sampled at a rise
   is driven and is the bit (MSB first) of the read_data word the target
   of read_data word k for the transfer's data byte k (the first transfer:
   later ones start from a word that depends on where CS rose, one may be
   popped ahead, frames.ml); MISO released [rel] cycles after CS rises;
   no port fault; the thread running. *)
let spi_target ?(tag = "") ?(reads_only = false) ?(rel = 12) ~hmin ~csetup ~setup:su ~hold ~csgap ~r ~lmax ~depth () =
  let inst = "spi_target" in
  let build (img : H.image) =
    let ctx = new_ctx () in
    let rd_ring = fifo_of img inst "read_data" in
    let wr_ring = fifo_of img inst "writes" in
    let rd_ch = (List.find_exn (thread_of img inst).fifos ~f:(fun f -> String.equal f.f_name "read_data")).f_ch in
    let words = List.init r ~f:(fun j -> rd_ring.base + j) in
    (* a read-only controller: MOSI is 1 until a transfer's first rise *)
    let force = wire 1 in
    let m = Spi_mon.controller ~force_one:force ctx ~name:"spi" ~hmin ~csetup ~setup:su ~hold ~csgap in
    let c =
      chip
        ctx
        img
        ~sym_init:(List.mem words ~equal:Int.equal)
        ~ui_ports:(concat_msb [ vdd; vdd; m.pad_cs_n; m.pad_mosi; m.pad_sck ])
        ~uio_ext:(free ctx "uio" 8 |: of_int ~width:8 1)
        ()
    in
    let s = espec ctx in
    let oe = bit c.o.uio_oe 0 in
    let miso = mux2 oe (bit c.o.uio_out 0) vdd in
    (* the controller's view: bits of the transfer *)
    let nbit = wire 8 in
    nbit <== reg s (mux2 m.cs_fall (zero 8) (mux2 (m.rise &: (nbit <>:. 255)) (nbit +:. 1) nbit));
    let pos = sel_bottom nbit 3 in
    let first_byte = nbit <:. 8 in
    let sh = wire 8 in
    let byte = select sh 6 0 @: m.mosi in
    sh <== reg s (mux2 m.rise byte sh);
    let cmd = reg s ~enable:(m.rise &: (nbit ==:. 7)) byte in
    let rd = msb cmd in
    force <== if reads_only then nbit ==:. 0 else gnd;
    let data_done = m.rise &: (pos ==:. 7) &: ~:first_byte in
    let wr_done = data_done &: ~:rd in
    (* host words expected from writes *)
    let ne = counter ctx ~w:4 wr_done in
    let nmax = 8 in
    let exp = List.init nmax ~f:(fun k -> reg s ~enable:(wr_done &: (ne ==:. k)) (cmd @: byte)) in
    let a = Option.value_exn c.obs.a in
    let push = a.wen &: (a.addr >=:. wr_ring.base) &: (a.addr <:. wr_ring.base + wr_ring.size) in
    let np = counter ctx ~w:4 push in
    assert_ ctx "spi_write_word_exact" ~:(push &: (np <:. nmax) &: (a.din <>: mutate (muxl (sel_bottom np 3) exp)));
    assert_ ctx "spi_no_phantom_write" ~:(push &: (np >=: ne));
    assert_ ctx "spi_write_slot" ~:(push &: (a.addr <>: (of_int ~width:10 wr_ring.base +: uresize np 10)));
    let age = reg_fb s ~width:10 ~f:(fun x -> mux2 (push |: (ne ==: np)) (zero 10) (x +:. 1)) in
    assert_ ctx (Printf.sprintf "spi_write_within_%d" lmax) (age <:. lmax);
    (* MISO *)
    assert_ ctx "spi_miso_released_in_command" ~:(m.rise &: first_byte &: oe);
    assert_ ctx "spi_miso_released_in_write" ~:(m.rise &: ~:first_byte &: ~:rd &: oe);
    let pop = c.probe "t_pop" &: (c.probe "t_ch" ==:. rd_ch) in
    let npop = counter ctx ~w:4 pop in
    (* the first transfer's data bytes are the read words in order: data
       byte k (k = nbit / 8 - 1) is ring word k. (Later transfers start
       from a word that depends on where CS rose: one may be popped ahead,
       frames.ml; they are checked for faults and MISO release only.) *)
    let ntr = counter ctx ~w:4 m.cs_fall in
    let k = select nbit 7 3 -:. 1 in
    let word = muxl (sel_bottom k 3) (List.init 8 ~f:(fun j -> if j < r then cell c.obs (rd_ring.base + j) else zero 16)) in
    let want = mutate (mux (~:pos) (bits_lsb (select word 7 0))) in
    let rd_bit = m.rise &: ~:first_byte &: rd in
    let first_tr = ntr ==:. 1 in
    assert_ ctx "spi_miso_driven_in_read" ~:(rd_bit &: ~:oe);
    assert_ ctx "spi_miso_read_bit" ~:(rd_bit &: first_tr &: (k <:. r) &: (miso <>: want));
    assert_ ctx "spi_read_words_suffice" (npop <=:. r);
    (* deselected, MISO is released within [rel] cycles of CS rising (the
       bus is shared: spi_pair's other target) *)
    let since_rise = reg_fb s ~width:8 ~f:(fun x -> mux2 m.cs_fall (zero 8) (mux2 (m.cs_rise |: (x <>:. 0 &: (x <>:. 255))) (x +:. 1) x)) in
    assert_ ctx (Printf.sprintf "spi_miso_released_%d_after_cs" rel) ~:(m.cs_n &: (since_rise >=:. rel) &: oe);
    List.iter [ "sck", m.pad_sck; "mosi", m.pad_mosi; "csn", m.pad_cs_n; "oe", oe; "miso", miso; "rise", m.rise; "pop", pop; "push", push; "din", a.din ] ~f:(fun (n, x) -> ignore (x -- ("dbg_" ^ n) : Signal.t));
    (* the pins that are ports (R5: a pin clocked by a clock net alone, SCK, has none) *)
    let is_port pin = List.is_empty img.pinmux || List.exists img.pinmux ~f:(fun (_, q) -> q = pin) in
    List.iter (List.filter [ 0; 15; 16 ] ~f:is_port) ~f:(fun pt -> assert_ ctx (Printf.sprintf "spi_port%d_no_fault" pt) ~:(fault_flags c img pt));
    assert_ ctx "spi_thread_running" (bit (c.probe "running") (thread_of img inst).tid);
    cover ctx "spi_write_word" (np ==:. 2);
    cover ctx "spi_read_2_bytes" (rd_bit &: first_tr &: (k ==:. 1) &: (pos ==:. 7));
    finish ctx
  in
  let setup t =
    for j = 0 to r - 1 do
      E2e.Rtl.push t inst "read_data" (0xA0 + j)
    done;
    E2e.Rtl.start t inst "serve"
  in
  { name = Printf.sprintf "spi_target%s_h%d_c%d_s%d_h%d_g%d_r%d%s" (if reads_only then "_rd" else "") hmin csetup su hold csgap rel tag
  ; doc =
      Printf.sprintf
        "spi_pair board, target 1: adversarial mode-0 controller%s (each SCK level >= %d cycles, CS fall to first rise >= %d, MOSI setup %d hold %d, CS high >= %d), %d symbolic read words"
        (if reads_only then " (read commands only)" else "") hmin csetup su hold csgap r
  ; board = "spi_pair"
  ; prog = multi "spi_pair"
  ; setup
  ; depth
  ; covers = Printf.sprintf "%d cycles: at full speed a %d-bit stream" depth (depth / (2 * hmin))
  ; build
  }
;;

let all =
  [ uart_tx ~p:16 ~n:2 ~first:200
  ; uart_rx ~p:16 ~n:2 ~dmax:2 ~glitches:false ~lmax:96 ~gap:16 ()
  ; uart_rx ~p:16 ~n:2 ~dmax:2 ~glitches:true ~lmax:96 ~gap:16 ()
    (* README finding 1 (fixed in the compiler, r4-chip2) *)
  ; uart_rx ~p:16 ~n:2 ~dmax:0 ~glitches:false ~lmax:96 ~gap:16 ~brk:8 ~tag:"_brk8" ()
    (* r4-chip2: one character, for a bound to the full depth *)
  ; uart_rx ~p:16 ~n:1 ~dmax:0 ~glitches:false ~lmax:96 ~gap:16 ~brk:8 ()
  ; uart_rx ~p:16 ~n:1 ~dmax:2 ~glitches:false ~lmax:96 ~gap:16 ~brk:8 ()
  ; spi_target ~reads_only:true ~rel:40 ~hmin:6 ~csetup:20 ~setup:2 ~hold:2 ~csgap:40 ~r:8 ~lmax:64 ~depth:400 ()
    (* expected to FAIL: README findings 2-3 (flow.md: spi_target's
       writes, the trailing release) *)
  ; spi_target ~reads_only:true ~rel:12 ~hmin:6 ~csetup:20 ~setup:2 ~hold:2 ~csgap:40 ~r:8 ~lmax:64 ~depth:400 ()
  ; spi_target ~rel:40 ~hmin:6 ~csetup:20 ~setup:2 ~hold:2 ~csgap:40 ~r:8 ~lmax:64 ~depth:400 ()
  ]
;;
