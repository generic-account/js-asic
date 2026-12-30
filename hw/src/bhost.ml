(* Program image and host protocol of the barrel chip (bchip.ml).
   Interface version [version] = 13 (2: ISA A rev 2's port per pin: the
   port binding is the thread line -> chip ports map; clock nets, pin
   drivers and the boot program. 3: pin drivers 1 + j, the shared clock of
   clock nets 2j and 2j + 1, and 3, of all four; 4: each entry's first
   start, its pre-run and its ready cycle; 5: the condition unit's entries
   replace the nets, ISA A rev 3 (Bisa 3), cond ctl's tick select; 6: go
   first clears the condition unit's counts and fired bits; the boot
   leaves thread 0 idle; 7 was used twice, by two round-4 branches, and
   never released; 8 merges both: the ready cycle is counted at the
   chip's one issue rule (variant C; A and B deleted; it was A's), and
   chip packages (hw/pkg/pkg.ml): the image names its package (pkg), and
   in a pin mux package each port's pin (pinmux, loaded into bchip's mux
   registers); a 1P package's host keeps [host_gap] (section 2). The
   default package's image has no pinmux record; 9: the chip ID, a
   read-only register (bchip 0x32E0: the package and the interface
   versions), recorded in the image (id) and checked by the host before
   it loads); 10: the line coder's bank (bank, packages with coder
   ports), loaded at 0x3300 + 2r); 11: rings are powers of two (bchan.ml):
   a chan record's size is 2^k words, its base a multiple of the size, and
   the load writes k (0x3102 + 8ch), not the size; the package's channel
   count (Chip_pkg channels: 6 at C and R5) bounds the channel numbers);
   12 (r5 W3): the chip is package R5 (tport 5: no Manchester mode or
   code table, x9 until, OUT raw words; Bisa 7), so an image's port
   registers and pin needs are tport 5's (the "coder" need: x15);
   13 (r5 W3b, chip tokens yield and hsnap of C and R5): with yield no
   slot entry is kept empty when the image shows a free data SRAM cycle in
   every 8, and with hsnap a 16-bit value read low byte then high in one
   frame is untorn (section 2)).
   The
   owner of both: this file. Writers:
   compile/barrel_image.ml (jsc -target barrel-a -emit DIR). Readers: the
   e2e harness (e2e/), a board-side host driver.

   ==== 1. The image ====
   What a host loads into the chip to run one board (or combo):
     prog        program SRAM words from address 0 (ISA A, hw/src/bisa.ml;
                 at most 2^Barrel.prog_abits)
     data        data SRAM initial words, (word address, words) runs: the
                 pages' initial values and the LDX tables
     slots       the slot table: 8 entries, a thread or -1
     threads     per thread: its instance, data page (LD/ST base = 16 x
                 page), transaction entry PCs, each entry's first start
                 (below), host-visible words (params,
                 results, vars: each 16-bit word's page offset, low word
                 first), host FIFOs (chip channel, width, direction), and
                 its port binding (the thread's line k -> its chip ports;
                 the code names chip ports itself, one port per pin)
     chans       the chip channels' rings: (channel, SRAM base, size); the
                 size a power of two (1..1024), the base a multiple of it
                 (version 11)
     polys       the CRC table: entries 0..3, (width, poly MSB-aligned in
                 32 bits: the IR's poly << (32 - width), the CRC op's form)
     conds       the condition unit's entries (bchip.ml, cond.ml section
                 3; version 3: ctl's tick select ts 6:5): entry k's
                 src, lut, ctl and thr words, loaded by the
                 host before the threads start (net k = entry k, k < 4)
     cknets      clock net k -> the data port whose clock out drives it
     pindrv      pin p -> its driver (bchip 0x3220 + p: 4 + k clock net k;
                 1 + j the shared clock of clock nets 2j and 2j + 1, 3
                 of all four: a clock pin data ports clock in turn)
     pkg         (version 8) the chip package the image is for (CHIP_PKG);
                 a reader refuses an image of another package
     id          (version 9) the chip ID the image is for ([chip_id]):
                 the package's number and the Bhost, Bisa, Tport and Cond
                 versions; the host compares it with the chip's (id below)
     pinmux      (version 8, pin mux packages) port k -> its pin (chip
                 pin numbers, as the default chip's ports: uio[k] = k,
                 uo[k] = 8 + k, ui[k] = 15 + k). The image builder
                 allocates a port to every pin the code uses as one (its
                 port ops, RDP, port and pin event sources, boot, clock
                 out); the code, cknets and ports below are in port
                 numbers, pindrv and conds in pins. A pin with no port
                 (or clocked by a clock net alone) has none.
     bank        (version 10, packages with coder ports) the line coder's
                 bank: row r's word (Linecoder.row_word ~sb, 13 bits at R =
                 8; Linecoder.pack and bank_words give them); rows not
                 listed are 0. A port's coder config is not here: it is
                 its x15 (tport.ml section 7), a PCFG in the thread's line
                 setup, as every other port register
     boot        the boot program's PC: each port's idle level (mode idle
                 bits, clock-out's clock idle), then DONE
     first       per thread and entry, for a start before go (section 2):
                 [pre] the PC of the pre-run (the entry's line setup up to
                 its first port item: PCFG, LD, LDI, ALU ops that do not
                 depend on the POPs, holds and other ops before them,
                 then DONE) or none;
                 [ready_pc] where the thread starts after it (the entry's
                 other ops up to that item, then a JMP to it; or the
                 entry itself); [ready] the cycles from cycle 0 by which
                 the thread's first port item (OUT, IN, AT, DRV,
                 INC), WAIT or timer op (ADDT, SETT, TIME: what its
                 timing counts from) has reached its port: the compiler's
                 count (its first op in X one cycle after its first slot
                 table entry, then the issue rule at the thread's
                 slots, the latest path, plus the pipe: exact at 1, 2,
                 4, 8 slots, an upper bound at others), given the thread's
                 host data are there (pushes before go).
   Chip ports (bchip.ml): 0..7 = uio[0..7], 8..14 = uo[0..6], 15..19 =
   ui[0..4]; ui[5..7] and uo[7] are the host SPI. [port_of_phys] maps the
   IR's pin index (ui 0..7 = 0..7, uo = 8..15, uio = 16..23).

   Text form ([to_string] / [of_string]): one record per line, fields
   separated by spaces, numbers in decimal unless noted:
     js-asic-image <version>
     board <name>
     prog <addr> <hex32> ...          (up to 8 words a line)
     data <addr> <hex16> ...
     slots <e0> .. <e7>               (- for none)
     poly <k> <width> <hex poly>
     cond <k> <hex src> <hex lut> <hex ctl> <thr>
     cknet <k> <chip port>
     pindrv <pin> <driver>
     pkg <name>                       (version 8)
     id <b0>,<b1>,...                 (version 9: the chip ID, section 2)
     pinmux <port> <pin>              (version 8)
     bank <r> <hex row>               (version 10)
     boot <pc>
     chan <ch> <base> <size>
     thread <tid> <instance> <process> <page> <slots>
     entry <tid> <transaction> <pc>
     first <tid> <transaction> <pre pc|-> <ready pc> <ready cycles>
     reg <tid> <param|result|var> <name> <width> <off0>,<off1>,...
     fifo <tid> <name> <ch> <width> <depth> <to_host|from_host> <packed|plain>
     port <tid> <k> <chip port>,...
     gap <text>                       (what the image lacks, see 3)
   Unknown record kinds are an error; a reader of version v accepts only v.
   Version 1 and 2 images (thread ports, no boot; no first) are not
   accepted.

   ==== 2. The host protocol (over the SPI of host_spi.ml) ====
   Frames: mode 0, [cmd, addr_hi, addr_lo] then bytes (host_spi.ml;
   Host_spi_model builds the bits). Every operation below is a list of
   frames ([op]): Write (addr, bytes) or Read (addr, n); the register map
   is barrel.ml's, bchan.ml's and bchip.ml's.
     id          (version 9) before the load: read [chip_id]'s length of
                 bytes at 0x32E0 (bchip's read-only ID register) and
                 refuse the image unless they are its id ([check_id])
     load        program words: 0x0000 + 4a, 4 bytes little endian (byte 3
                 commits; the word goes in at the first cycle with no
                 issue: the loader writes the program before any thread runs);
                 data words: 0x2000 + 2w, low byte then high (the high
                 byte writes); rings: 0x3100 + 8ch (base, 16 bits little
                 endian, then k = log2 size at +2: writing them empties
                 the ring); CRC
                 table: 0x3050 + 4k (4 bytes, little endian); pages: 0x3040
                 + t; cond entries: 0x3280 + 8k + 2f (field f: src, lut,
                 ctl, thr; low byte then high, which commits; a field of 0
                 is not written: reset is 0); clock nets: 0x3210 + k; pin
                 drivers: 0x3220 + p; pin mux (version 8): port k's pin at
                 0x3240 + k, and each drivable pin q (q < 15) with a port
                 0x3260 + q <- 1 + its port (bank, version 10: row r at
                 0x3300 + 2r, low byte then high, which commits; rows of 0
                 not written);
                 0x3260 + q <- 1 + its port (0, the reset: no port, the pin
                 released and low)
     boot        (if the image has one) thread 0 runs the boot program:
                 start 0 at boot, the slot table all thread 0 and go;
                 poll its status until done; then an empty slot table and
                 go, and wait for it to apply (a slot-0 cycle). The ports
                 now sit at their lines' idle levels; the boot is over
                 before cycle 0 (the go below). Then thread 0 is started
                 and stopped ([unboot_ops]; version 6): no thread issues
                 under the empty table, and its status reads idle again,
                 not the boot's done (an instance on thread 0 that is
                 never started reads idle, as in the interpreter)
     start       0x3010 + 4t <- PC low, 0x3011 + 4t <- PC high: thread t
                 runs from PC (sets running, clears done / failed / ~on;
                 keeps its registers, flags and T)
     first       for each thread started before go, after every host call
                 made before go (params, pushes, starts): if its entry has
                 a pre-run, the thread runs it alone (start at pre, the
                 slot table all t and go, poll until done, an empty table
                 and go, wait for it to apply); then start it at ready_pc.
                 Its line setup is then done before cycle 0, and its
                 first item reaches the port by its ready cycle. A start
                 after go runs the entry itself (no pre-run).
     go          a CLR of every cond entry's fired bit and counter (0x32C0
                 <- 0xFFFF: a [stable] counts from here, as the
                 interpreter's from reset, not from the load), the slot
                 table: 0x3000..0x3003 (entry = 8 | thread, two a
                 byte, low nibble first), then 0x3004 <- 1: applied whole at
                 the next slot-0 cycle. Threads started while the table is
                 empty do not issue, so start-all-then-go starts every thread
                 in the same cycle: the loader's order is load, boot,
                 params / pushes / start ..., first, go. Before the
                 table, go clears every cond entry's fired bit and count
                 (CLR 0xFFFF at 0x32C0, [clear_conds_ops]; version 6):
                 the condition unit counts from the cycles before go
                 otherwise (the load, the boot, the first starts), and a
                 [stable] whose pin held its level there (a clock that
                 starts with the board: i2s's clock_stopped) has already
                 fired when its thread arms it. The interpreter's
                 [stable]s count from its cycle 0, when its processes
                 start; the chip's from go (the board's ready cycle
                 earlier).
     ready       a board's ready cycle: the largest [ready] of the threads
                 started before go. A bench must not drive a line its
                 receiver must see before it (the e2e holds the bench's
                 levels until then and takes it as the RTL's cycle 0:
                 docs/flow.md section 3).
     stop        0x3012 + 4t <- 0
     status      read 0x3010 + 4t: bit 0 running, 1 done, 2 failed; 0x3011 +
                 4t: the FAIL code (255: an undefined opcode, Bisa.fail_undef;
                 the program never FAILs with 255)
     write/read  a param / result / var word: data SRAM word 16 page + off
                 (0x2000 + 2w, 2 bytes)
     push        from_host FIFO: the channel window 0x4000 + 0x100 ch, 2
                 bytes a 16-bit ring word (low, high: the high byte pushes);
                 a value of w bits is ceil(w/16) ring words, low word first;
                 a packed FIFO (w <= 8, its code moves pairs) holds two
                 values a ring word, the first in the low byte.
                 The host checks room first (count, 0x3104 + 8ch, against
                 the ring size): a push into a full ring is dropped
     pop         to_host FIFO: count (0x3104 + 8ch); if >= the value's ring
                 words, read 2 bytes per word from the window (the odd byte
                 pops)
   Times: a frame of n bytes takes 8 n + 3 SPI clocks + framing; the
   harness runs SPI at 4 chip cycles per clock (15 MHz at 60 MHz).
   1P packages (one-port data SRAM, bchip.ml "1P"): the host's data SRAM
   and channel window accesses take cycles the threads leave free, and
   the image keeps a slot table entry empty, so one comes every 8 cycles
   at the latest. With chip token yield (version 13) a blocked thread
   request leaves the port free too, and the image keeps no entry empty
   when the builder shows a free cycle in every 8 from the code
   (Chip_pkg.Issue_rule.Yield; else it keeps one). The host waits for
   them: after each byte of a frame it holds sclk low [host_gap] chip
   cycles (16) more before the next byte. A word write then lands, and a
   read's next word is buffered, before the host's next byte (a read byte
   of a word not yet buffered shows the word buffered before).
   Multi-byte reads (version 13, chip token hsnap; host_spi.ml [snap]): a
   16-bit value that changes (a channel's count, a cond stamp or counter,
   a data SRAM or window word) read low byte, then high byte, in one
   incrementing frame: the high byte is the one of the low byte's cycle
   (an 8-flop snapshot), so the pair is untorn. Without hsnap the bytes
   are read at different cycles; a host reads twice until it agrees.

   ==== 3. Gaps (version 6) ====
   The image records what the compiler gives; the builder adds a gap line
   for what the chip cannot take yet:
   - copies (Ir.copy): bchip has no copy path. *)

let pkg = Chip_pkg.Pkg.current
let version = 13

(* section 2, the chip ID (version 9): what bchip's read-only ID register
   answers at [id_addr] + k, byte k: the package (Chip_pkg.Pkg.id), then
   the versions of the interfaces the chip implements: this host protocol,
   the ISA, the port interface and the condition unit. The image records
   the ID it was built for (record "id"); the host reads the chip's and
   refuses to load on a difference ([check_id]) *)
let chip_id = [ Chip_pkg.Pkg.id pkg; version; Bisa.version; Tport.version; Cond.version ]

(* section 2: the host's extra sclk-low cycles after each byte (1P packages) *)
let host_gap = Host_spi_model.host_gap

(* ---------------- Image ---------------- *)

type reg_kind = Param | Result | Var

type reg = { r_name : string; r_kind : reg_kind; r_width : int; r_offs : int list (* page offset of each 16-bit word, low first *) }
type fifo = { f_name : string; f_ch : int; f_width : int; f_depth : int; f_to_host : bool; f_packed : bool (* two values a ring word *) }

(* an entry's first start (section 1 "first", section 2) *)
type first = { pre : int option; ready_pc : int; ready : int }

type thread = {
  tid : int;
  inst : string;
  process : string;
  page : int;
  t_slots : int;
  entries : (string * int) list;
  firsts : (string * first) list; (* per entry *)
  regs : reg list;
  fifos : fifo list;
  ports : (int * int list) list; (* thread port k -> chip ports *)
}

type chan = { ch : int; base : int; size : int }

type image = {
  board : string;
  prog : int array;
  data : (int * int array) list;
  slot_table : int array; (* 8 *)
  threads : thread list;
  chans : chan list;
  polys : (int * int) list; (* entry k = List.nth *)
  conds : (int * int * int * int) list; (* entry k = List.nth: src, lut, ctl, thr *)
  cknets : int list; (* clock net k -> data port *)
  pindrv : (int * int) list; (* pin -> driver *)
  boot : int option; (* the boot program's PC *)
  pinmux : (int * int) list; (* version 8, pin mux packages: port -> its pin *)
  chip_id : int list; (* version 9: the chip ID the image is for ([chip_id] when built) *)
  bank : int list; (* version 10: the coder bank, row r = List.nth (Linecoder.bank_words) *)
  gaps : string list;
}

let words_of_width w = (w + 15) / 16
let page_words = 16

(* the IR's pin index (ui 0..7, uo 8..15, uio 16..23) -> chip port *)
let port_of_phys i = if i >= 16 then Some (i - 16) else if i >= 8 then (if i - 8 < 7 then Some (8 + (i - 8)) else None) else if i < 5 then Some (15 + i) else None

let phys_of_port p = if p < 8 then 16 + p else if p < 15 then 8 + (p - 8) else p - 15

let thread img name = List.find_opt (fun t -> t.inst = name) img.threads

(* ---------------- Text form ---------------- *)

let kind_name = function Param -> "param" | Result -> "result" | Var -> "var"
let kind_of = function "param" -> Param | "result" -> Result | "var" -> Var | s -> failwith ("Bhost: reg kind " ^ s)

let to_string img =
  let b = Buffer.create 4096 in
  let pr fmt = Printf.bprintf b fmt in
  pr "js-asic-image %d\n" version;
  pr "board %s\n" (String.map (fun c -> if c = ' ' then '_' else c) img.board);
  let runs tag fmt (a0 : int) (ws : int array) =
    Array.iteri
      (fun i w ->
        if i mod 8 = 0 then (if i > 0 then pr "\n"; pr "%s %d" tag (a0 + i));
        pr " %s" (fmt w))
      ws;
    if Array.length ws > 0 then pr "\n"
  in
  runs "prog" (Printf.sprintf "%08x") 0 img.prog;
  List.iter (fun (a, ws) -> runs "data" (Printf.sprintf "%04x") a ws) img.data;
  pr "slots %s\n" (String.concat " " (Array.to_list (Array.map (fun e -> if e < 0 then "-" else string_of_int e) img.slot_table)));
  List.iteri (fun k (w, p) -> pr "poly %d %d %x\n" k w p) img.polys;
  List.iteri (fun k (a, l, c, t) -> pr "cond %d %x %x %x %d\n" k a l c t) img.conds;
  List.iteri (fun k p -> pr "cknet %d %d\n" k p) img.cknets;
  List.iter (fun (p, v) -> pr "pindrv %d %d\n" p v) img.pindrv;
  pr "pkg %s\n" pkg.name;
  pr "id %s\n" (String.concat "," (List.map string_of_int img.chip_id));
  List.iter (fun (p, q) -> pr "pinmux %d %d\n" p q) img.pinmux;
  List.iteri (fun r w -> if w <> 0 then pr "bank %d %x\n" r w) img.bank;
  Option.iter (fun pc -> pr "boot %d\n" pc) img.boot;
  List.iter (fun c -> pr "chan %d %d %d\n" c.ch c.base c.size) img.chans;
  List.iter
    (fun t ->
      pr "thread %d %s %s %d %d\n" t.tid t.inst t.process t.page t.t_slots;
      List.iter (fun (n, pc) -> pr "entry %d %s %d\n" t.tid n pc) t.entries;
      List.iter (fun (n, f) -> pr "first %d %s %s %d %d\n" t.tid n (match f.pre with Some p -> string_of_int p | None -> "-") f.ready_pc f.ready) t.firsts;
      List.iter (fun r -> pr "reg %d %s %s %d %s\n" t.tid (kind_name r.r_kind) r.r_name r.r_width (String.concat "," (List.map string_of_int r.r_offs))) t.regs;
      List.iter (fun f -> pr "fifo %d %s %d %d %d %s %s\n" t.tid f.f_name f.f_ch f.f_width f.f_depth (if f.f_to_host then "to_host" else "from_host") (if f.f_packed then "packed" else "plain")) t.fifos;
      List.iter (fun (k, ps) -> pr "port %d %d %s\n" t.tid k (String.concat "," (List.map string_of_int ps))) t.ports)
    img.threads;
  List.iter (fun g -> pr "gap %s\n" g) img.gaps;
  Buffer.contents b

let of_string s =
  let lines = String.split_on_char '\n' s |> List.filter (fun l -> String.trim l <> "") in
  let words l = String.split_on_char ' ' (String.trim l) |> List.filter (( <> ) "") in
  let ints l = List.map int_of_string l in
  let csv s = if s = "" then [] else ints (String.split_on_char ',' s) in
  let hex h = int_of_string ("0x" ^ h) in
  (match lines with
  | l :: _ -> (match words l with [ "js-asic-image"; v ] when int_of_string v = version -> () | _ -> failwith (Printf.sprintf "Bhost.of_string: not a version-%d image" version))
  | [] -> failwith "Bhost.of_string: empty");
  let board = ref "" and prog = Hashtbl.create 1024 and data = ref [] and slots = ref (Array.make 8 (-1)) in
  let polys = ref [] and conds = ref [] and chans = ref [] and threads = ref [] and gaps = ref [] in
  let cknets = ref [] and pindrv = ref [] and boot = ref None and pinmux = ref [] and chip_id = ref None and bank = ref [] in
  let upd tid f = threads := List.map (fun t -> if t.tid = tid then f t else t) !threads in
  List.iteri
    (fun i l ->
      if i > 0 then
        match words l with
        | [ "board"; b ] -> board := b
        | "prog" :: a :: ws -> List.iteri (fun j w -> Hashtbl.replace prog (int_of_string a + j) (hex w)) ws
        | "data" :: a :: ws -> data := (int_of_string a, Array.of_list (List.map hex ws)) :: !data
        | "slots" :: es -> slots := Array.of_list (List.map (fun e -> if e = "-" then -1 else int_of_string e) es)
        | [ "poly"; _; w; p ] -> polys := (int_of_string w, hex p) :: !polys
        | [ "cond"; _; a; l; c; t ] -> conds := (hex a, hex l, hex c, int_of_string t) :: !conds
        | [ "cknet"; _; p ] -> cknets := int_of_string p :: !cknets
        | [ "pindrv"; p; v ] -> pindrv := (int_of_string p, int_of_string v) :: !pindrv
        | [ "boot"; pc ] -> boot := Some (int_of_string pc)
        | [ "id"; ids ] -> chip_id := Some (csv ids)
        | [ "pkg"; n ] ->
            if n <> pkg.name then failwith (Printf.sprintf "Bhost.of_string: an image for package %s; this chip is %s (CHIP_PKG)" n pkg.name)
        | [ "pinmux"; p; q ] -> pinmux := (int_of_string p, int_of_string q) :: !pinmux
        | [ "bank"; r; w ] -> bank := (int_of_string r, hex w) :: !bank
        | [ "chan"; c; b; z ] -> chans := { ch = int_of_string c; base = int_of_string b; size = int_of_string z } :: !chans
        | [ "thread"; t; inst; process; page; sl ] ->
            threads := !threads @ [ { tid = int_of_string t; inst; process; page = int_of_string page; t_slots = int_of_string sl; entries = []; firsts = []; regs = []; fifos = []; ports = [] } ]
        | [ "entry"; t; n; pc ] -> upd (int_of_string t) (fun x -> { x with entries = x.entries @ [ (n, int_of_string pc) ] })
        | [ "first"; t; n; pre; rpc; rdy ] ->
            let f = { pre = (if pre = "-" then None else Some (int_of_string pre)); ready_pc = int_of_string rpc; ready = int_of_string rdy } in
            upd (int_of_string t) (fun x -> { x with firsts = x.firsts @ [ (n, f) ] })
        | [ "reg"; t; k; n; w; offs ] -> upd (int_of_string t) (fun x -> { x with regs = x.regs @ [ { r_name = n; r_kind = kind_of k; r_width = int_of_string w; r_offs = csv offs } ] })
        | [ "reg"; t; k; n; w ] -> upd (int_of_string t) (fun x -> { x with regs = x.regs @ [ { r_name = n; r_kind = kind_of k; r_width = int_of_string w; r_offs = [] } ] })
        | [ "fifo"; t; n; c; w; d; dir; pk ] ->
            upd (int_of_string t) (fun x ->
                { x with fifos = x.fifos @ [ { f_name = n; f_ch = int_of_string c; f_width = int_of_string w; f_depth = int_of_string d; f_to_host = dir = "to_host"; f_packed = pk = "packed" } ] })
        | [ "port"; t; k; ps ] -> upd (int_of_string t) (fun x -> { x with ports = x.ports @ [ (int_of_string k, csv ps) ] })
        | "gap" :: rest -> gaps := String.concat " " rest :: !gaps
        | _ -> failwith ("Bhost.of_string: line " ^ string_of_int (i + 1) ^ ": " ^ l))
    lines;
  let n = Hashtbl.fold (fun a _ m -> max m (a + 1)) prog 0 in
  {
    board = !board;
    prog = Array.init n (fun a -> Option.value ~default:0 (Hashtbl.find_opt prog a));
    data = List.rev !data;
    slot_table = !slots;
    threads = !threads;
    chans = List.rev !chans;
    polys = List.rev !polys;
    conds = List.rev !conds;
    cknets = List.rev !cknets;
    pindrv = List.rev !pindrv;
    boot = !boot;
    pinmux = List.rev !pinmux;
    chip_id = (match !chip_id with Some l -> l | None -> failwith "Bhost.of_string: no id record");
    bank = (let n = List.fold_left (fun m (r, _) -> max m (r + 1)) 0 !bank in
            List.init n (fun r -> Option.value ~default:0 (List.assoc_opt r !bank)));
    gaps = List.rev !gaps;
  }

(* ---------------- Host protocol ---------------- *)

type op = Write of int * int list | Read of int * int

(* addresses: Hostmap, the map the RTL decodes *)
module M = Hostmap

let prog_base = 0x0000
let data_base = M.data_base
let slots_addr = M.ctrl_base + M.off_slots
let commit_addr = M.ctrl_base + M.off_commit
let running_addr = M.ctrl_base + M.off_running
let done_addr = M.ctrl_base + M.off_done
let thread_addr t = M.ctrl_base + M.off_thread t
let page_addr t = M.ctrl_base + M.off_page t
let poly_addr k = M.ctrl_base + M.off_poly k
let chan_addr ch = M.chan_base + (M.chan_stride * ch)
let count_addr ch = chan_addr ch + 4
let cond_addr k f = M.cond_base + (8 * k) + (2 * f) (* bchip.ml: CFG entry k field f *)
let cond_clr_addr = M.cond_clr
let cknet_addr k = M.ck_src_base + k
let pindrv_addr p = M.pin_drv_base + p
let mux_in_addr p = M.mux_in_base + p
let mux_out_addr q = M.mux_out_base + q
let id_addr = M.id_base
let bank_addr r = M.bank_base + (2 * r)

(* section 2, id: the chip's ID, read before the load; [check_id] fails
   unless it is the image's (package, then the interface versions) *)
let id_ops = [ Read (id_addr, List.length chip_id) ]

let check_id img got =
  if got <> img.chip_id then
    let show l = String.concat "," (List.map string_of_int l) in
    failwith
      (Printf.sprintf "Bhost.check_id: the chip's ID is %s (package, Bhost, Bisa, Tport, Cond), the image is for %s" (show got) (show img.chip_id))
let window ch = M.win_base + (M.win_stride * ch)
let le16 x = [ x land 255; (x lsr 8) land 255 ]
let le32 x = le16 (x land 0xffff) @ le16 ((x lsr 16) land 0xffff)

(* a ring's load (version 11): base, then k; refused unless the ring is
   2^k words at a multiple of its size, on a channel of the package *)
let ring_k size =
  let rec go k = if k > 10 then None else if 1 lsl k = size then Some k else go (k + 1) in
  go 0

let chan_ops c =
  match ring_k c.size with
  | Some k when c.base land (c.size - 1) = 0 && c.base >= 0 && c.base < 1024 && c.ch >= 0 && c.ch < pkg.channels ->
      Write (chan_addr c.ch, le16 c.base @ [ k ])
  | _ ->
      failwith
        (Printf.sprintf "Bhost.chan_ops: channel %d's ring (base %d, size %d) is not 2^k words at a multiple of its size on one of the package's %d channels" c.ch
           c.base c.size pkg.channels)


(* program in bursts of [burst] words (a burst is one frame; auto increment) *)
let burst = 32

let chunked n l =
  let rec go acc cur k = function
    | [] -> List.rev (if cur = [] then acc else List.rev cur :: acc)
    | x :: r -> if k = n then go (List.rev cur :: acc) [ x ] 1 r else go acc (x :: cur) (k + 1) r
  in
  go [] [] 0 l

let load_ops img =
  let prog =
    chunked burst (Array.to_list (Array.mapi (fun a w -> (a, w)) img.prog))
    |> List.map (function (a, _) :: _ as ws -> Write (prog_base + (4 * a), List.concat_map (fun (_, w) -> le32 w) ws) | [] -> assert false)
  in
  let data =
    List.concat_map
      (fun (a, ws) ->
        chunked burst (Array.to_list (Array.mapi (fun i w -> (a + i, w)) ws))
        |> List.map (function (a, _) :: _ as ws -> Write (data_base + (2 * a), List.concat_map (fun (_, w) -> le16 w) ws) | [] -> assert false))
      img.data
  in
  let chans = List.map chan_ops img.chans in
  let polys = List.mapi (fun k (_, p) -> Write (poly_addr k, le32 p)) img.polys in
  let pages = List.map (fun t -> Write (page_addr t.tid, [ t.page ])) img.threads in
  let conds =
    List.concat (List.mapi (fun k (a, l, c, t) -> List.concat (List.mapi (fun f v -> if v = 0 then [] else [ Write (cond_addr k f, le16 v) ]) [ a; l; c; t ])) img.conds)
  in
  let cknets = List.mapi (fun k p -> Write (cknet_addr k, [ p ])) img.cknets in
  let pindrv = List.map (fun (p, v) -> Write (pindrv_addr p, [ v ])) img.pindrv in
  let pinmux =
    List.concat_map (fun (p, q) -> Write (mux_in_addr p, [ q ]) :: (if q < Chip_pkg.Pkg.drive_pins then [ Write (mux_out_addr q, [ p + 1 ]) ] else [])) img.pinmux
  in
  let bank = List.concat (List.mapi (fun r w -> if w = 0 then [] else [ Write (bank_addr r, le16 w) ]) img.bank) in
  prog @ data @ chans @ polys @ pages @ conds @ cknets @ pindrv @ pinmux @ bank

let start_ops ~tid ~pc = [ Write (thread_addr tid, [ pc land 255; (pc lsr 8) land 255 ]) ]
let stop_ops ~tid = [ Write (thread_addr tid + 2, [ 0 ]) ]

(* section 2, boot: thread 0's status back to idle (start clears done) *)
let unboot_ops ~pc = start_ops ~tid:0 ~pc @ stop_ops ~tid:0

let go_ops table =
  let nib e = if e < 0 then 0 else 8 lor e in
  let bytes = List.init 4 (fun k -> nib table.(2 * k) lor (nib table.((2 * k) + 1) lsl 4)) in
  [ Write (slots_addr, bytes); Write (commit_addr, [ 1 ]) ]

(* section 2, go: every entry's fired bit (wd[7:0]) and count (wd[15:8]) *)
let clear_conds_ops = [ Write (cond_clr_addr, le16 0xffff) ]
(* r3-c's name for the board's go: the conditions' restart, then the slot table *)
let restart_conds_ops = clear_conds_ops
let board_go_ops table = restart_conds_ops @ go_ops table

let status_ops ~tid = [ Read (thread_addr tid, 2) ]

(* status bytes -> running, done, failed, code *)
let status_of = function
  | s :: code :: _ -> (s land 1 <> 0, s land 2 <> 0, s land 4 <> 0, code)
  | _ -> invalid_arg "Bhost.status_of"

let word_addr t off = (page_words * t.page) + off

(* a value of [r_width] bits -> its words, low first *)
let split w v = List.init (words_of_width w) (fun k -> (v lsr (16 * k)) land 0xffff)
let join ws = List.fold_left (fun (acc, k) w -> (acc lor (w lsl (16 * k)), k + 1)) (0, 0) ws |> fst

let write_reg_ops t r v = List.map2 (fun off w -> Write (data_base + (2 * word_addr t off), le16 w)) r.r_offs (split r.r_width v)
let read_reg_ops t r = List.map (fun off -> Read (data_base + (2 * word_addr t off), 2)) r.r_offs
let count_ops f = [ Read (count_addr f.f_ch, 2) ]
let push_ops f v = [ Write (window f.f_ch, List.concat_map le16 (split f.f_width v)) ]
let pop_ops f = [ Read (window f.f_ch, 2 * words_of_width f.f_width) ]
let words16 bytes =
  let rec go = function lo :: hi :: r -> (lo lor (hi lsl 8)) :: go r | _ -> [] in
  go bytes

(* SPI bits of a frame (Host_spi_model) *)
let bits = function Write (a, bs) -> Host_spi_model.write a bs | Read (a, n) -> Host_spi_model.read a n

(* ---------------- Bring-up (section 2's order) ---------------- *)

(* The host's sequence from the chip ID to go, as steps: the one
   definition of the order of section 2 (id, load, boot, the calls made
   before go, first, go). Its drivers: e2e/rtl.ml (Cyclesim) and
   e2e/tt/tt_script.ml (test/tt.txt, the TT cocotb test, RTL and gate
   level). [Ops] frames back to back; [Check_id] the ID read, refused
   unless [check_id]; [Poll_done t] thread t's status until done or failed
   (at most 100 reads); [Idle n] n chip cycles; [Calls] the host calls
   made before go (params, pushes, starts: the driver's own); [Go] go's
   frames, after which the table applies at the next slot-0 cycle and the
   board's ready cycle ([ready]) counts from there. *)
type step = Check_id | Ops of op list | Poll_done of int | Idle of int | Calls | Go of op list

(* a thread run alone to its DONE (the boot, a pre-run): start at [pc],
   the table all [tid] and go, poll, an empty table and go, 16 cycles for
   it to apply *)
let run_alone ~tid ~pc = [ Ops (start_ops ~tid ~pc @ go_ops (Array.make 8 tid)); Poll_done tid; Ops (go_ops (Array.make 8 (-1))); Idle 16 ]

(* [started]: the threads started before go, (tid, transaction), in start
   order *)
let bringup img ~started =
  let boot = match img.boot with None -> [] | Some pc -> run_alone ~tid:0 ~pc @ [ Ops (unboot_ops ~pc) ] in
  let firsts =
      List.concat_map
        (fun (tid, tr) ->
          match List.find_opt (fun th -> th.tid = tid) img.threads with
          | None -> []
          | Some th -> (
              match List.assoc_opt tr th.firsts with
              | None -> []
              | Some f -> (match f.pre with Some pc -> run_alone ~tid ~pc | None -> []) @ [ Ops (start_ops ~tid ~pc:f.ready_pc) ]))
        started
  in
  [ Check_id; Ops (load_ops img) ] @ boot @ [ Calls ] @ firsts @ [ Go (clear_conds_ops @ go_ops img.slot_table) ]

(* section 2, ready: the largest [ready] of the threads started before go *)
let ready img ~started =
    List.fold_left
      (fun acc (tid, tr) ->
        match List.find_opt (fun th -> th.tid = tid) img.threads with
        | None -> acc
        | Some th -> (match List.assoc_opt tr th.firsts with Some f -> max acc f.ready | None -> acc))
      0 started
