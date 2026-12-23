(* The engine word format: every field's position, every engine class's
   fit, no overlaps, and encode/decode round trips on representative
   words. *)
module Isa = Js_asic.Isa
open Isa

let p = default
let printf = Printf.printf
let show_fields l = String.concat " " (List.map (fun (f : field) -> Printf.sprintf "%s[%d:%d]" f.name (f.lo + f.width - 1) f.lo) l)
let head_count p = List.length (head_spec p)

let print_layout p =
  check_params p;
  printf "head: %s\n" (show_fields (List.filteri (fun i _ -> i < head_count p) (layout p (Run_op 0))));
  List.iter
    (fun shape -> printf "%-12s %s\n" (shape_name shape) (show_fields (List.filteri (fun i _ -> i >= head_count p) (layout p shape))))
    all_shapes

let%expect_test "layout: field positions (std, the default)" =
  print_layout p;
  [%expect {|
    head: u[63:62] nx[61:59] t[58:51] mid[50:48]
    RUN nop      op[47:44] c[43:36] dl[35:33] inf[32:32]
    RUN add      op[47:44] c[43:36] dl[35:33] inf[32:32] a[5:0] b[11:6] d[17:12] w[21:18] cin[23:22] inv_a[24:24] inv_b[25:25]
    RUN logic    op[47:44] c[43:36] dl[35:33] inf[32:32] a[5:0] b[11:6] d[17:12] w[21:18] lut[25:22]
    RUN cmp      op[47:44] c[43:36] dl[35:33] inf[32:32] a[5:0] b[11:6] f[17:12] kind[19:18] neg[20:20] inv_b[21:21] chain[22:22] w[26:23]
    RUN fsh      op[47:44] c[43:36] dl[35:33] inf[32:32] a[5:0] d[11:6] k[15:12] lo[19:16] w[23:20] accum[24:24] inv[25:25]
    RUN fshp     op[47:44] c[43:36] dl[35:33] inf[32:32] a[5:0] b[11:6] d[17:12] w[21:18] left[22:22] hi[23:23] one[24:24]
    RUN mux      op[47:44] c[43:36] dl[35:33] inf[32:32] a[5:0] b[11:6] d[17:12] prg[18:18] inv_a[19:19] inv_b[20:20] w[24:21]
    RUN bset     op[47:44] c[43:36] dl[35:33] inf[32:32] a[5:0] d[11:6] k[15:12] v[23:16]
    RUN btst     op[47:44] c[43:36] dl[35:33] inf[32:32] a[5:0] f[11:6] k[15:12] inv[16:16]
    RUN sel      op[47:44] c[43:36] dl[35:33] inf[32:32] a[5:0] b[11:6] d[17:12] inv[18:18] w[22:19]
    RUN fop      op[47:44] c[43:36] dl[35:33] inf[32:32] f[5:0] x[12:6] y[19:13] lut[27:20]
    RUN pop      op[47:44] c[43:36] dl[35:33] inf[32:32] d[5:0] fl[6:6] ch[9:7] j[13:10] last[14:14] wait[15:15] k[19:16] w[23:20]
    RUN push     op[47:44] c[43:36] dl[35:33] inf[32:32] a[5:0] fl[6:6] ch[9:7] j[13:10] last[14:14] inv[15:15]
    RUN drv      op[47:44] c[43:36] dl[35:33] inf[32:32] pin[2:0] level[4:3]
    IMM add      op[47:44] dl[43:41] inf[40:40] imm[15:0] a[21:16] d[27:22] w[31:28] cin[33:32] inv_a[34:34]
    IMM logic    op[47:44] dl[43:41] inf[40:40] imm[15:0] a[21:16] d[27:22] w[31:28] lut[35:32]
    IMM cmp      op[47:44] dl[43:41] inf[40:40] imm[15:0] a[21:16] f[27:22] kind[29:28] neg[30:30] chain[31:31]
    IMM mux      op[47:44] dl[43:41] inf[40:40] imm[15:0] a[21:16] d[27:22] sel[36:28]
    IMM sel      op[47:44] dl[43:41] inf[40:40] imm[15:0] a[21:16] d[27:22] inv[28:28] w[32:29]
    IMM push     op[47:44] dl[43:41] inf[40:40] imm[15:0] ch[18:16] j[22:19] last[23:23]
    TIMED        c[7:0] ts[8:8] to[35:9] e[41:36] ew[46:42] cont[47:47]
    ITEM data    kind[47:45] rc[44:42] rx[41:41] hs[40:40] st[39:38] r[5:0] fl[6:6] len[14:7] x[20:15] n[28:21] ct[29:29] into[35:30] inv[36:36]
    ITEM const   kind[47:45] rc[44:42] rx[41:41] hs[40:40] st[39:38] value[15:0] len[19:16] reps[27:20] expect[28:28]
    ITEM skip    kind[47:45] rc[44:42] rx[41:41] hs[40:40] st[39:38] x[5:0] n[21:6]
    ITEM stream  kind[47:45] rc[44:42] rx[41:41] hs[40:40] st[39:38] ch[2:0] else[3:3] x[9:4] n[25:10] into_en[26:26] into[29:27]
    ITEM until   kind[47:45] rc[44:42] rx[41:41] hs[40:40] st[39:38] ch[2:0] else[3:3] hd[4:4] until[12:5] count[18:13] cw[22:19] ok[28:23]
    ITEM check   kind[47:45] rc[44:42] rx[41:41] hs[40:40] st[39:38] par[0:0] ok[6:1]
    ITEM hunt    kind[47:45] rc[44:42] rx[41:41] hs[40:40] st[39:38] pattern[15:0] len[19:16] x[25:20] two[26:26] n[35:27]
    |}]

let%expect_test "layout: field positions (full)" =
  print_layout (of_class full);
  [%expect {|
    head: u[63:62] nx[61:59] t[58:50] mid[49:47]
    RUN nop      op[46:43] c[42:35] dl[34:32] inf[31:31]
    RUN add      op[46:43] c[42:35] dl[34:32] inf[31:31] a[5:0] b[11:6] d[17:12] w[21:18] cin[23:22] inv_a[24:24] inv_b[25:25]
    RUN logic    op[46:43] c[42:35] dl[34:32] inf[31:31] a[5:0] b[11:6] d[17:12] w[21:18] lut[25:22]
    RUN cmp      op[46:43] c[42:35] dl[34:32] inf[31:31] a[5:0] b[11:6] f[17:12] kind[19:18] neg[20:20] inv_b[21:21] chain[22:22] w[26:23]
    RUN fsh      op[46:43] c[42:35] dl[34:32] inf[31:31] a[5:0] d[11:6] k[15:12] lo[19:16] w[23:20] accum[24:24] inv[25:25]
    RUN fshp     op[46:43] c[42:35] dl[34:32] inf[31:31] a[5:0] b[11:6] d[17:12] w[21:18] left[22:22] hi[23:23] one[24:24]
    RUN mux      op[46:43] c[42:35] dl[34:32] inf[31:31] a[5:0] b[11:6] d[17:12] prg[18:18] inv_a[19:19] inv_b[20:20] w[24:21]
    RUN bset     op[46:43] c[42:35] dl[34:32] inf[31:31] a[5:0] d[11:6] k[15:12] v[23:16]
    RUN btst     op[46:43] c[42:35] dl[34:32] inf[31:31] a[5:0] f[11:6] k[15:12] inv[16:16]
    RUN sel      op[46:43] c[42:35] dl[34:32] inf[31:31] a[5:0] b[11:6] d[17:12] inv[18:18] w[22:19]
    RUN fop      op[46:43] c[42:35] dl[34:32] inf[31:31] f[5:0] x[12:6] y[19:13] lut[27:20]
    RUN pop      op[46:43] c[42:35] dl[34:32] inf[31:31] d[5:0] fl[6:6] ch[9:7] j[13:10] last[14:14] wait[15:15] k[19:16] w[23:20]
    RUN push     op[46:43] c[42:35] dl[34:32] inf[31:31] a[5:0] fl[6:6] ch[9:7] j[13:10] last[14:14] inv[15:15]
    RUN drv      op[46:43] c[42:35] dl[34:32] inf[31:31] pin[2:0] level[4:3]
    IMM add      op[46:43] dl[42:40] inf[39:39] imm[15:0] a[21:16] d[27:22] w[31:28] cin[33:32] inv_a[34:34]
    IMM logic    op[46:43] dl[42:40] inf[39:39] imm[15:0] a[21:16] d[27:22] w[31:28] lut[35:32]
    IMM cmp      op[46:43] dl[42:40] inf[39:39] imm[15:0] a[21:16] f[27:22] kind[29:28] neg[30:30] chain[31:31]
    IMM mux      op[46:43] dl[42:40] inf[39:39] imm[15:0] a[21:16] d[27:22] sel[36:28]
    IMM sel      op[46:43] dl[42:40] inf[39:39] imm[15:0] a[21:16] d[27:22] inv[28:28] w[32:29]
    IMM push     op[46:43] dl[42:40] inf[39:39] imm[15:0] ch[18:16] j[22:19] last[23:23]
    TIMED        c[7:0] ts[8:8] to[34:9] e[40:35] ew[45:41] cont[46:46]
    ITEM data    kind[46:44] rc[43:41] rx[40:40] hs[39:39] st[38:37] r[5:0] fl[6:6] len[14:7] x[20:15] n[28:21] ct[29:29] into[35:30] inv[36:36]
    ITEM const   kind[46:44] rc[43:41] rx[40:40] hs[39:39] st[38:37] value[15:0] len[19:16] reps[27:20] expect[28:28]
    ITEM skip    kind[46:44] rc[43:41] rx[40:40] hs[39:39] st[38:37] x[5:0] n[21:6]
    ITEM stream  kind[46:44] rc[43:41] rx[40:40] hs[39:39] st[38:37] ch[2:0] else[3:3] x[9:4] n[25:10] into_en[26:26] into[29:27]
    ITEM until   kind[46:44] rc[43:41] rx[40:40] hs[39:39] st[38:37] ch[2:0] else[3:3] hd[4:4] until[12:5] count[18:13] cw[22:19] ok[28:23]
    ITEM check   kind[46:44] rc[43:41] rx[40:40] hs[39:39] st[38:37] par[0:0] ok[6:1]
    ITEM hunt    kind[46:44] rc[43:41] rx[40:40] hs[39:39] st[38:37] pattern[15:0] len[19:16] x[25:20] two[26:26] n[35:27]
    |}]

(* Per class: the derived widths, and the words with the least room left. *)
let report (c : cls) =
  let p = of_class c in
  check_params p;
  let used shape = List.fold_left (fun n (f : field) -> n + f.width) 0 (layout p shape) in
  let free = List.map (fun s -> (word_bits - used s, shape_name s)) all_shapes in
  let tight = List.filter (fun (n, _) -> n <= 2) (List.sort compare free) in
  printf "%s: reg_bits %d (%d RF + %d specials), flag_bits %d (%d flags), cond_bits %d, pc_bits %d, mid_bits %d (%d sets)\n" c.name p.reg_bits p.rf_words
    (specials p) (flag_bits p) p.flags (cond_bits p) p.pc_bits (mid_bits p) p.on_sets;
  printf "  head %d, TIMED to %d (floor %d), free bits <= 2: %s\n" (head_bits p) (to_bits p) (floor_bits p)
    (String.concat ", " (List.map (fun (n, s) -> Printf.sprintf "%s %d" s n) tight))

let%expect_test "class tiny fits" =
  report tiny;
  [%expect {|
    tiny: reg_bits 4 (12 RF + 2 specials), flag_bits 6 (34 flags), cond_bits 7, pc_bits 8, mid_bits 2 (3 sets)
      head 15, TIMED to 31 (floor 26), free bits <= 2: TIMED 0
    |}]

let%expect_test "class mid fits" =
  report mid;
  [%expect {|
    mid: reg_bits 5 (24 RF + 2 specials), flag_bits 6 (34 flags), cond_bits 8, pc_bits 8, mid_bits 3 (7 sets)
      head 16, TIMED to 28 (floor 22), free bits <= 2: TIMED 0, ITEM data 2
    |}]

let%expect_test "class std fits" =
  report std;
  [%expect {|
    std: reg_bits 6 (32 RF + 2 specials), flag_bits 6 (34 flags), cond_bits 8, pc_bits 8, mid_bits 3 (7 sets)
      head 16, TIMED to 27 (floor 20), free bits <= 2: TIMED 0, ITEM data 1, ITEM hunt 2
    |}]

let%expect_test "class full fits" =
  report full;
  [%expect {|
    full: reg_bits 6 (48 RF + 2 specials), flag_bits 6 (34 flags), cond_bits 8, pc_bits 9, mid_bits 3 (7 sets)
      head 17, TIMED to 26 (floor 19), free bits <= 2: ITEM data 0, TIMED 0, ITEM hunt 1, IMM mux 2
    |}]

let%expect_test "no two fields overlap; a word too full is caught" =
  let count p = List.length (List.concat_map (overlaps p) all_shapes) in
  List.iter (fun (c : cls) -> printf "%s: %d layouts, %d problems\n" c.name (List.length all_shapes) (count (of_class c))) classes;
  (try check_params { (of_class full) with pc_bits = 11 } with Invalid_argument m -> printf "full, pc_bits 11: %s\n" m);
  (try check_params { (of_class full) with rf_words = 63 } with Invalid_argument m -> printf "full, rf_words 63: %s\n" m);
  [%expect {|
    tiny: 28 layouts, 0 problems
    mid: 28 layouts, 0 problems
    std: 28 layouts, 0 problems
    full: 28 layouts, 0 problems
    big: 28 layouts, 0 problems
    partner: 28 layouts, 0 problems
    big_p: 28 layouts, 0 problems
    partner_p: 28 layouts, 0 problems
    big_d: 28 layouts, 0 problems
    big_e: 28 layouts, 0 problems
    partner_lite: 28 layouts, 0 problems
    full, pc_bits 11: layout: ITEM data: st overlaps into; ITEM data: st overlaps inv; ITEM hunt: st overlaps n
    full, rf_words 63: rf_words 63 + 2 specials: more than 6-bit registers hold
    |}]

let r i = R i
let c ?(inv = false) src = { inv; src }
let none = c False
let h ?(nx = Next) ?(t = 0) ?(mid = 0) () = { nx; t; mid }
let run ?(c = none) ?(dl = 0) ?(inf = false) ?head op = { head = Option.value head ~default:(h ()); body = Run { c; dl; inf; op } }
let imm ?(dl = 0) ?(inf = false) ?head op = { head = Option.value head ~default:(h ()); body = Imm { dl; inf; op } }
let timed ?head t = { head = Option.value head ~default:(h ~nx:Seq ()); body = Timed t }
let item ?head ?(rc = 0) ?(rx = false) ?(hs = false) ?st payload = { head = Option.value head ~default:(h ~nx:Seq ()); body = Item { rc; rx; hs; st; payload } }

(* Words valid on std (and so on full). *)
let words =
  [
    (* head: every NX, a target, a set *)
    run Nop ~head:(h ~nx:Seq ());
    run Nop ~head:(h ~nx:Jmp ~t:255 ());
    run Nop ~c:(c ~inv:true (Flag 33)) ~head:(h ~nx:Br ~t:17 ~mid:3 ());
    run Nop ~head:(h ~nx:Call ~t:200 ());
    run Nop ~head:(h ~nx:Ret ~mid:7 ());
    run Nop ~head:(h ~nx:Done ());
    run Nop ~head:(h ~nx:Fail ~t:255 ());
    (* RUN ops *)
    run (Add { d = r 3; a = r 3; b = Zero; w = 8; cin = C1; inv_a = false; inv_b = false }) ~dl:1;
    run (Add { d = r 31; a = r 0; b = r 1; w = 16; cin = Cy; inv_a = true; inv_b = true }) ~inf:true;
    run (Logic { d = Pr; a = r 5; b = Zero; w = 5; lut = 0b1100 });
    run (Cmp { f = None; a = r 2; b = r 4; kind = Lt; neg = false; inv_b = true; chain = false; w = 16 });
    run (Cmp { f = Some 31; a = r 3; b = r 5; kind = Lt; neg = true; inv_b = true; chain = true; w = 8 }) ~dl:1 ~c:(c (Flag 31)) ~head:(h ~nx:Br ~t:40 ());
    run (Fsh { d = r 7; a = Zero; k = 13; lo = 3; w = 16; accum = true; inv = false });
    run (Fsh { d = r 8; a = r 10; k = 4; lo = 0; w = 12; accum = false; inv = true });
    run (Fshp { d = r 9; a = r 2; b = Pr; w = 12; left = true; hi = true; one = false });
    run (Fshp { d = r 9; a = r 1; b = r 6; w = 16; left = false; hi = false; one = true });
    run (Mux { d = r 8; a = r 9; b = r 10; pr = None; inv_a = true; inv_b = false; w = 7 }) ~c:(c ~inv:true (Has_thr 5));
    run (Mux { d = r 8; a = r 11; b = r 8; pr = Some 127; inv_a = false; inv_b = true; w = 16 });
    run (Bset { d = r 12; a = r 12; k = 15; c = c ~inv:true (Stable 4) });
    run (Btst { f = 0; a = r 13; k = 7; inv = true });
    run (Sel { d = r 13; a = r 14; b = r 15; inv = true; w = 3 });
    run (Fop { f = 20; x = Rises 5; y = Slot 3; lut = 0xe8 }) ~c:(c (Falls 0));
    run (Pop { d = Reg (r 16); ch = 5; j = 14; last = false; wait = true; k = 8; w = 16 });
    run (Pop { d = Flg 21; ch = 0; j = 1; last = true; wait = false; k = 15; w = 1 });
    run (Push { a = Reg (r 17); ch = 4; j = 0; last = true; inv = true });
    run (Push { a = Flg 22; ch = 3; j = 15; last = false; inv = false });
    run (Drv { pin = 5; level = Released }) ~dl:7;
    (* IMM ops *)
    imm (Iadd { d = r 3; a = r 3; imm = 0xffff; w = 4; cin = C0; inv_a = true }) ~dl:1;
    imm (Ilogic { d = r 21; a = Zero; imm = 0xd555; w = 16; lut = 0b1010 }) ~head:(h ~nx:Fail ~t:3 ());
    imm (Icmp { f = Some 1; a = r 22; imm = 6000; kind = Gt; neg = true; chain = false }) ~inf:true;
    imm (Imux { d = r 23; a = r 23; imm = 13; sel = Pr_ge 15 });
    imm (Imux { d = r 23; a = r 20; imm = 0x8000; sel = By (c ~inv:true (Flag 2)) });
    imm (Isel { d = r 24; a = r 25; imm = 0; inv = false; w = 16 });
    imm (Ipush { imm = 0x1ff; ch = 1; j = 0; last = true }) ~head:(h ~nx:Jmp ~t:9 ());
    (* TIMED *)
    timed { c = none; len = Cycles 1320; elapsed = None; cont = false } ~head:(h ~nx:Jmp ~t:42 ());
    timed { c = c (Level 1); len = Cycles ((1 lsl 25) - 1); elapsed = Some (r 30, 14); cont = false } ~head:(h ~nx:Seq ~t:99 ());
    timed { c = c (Falls 1); len = From { r = r 30; two = true; floor = (1 lsl 18) - 1 }; elapsed = Some (r 28, 24); cont = false } ~head:(h ~nx:Br ~t:7 ());
    timed { c = c ~inv:true (Slot 2); len = Cycles 1; elapsed = None; cont = true } ~head:(h ~nx:Ret ~t:7 ());
    timed { c = c True; len = From { r = r 0; two = false; floor = 1 }; elapsed = Some (r 1, 16); cont = false } ~head:(h ~nx:Seq ~mid:2 ());
    timed { c = none; len = Cycles 3; elapsed = None; cont = false } ~head:(h ~nx:Call ~t:60 ());
    (* ITEMs *)
    item (Data { src = Reg (r 2); len = 11; count = All; into = None; inv = false }) ~st:Send ~rc:7 ~head:(h ~nx:Seq ~mid:1 ());
    item (Data { src = Reg (r 4); len = 64; count = Upto (r 23); into = None; inv = false }) ~hs:true;
    item (Data { src = Reg (r 6); len = 16; count = Fixed 5; into = None; inv = false });
    item (Data { src = Reg (r 8); len = 255; count = Fixed 254; into = None; inv = false });
    item (Data { src = Reg (r 0); len = 255; count = Rest; into = Some (Reg (r 16)); inv = true }) ~head:(h ~nx:Jmp ~t:5 ());
    item (Data { src = Flg 9; len = 1; count = All; into = Some (Flg 10); inv = false }) ~rx:true ~hs:true;
    item (Const { value = 0; len = 16; reps = 8; expect = false });
    item (Const { value = 0b100; len = 3; reps = 256; expect = true }) ~head:(h ~nx:Seq ~t:200 ()) ~st:Receive;
    item (Const { value = 1; len = 1; reps = 1; expect = true }) ~head:(h ~nx:Br ~t:201 ());
    item (Skip (N 2));
    item (Skip (In (r 6))) ~head:(h ~nx:Call ~t:64 ());
    item (Stream { ch = 0; has_else = true; words = In (r 7); into = Some 1 }) ~head:(h ~nx:Seq ~t:77 ());
    item (Stream { ch = 5; has_else = false; words = N 65535; into = None });
    item (Until { ch = 0; has_else = false; header = true; until = c (Stable 0); count_to = r 8; count_w = 4; ok = Some 3 }) ~head:(h ~nx:Next ~t:88 ~mid:4 ());
    item (Until { ch = 2; has_else = true; header = false; until = none; count_to = Zero; count_w = 1; ok = None }) ~st:Receive ~head:(h ~nx:Br ~t:90 ());
    item (Check { parity = false; ok = Some 33 });
    item (Check { parity = true; ok = None }) ~head:(h ~nx:Ret ());
    item (Hunt { pattern = 0xd555; len = 16; bound = Unbounded }) ~st:Receive;
    item (Hunt { pattern = 0; len = 1; bound = Bits 510 }) ~st:Receive ~head:(h ~nx:Seq ~t:123 ());
    item (Hunt { pattern = 1; len = 2; bound = Bits 0 }) ~st:Receive ~head:(h ~nx:Br ~t:124 ());
    item (Hunt { pattern = 0x7e; len = 8; bound = Within { r = r 10; two = true } }) ~head:(h ~nx:Ret ~t:5 ());
  ]

let round_trip p = List.map (fun w -> (w, encode p w)) words |> List.map (fun (w, x) -> (w, x, decode p x))

let%expect_test "encode/decode round trip (std)" =
  let bad = ref 0 in
  List.iter
    (fun (w, x, back) ->
      if back <> w then incr bad;
      printf "%016Lx %s%s\n" x (show w) (if back = w then "" else "\n  decodes as " ^ show back))
    (round_trip p);
  printf "%d words, %d mismatches\n" (List.length words) !bad;
  [%expect {|
    0000049000000000 RUN nop | c false dl 0 | seq t 0 set 0
    17f8049000000000 RUN nop | c false dl 0 | jmp t 255 set 0
    188b0a1000000000 RUN nop | c ~f33 dl 0 | br t 17 set 3
    2640049000000000 RUN nop | c false dl 0 | call t 200 set 0
    2807049000000000 RUN nop | c false dl 0 | ret t 0 set 7
    3000049000000000 RUN nop | c false dl 0 | done t 0 set 0
    3ff8049000000000 RUN nop | c false dl 0 | fail t 255 set 0
    0800149200603fc3 RUN add r3 := r3 + zero + 1 /8 | c false dl 1 | next t 0 set 0
    080014910381f040 RUN add r31 := ~r0 + ~r1 + cy /16 | c false dl 0 inf | next t 0 set 0
    080024900317efc5 RUN logic pr := lutc(r5, zero) /5 | c false dl 0 | next t 0 set 0
    080034900027f102 RUN cmp - := r2 lt ~r4 /16 | c false dl 0 | next t 0 set 0
    194031f20475f143 RUN cmp f31 := ~r3 lt ~r5 chain /8 | c f31 dl 1 | br t 40 set 0
    080044900103d1ff RUN fsh r7 := acc | (zero+1:zero) >> 13 [3,16) | c false dl 0 | next t 0 set 0
    0800449002c0420a RUN fsh r8 := ~(r10+1:r10) >> 4 [0,12) | c false dl 0 | next t 0 set 0
    0800549000f09f82 RUN fshp r9 := (r2+1:r2) << pr, hi /12 | c false dl 0 | next t 0 set 0
    0800549001009181 RUN fshp r9 := (0:r1) >> r6, lo /16 | c false dl 0 | next t 0 set 0
    08006c8000e88289 RUN mux r8 := c ? ~r9 : r10 /7 | c ~has_thr5 dl 0 | next t 0 set 0
    080067f00014820b RUN mux r8 := pr>=127 ? r11 : ~r8 /16 | c false dl 0 | next t 0 set 0
    0800749000bcf30c RUN bset r12 := r12[15] <- ~stable4 | c false dl 0 | next t 0 set 0
    080084900001700d RUN btst f0 := ~r13[7] | c false dl 0 | next t 0 set 0
    08009490001cd3ce RUN sel pr := ~r14 /3; r13 := r15 | c false dl 0 | next t 0 set 0
    0800a2e00e86eb54 RUN fop f20 := lute8(rises5, slot3, c) | c falls0 dl 0 | next t 0 set 0
    0800b4900008ba90 RUN pop r16 := ch5[14+1:14] >> 8 /16 wait | c false dl 0 | next t 0 set 0
    0800b490001f4455 RUN pop f21 := ch0[1+1:1] >> 15 /1 last | c false dl 0 | next t 0 set 0
    0800c4900000c211 RUN push ch4[0] := ~r17 last | c false dl 0 | next t 0 set 0
    0800c49000003dd6 RUN push ch3[15] := f22 | c false dl 0 | next t 0 set 0
    0800d49e00000015 RUN drv pin5 released | c false dl 7 | next t 0 set 0
    4800120440c3ffff IMM add r3 := ~r3 + 0xffff + 0 /4 | dl 1 | next t 0 set 0
    7818200a057fd555 IMM logic r21 := luta(zero, 0xd555) /16 | dl 0 | fail t 3 set 0
    4800310060561770 IMM cmp f1 := ~r22 gt 0x1770 | dl 0 inf | next t 0 set 0
    48006010f5d7000d IMM mux r23 := pr>=15 ? 0xd : r23 | dl 0 | next t 0 set 0
    4800600825d48000 IMM mux r23 := ~f2 ? 0x8000 : r20 | dl 0 | next t 0 set 0
    4800900006190000 IMM sel pr := r25 /16; r24 := 0x0 | dl 0 | next t 0 set 0
    5048c000008101ff IMM push ch1[0] := 0x1ff last | dl 0 | jmp t 9 set 0
    915003f0000a5049 TIMED false len 1320 | jmp t 42 set 0
    831835e3fffffe23 TIMED pin1 len 33554431 elapsed r30/14 | seq t 99 set 0
    98385dc3ffffbd2f TIMED falls1 len r30:+1 floor 262143 elapsed r28/24 | br t 7 set 0
    a83883f0000002b6 TIMED ~slot2 len 1 cont | ret t 7 set 0
    80023c100001014a TIMED true len r0 floor 1 elapsed r1/16 | seq t 0 set 2
    a1e003f000000649 TIMED false len 3 | call t 60 set 0
    c0011c4fc01f8582 ITEM data r2 /11 | rc 7 send | seq t 0 set 1
    c000010fc00ba004 ITEM data r4 /64 upto r23 | rc 0 hs | seq t 0 set 0
    c000000fc0df8806 ITEM data r6 /16 upto 5 | rc 0 | seq t 0 set 0
    c000000fdfffff88 ITEM data r8 /255 upto 254 | rc 0 | seq t 0 set 0
    d0280014201fff80 ITEM data ~r0 /255 rest into r16 | rc 0 | jmp t 5 set 0
    c0000302801f80c9 ITEM data f9 /1 into f10 | rc 0 rx hs | seq t 0 set 0
    c0002000007f0000 ITEM reserved 0x0 /16 x8 | rc 0 | seq t 0 set 0
    c64020801ff20004 ITEM expect 0x4 /3 x256 | rc 0 receive | seq t 200 set 0
    de48200010000001 ITEM expect 0x1 /1 x1 | rc 0 | br t 201 set 0
    c0004000000000bf ITEM skip 2 | rc 0 | seq t 0 set 0
    e200400000000006 ITEM skip r6 | rc 0 | call t 64 set 0
    c26860000c000078 ITEM stream ch0 words r7 else into ch1 | rc 0 | seq t 77 set 0
    c000600003fffff5 ITEM stream ch5 words 65535 | rc 0 | seq t 0 set 0
    cac4800001990710 ITEM until header ch0 stable0 count r8/4 ok f3 | rc 0 | next t 88 set 4
    dad080801f87e92a ITEM until ch2 false count zero/1 ok - else | rc 0 receive | br t 90 set 0
    c000a00000000042 ITEM check crc ok f33 | rc 0 | seq t 0 set 0
    e800a0000000007f ITEM check parity ok - | rc 0 | ret t 0 set 0
    c000c08003ffd555 ITEM hunt 0xd555 /16 within - | rc 0 receive | seq t 0 set 0
    c3d8c08ffbf00000 ITEM hunt 0x0 /1 within 510 | rc 0 receive | seq t 123 set 0
    dbe0c0800bf10001 ITEM hunt 0x1 /2 within 0 | rc 0 receive | br t 124 set 0
    e828c00004a7007e ITEM hunt 0x7e /8 within r10:+1 | rc 0 | ret t 5 set 0
    61 words, 0 mismatches
    |}]

let%expect_test "the same words round trip on full" =
  let l = round_trip (of_class full) in
  printf "%d words, %d mismatches\n" (List.length l) (List.length (List.filter (fun (w, _, back) -> back <> w) l));
  [%expect {| 61 words, 0 mismatches |}]

let%expect_test "fields that do not fit are refused" =
  let try_ what f = match f () with _ -> printf "%s: accepted\n" what | exception Invalid_argument m -> printf "%s: %s\n" what m in
  let hold n = { c = none; len = Cycles n; elapsed = None; cont = false } in
  try_ "dl 8" (fun () -> encode p (run Nop ~dl:8));
  try_ "r32" (fun () -> encode p (run (Logic { d = r 32; a = r 0; b = r 0; w = 16; lut = 0 })));
  try_ "flag 34" (fun () -> encode p (run (Btst { f = 34; a = r 0; k = 0; inv = false })));
  try_ "DATA constant count 16 of 16" (fun () -> encode p (item (Data { src = Reg (r 0); len = 16; count = Fixed 16; into = None; inv = false })));
  try_ "BR on IMM" (fun () -> encode p (imm (Isel { d = r 0; a = r 0; imm = 0; inv = false; w = 16 }) ~head:(h ~nx:Br ())));
  try_ "JMP on an expect" (fun () -> encode p (item (Const { value = 1; len = 1; reps = 1; expect = true }) ~head:(h ~nx:Jmp ())));
  try_ "BR on a reserved" (fun () -> encode p (item (Const { value = 1; len = 1; reps = 1; expect = false }) ~head:(h ~nx:Br ())));
  try_ "FAIL on TIMED" (fun () -> encode p (timed (hold 1) ~head:(h ~nx:Fail ())));
  try_ "NEXT on TIMED" (fun () -> encode p (timed (hold 1) ~head:(h ~nx:Next ())));
  try_ "hold 2^27" (fun () -> encode p (timed (hold (1 lsl 27))));
  try_ "floor 2^20" (fun () -> encode p (timed { c = none; len = From { r = r 0; two = false; floor = 1 lsl 20 }; elapsed = None; cont = false }));
  try_ "length pair at r1" (fun () -> encode p (timed { c = none; len = From { r = r 1; two = true; floor = 0 }; elapsed = None; cont = false }));
  try_ "elapsed 25 bits" (fun () -> encode p (timed { c = c True; len = Cycles 0; elapsed = Some (r 0, 25); cont = false }));
  try_ "elapsed 20 bits at r3" (fun () -> encode p (timed { c = c True; len = Cycles 0; elapsed = Some (r 3, 20); cont = false }));
  try_ "data of a flag, 2 bits" (fun () -> encode p (item (Data { src = Flg 0; len = 2; count = All; into = None; inv = false })));
  try_ "data past the RF" (fun () -> encode p (item (Data { src = Reg (r 30); len = 48; count = All; into = None; inv = false })));
  try_ "slot 4" (fun () -> encode p (run Nop ~c:(c (Slot 4))));
  try_ "set 8" (fun () -> encode p (run Nop ~head:(h ~mid:8 ())));
  try_ "set on an INF word" (fun () -> encode p (run Nop ~inf:true ~head:(h ~mid:1 ())));
  try_ "set on an item not a START" (fun () -> encode p (item (Skip (N 1)) ~head:(h ~nx:Seq ~mid:1 ())));
  let header = Until { ch = 0; has_else = false; header = true; until = none; count_to = r 0; count_w = 8; ok = None } in
  try_ "JMP on an UNTIL header" (fun () -> encode p (item header ~head:(h ~nx:Jmp ())));
  try_ "RET on an UNTIL header" (fun () -> encode p (item header ~head:(h ~nx:Ret ())));
  try_ "SEQ on an UNTIL header" (fun () -> encode p (item header ~head:(h ~nx:Seq ())));
  try_ "NEXT on an item" (fun () -> encode p (item (Skip (N 1)) ~head:(h ~nx:Next ())));
  try_ "an UNTIL header that is a START" (fun () -> encode p (item header ~st:Receive));
  try_ "MUX on PR >= k with a condition" (fun () ->
      encode p (run (Mux { d = r 0; a = r 0; b = r 0; pr = Some 3; inv_a = false; inv_b = false; w = 16 }) ~c:(c (Flag 0))));
  try_ "MUX on PR >= 256" (fun () -> encode p (run (Mux { d = r 0; a = r 0; b = r 0; pr = Some 256; inv_a = false; inv_b = false; w = 16 })));
  try_ "CMP on 17 bits" (fun () -> encode p (run (Cmp { f = None; a = r 0; b = r 0; kind = Eq; neg = false; inv_b = false; chain = false; w = 17 })));
  try_ "HUNT bound 511" (fun () -> encode p (item (Hunt { pattern = 0; len = 1; bound = Bits 511 })));
  try_ "FSH bits [12, 12)" (fun () -> encode p (run (Fsh { d = r 0; a = r 0; k = 0; lo = 12; w = 12; accum = false; inv = false })));
  [%expect {|
    dl 8: RUN nop: dl = 8 does not fit 3 bits
    r32: register r32: the RF has 32 words
    flag 34: flag f34: there are 34 flags
    DATA constant count 16 of 16: DATA: a constant count 16, 0..15 (more: all)
    BR on IMM: NX 3 not allowed on this word
    JMP on an expect: NX 2 not allowed on this word
    BR on a reserved: NX 3 not allowed on this word
    FAIL on TIMED: NX 7 not allowed on this word
    NEXT on TIMED: NX 1 not allowed on this word
    hold 2^27: TIMED: to = 134217728 does not fit 27 bits
    floor 2^20: TIMED floor 1048576: 20 bits (a larger one: a chain)
    length pair at r1: TIMED length: a pair starts at an even register, not r1
    elapsed 25 bits: ~elapsed: width 25, 1..24
    elapsed 20 bits at r3: ~elapsed: a pair starts at an even register, not r3
    data of a flag, 2 bits: DATA of a flag: 1 bit, not 2
    data past the RF: DATA: r30..r32 past the RF (32 words)
    slot 4: condition source slot 4: there are 4
    set 8: mid 8: 7 sets
    set on an INF word: MID on a word that is not a step's first
    set on an item not a START: MID on a word that is not a step's first
    JMP on an UNTIL header: NX 2 not allowed on this word
    RET on an UNTIL header: NX 5 not allowed on this word
    SEQ on an UNTIL header: NX 0 not allowed on this word
    NEXT on an item: NX 1 not allowed on this word
    an UNTIL header that is a START: an UNTIL header is a run word, not a START
    MUX on PR >= k with a condition: MUX on PR >= 3: C holds k (give C = FALSE)
    MUX on PR >= 256: MUX: PR >= 256: C holds 0..255
    CMP on 17 bits: cmp: width 17, 1..16
    HUNT bound 511: HUNT bound 511: 0..510 (else a register)
    FSH bits [12, 12): FSH: bits [12, 12) are empty
    |}]
