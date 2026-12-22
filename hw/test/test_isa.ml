(* The engine word format: every field's position, no overlaps, and
   encode/decode round trips on representative words. *)
module Isa = Js_asic.Isa
open Isa

let p = default
let printf = Printf.printf

let%expect_test "layout: field positions (default params)" =
  check_params p;
  let show_fields l = String.concat " " (List.map (fun (f : field) -> Printf.sprintf "%s[%d:%d]" f.name (f.lo + f.width - 1) f.lo) l) in
  let head = List.filteri (fun i _ -> i < 5) (layout p (Run_op 0)) in
  printf "head: %s\n" (show_fields head);
  List.iter
    (fun shape ->
      let body = List.filteri (fun i _ -> i >= 5) (layout p shape) in
      printf "%-12s %s\n" (shape_name shape) (show_fields body))
    all_shapes;
  [%expect {|
    head: u[63:62] nx[61:59] t[58:50] am[49:46] ai[45:45]
    RUN nop      op[44:41] c[40:33] dl[32:30] inf[29:29]
    RUN add      op[44:41] c[40:33] dl[32:30] inf[29:29] d[5:0] a[11:6] b[17:12] w[21:18] cin[23:22] inv_a[24:24] inv_b[25:25]
    RUN logic    op[44:41] c[40:33] dl[32:30] inf[29:29] d[5:0] a[11:6] b[17:12] w[21:18] lut[25:22]
    RUN cmp      op[44:41] c[40:33] dl[32:30] inf[29:29] f[5:0] a[11:6] b[17:12] kind[20:18] chain[21:21]
    RUN fsh      op[44:41] c[40:33] dl[32:30] inf[29:29] d[5:0] a[11:6] b[17:12] w[21:18] k[25:22] accum[26:26]
    RUN fshp     op[44:41] c[40:33] dl[32:30] inf[29:29] d[5:0] a[11:6] b[17:12] w[21:18] left[22:22] byb[23:23]
    RUN mux      op[44:41] c[40:33] dl[32:30] inf[29:29] d[5:0] a[11:6] b[17:12] sel[25:18]
    RUN bset     op[44:41] c[40:33] dl[32:30] inf[29:29] d[5:0] a[11:6] k[15:12] v[23:16]
    RUN btst     op[44:41] c[40:33] dl[32:30] inf[29:29] f[5:0] a[11:6] k[15:12]
    RUN sel      op[44:41] c[40:33] dl[32:30] inf[29:29] d[5:0] a[11:6] b[17:12]
    RUN fop      op[44:41] c[40:33] dl[32:30] inf[29:29] f[5:0] x[12:6] y[19:13] lut[27:20]
    RUN pop      op[44:41] c[40:33] dl[32:30] inf[29:29] d[5:0] fl[6:6] ch[9:7] j[12:10] last[13:13] wait[14:14] k[18:15] w[22:19]
    RUN push     op[44:41] c[40:33] dl[32:30] inf[29:29] a[5:0] fl[6:6] ch[9:7] j[12:10] last[13:13]
    RUN thr      op[44:41] c[40:33] dl[32:30] inf[29:29] a[5:0] ch[8:6]
    RUN sld      op[44:41] c[40:33] dl[32:30] inf[29:29] a[5:0] b[11:6] i[14:12]
    RUN drv      op[44:41] c[40:33] dl[32:30] inf[29:29] pin[2:0] level[4:3]
    IMM add      op[44:41] dl[40:38] inf[37:37] d[5:0] a[11:6] imm[27:12] w[31:28] cin[33:32] inv_a[34:34] inv_b[35:35]
    IMM logic    op[44:41] dl[40:38] inf[37:37] d[5:0] a[11:6] imm[27:12] w[31:28] lut[35:32]
    IMM cmp      op[44:41] dl[40:38] inf[37:37] f[5:0] a[11:6] imm[27:12] kind[30:28] chain[31:31]
    IMM mux      op[44:41] dl[40:38] inf[37:37] d[5:0] a[11:6] imm[27:12] sel[35:28]
    IMM sel      op[44:41] dl[40:38] inf[37:37] d[5:0] a[11:6] imm[27:12]
    IMM push     op[44:41] dl[40:38] inf[37:37] pad[11:0] imm[27:12] ch[30:28] j[33:31] last[34:34]
    TIMED        c[7:0] ts[8:8] to[32:9] e[38:33] ew[42:39] cont[43:43]
    ITEM data    kind[44:42] rc[41:39] rx[38:38] hs[37:37] st[36:35] r[5:0] fl[6:6] len[14:7] x[20:15] ct[21:21] into[27:22]
    ITEM const   kind[44:42] rc[41:39] rx[38:38] hs[37:37] st[36:35] value[15:0] len[19:16] reps[27:20] expect[28:28]
    ITEM skip    kind[44:42] rc[41:39] rx[38:38] hs[37:37] st[36:35] x[5:0] n[17:6]
    ITEM stream  kind[44:42] rc[41:39] rx[38:38] hs[37:37] st[36:35] ch[2:0] else[3:3] x[9:4] n[21:10] into_en[22:22] into[25:23]
    ITEM until   kind[44:42] rc[41:39] rx[38:38] hs[37:37] st[36:35] ch[2:0] else[3:3] until[11:4] count[17:12] ok[23:18]
    ITEM check   kind[44:42] rc[41:39] rx[38:38] hs[37:37] st[36:35] par[0:0] ok[6:1]
    ITEM hunt    kind[44:42] rc[41:39] rx[38:38] hs[37:37] st[36:35] pattern[15:0] len[19:16] x[25:20]
    |}]

let%expect_test "no two fields overlap" =
  let count p = List.length (List.concat_map (overlaps p) all_shapes) in
  List.iter
    (fun (what, p) -> printf "%s: %d layouts, %d problems\n" what (List.length all_shapes) (count p))
    [ ("default", p); ("pc_bits 10", { p with pc_bits = 10 }); ("small", { p with rf_words = 16; flags = 16; pins = 2; slots = 2; stables = 1; channels = 1; contexts = 2; on_entries = 1 }) ];
  (* a word too full is caught *)
  (try check_params { p with pc_bits = 12 } with Invalid_argument m -> printf "pc_bits 12: %s\n" m);
  [%expect {|
    default: 30 layouts, 0 problems
    pc_bits 10: 30 layouts, 0 problems
    small: 30 layouts, 0 problems
    pc_bits 12: layout: RUN fsh: inf overlaps accum; RUN fop: dl overlaps lut; RUN fop: inf overlaps lut; IMM add: dl overlaps inv_b; IMM add: inf overlaps inv_a; IMM logic: dl overlaps lut; IMM logic: inf overlaps lut; IMM mux: dl overlaps sel; IMM mux: inf overlaps sel; IMM push: inf overlaps last; TIMED: am overlaps cont; TIMED: ai overlaps ew
    |}]

let r i = R i
let c ?(inv = false) src = { inv; src }
let none = c False
let h ?(nx = Next) ?(t = 0) ?(am = 0) ?(ai = false) () = { nx; t; am; ai }
let run ?(c = none) ?(dl = 0) ?(inf = false) ?head op = { head = Option.value head ~default:(h ()); body = Run { c; dl; inf; op } }
let imm ?(dl = 0) ?(inf = false) ?head op = { head = Option.value head ~default:(h ()); body = Imm { dl; inf; op } }
let timed ?head t = { head = Option.value head ~default:(h ~nx:Seq ()); body = Timed t }
let item ?head ?(rc = 0) ?(rx = false) ?(hs = false) ?st payload = { head = Option.value head ~default:(h ~nx:Seq ()); body = Item { rc; rx; hs; st; payload } }

let words =
  [
    (* head: every NX, a target, armed entries, inherit *)
    run Nop ~head:(h ~nx:Seq ());
    run Nop ~head:(h ~nx:Jmp ~t:511 ());
    run Nop ~c:(c ~inv:true (Flag 39)) ~head:(h ~nx:Br ~t:17 ~am:0b1010 ());
    run Nop ~head:(h ~nx:Call ~t:300 ~ai:true ());
    run Nop ~head:(h ~nx:Ret ~am:0b1111 ());
    run Nop ~head:(h ~nx:Done ());
    run Nop ~head:(h ~nx:Fail ~t:255 ());
    (* RUN ops *)
    run (Add { d = r 3; a = r 3; b = Zero; w = 8; cin = C1; inv_a = false; inv_b = false }) ~dl:1;
    run (Add { d = r 39; a = r 0; b = r 1; w = 16; cin = Cy; inv_a = true; inv_b = true }) ~inf:true;
    run (Logic { d = Pr; a = r 5; b = Zero; w = 5; lut = 0b1100 });
    run (Cmp { f = 31; a = r 2; b = r 4; kind = Ge; chain = true }) ~dl:1 ~c:(c (Flag 31)) ~head:(h ~nx:Br ~t:40 ());
    run (Fsh { d = r 7; a = Zero; b = r 6; w = 16; k = 13; accum = true });
    run (Fshp { d = Elv 1; a = r 1; b = Crcv 0; w = 12; left = true; byb = false });
    run (Mux { d = r 8; a = r 9; b = r 10; sel = By (Has_thr 5) });
    run (Mux { d = r 8; a = r 11; b = r 8; sel = Pr_ge 30 });
    run (Bset { d = r 12; a = r 12; k = 15; c = c ~inv:true (Stable 5) });
    run (Btst { f = 0; a = Elv 0; k = 7 });
    run (Sel { d = r 13; a = r 14; b = r 15 });
    run (Fop { f = 20; x = Rises 7; y = Slot 7; lut = 0xe8 }) ~c:(c (Falls 0));
    run (Pop { d = Reg (r 16); ch = 5; j = 6; last = false; wait = true; k = 8; w = 8 });
    run (Pop { d = Flg 21; ch = 0; j = 1; last = true; wait = false; k = 15; w = 1 });
    run (Push { a = Reg (r 17); ch = 4; j = 0; last = true });
    run (Push { a = Flg 22; ch = 3; j = 7; last = false });
    run (Thr { a = r 18; ch = 2 });
    run (Sld { a = r 19; b = r 20; i = 5 });
    run (Drv { pin = 7; level = Released }) ~dl:7;
    (* IMM ops *)
    imm (Iadd { d = r 3; a = r 3; imm = 0xffff; w = 4; cin = C0; inv_a = false; inv_b = true }) ~dl:1;
    imm (Ilogic { d = r 21; a = Zero; imm = 0xd555; w = 16; lut = 0b1010 }) ~head:(h ~nx:Fail ~t:3 ());
    imm (Icmp { f = 1; a = r 22; imm = 6000; kind = Lt; chain = false }) ~inf:true;
    imm (Imux { d = r 23; a = r 23; imm = 13; sel = Pr_ge 15 });
    imm (Isel { d = r 24; a = r 25; imm = 0 });
    imm (Ipush { imm = 0x1ff; ch = 1; j = 0; last = true }) ~head:(h ~nx:Jmp ~t:9 ());
    (* TIMED *)
    timed { c = none; len = Cycles 1320; elapsed = None; cont = false } ~head:(h ~nx:Jmp ~t:42 ());
    timed { c = c (Level 1); len = Cycles 0xffffff; elapsed = Some (r 30, 14); cont = false } ~head:(h ~t:99 ());
    timed { c = c (Falls 1); len = From { r = r 31; two = true; floor = 0x1ffff }; elapsed = Some (Elv 0, 24); cont = false };
    timed { c = c ~inv:true (Slot 2); len = Cycles 1; elapsed = None; cont = true } ~head:(h ~nx:Ret ~t:7 ());
    timed { c = c True; len = From { r = r 0; two = false; floor = 1 }; elapsed = Some (r 1, 16); cont = false };
    (* ITEMs *)
    item (Data { src = Reg (r 2); len = 11; count = All; into = None }) ~st:Send ~rc:7;
    item (Data { src = Reg (r 4); len = 64; count = Upto (r 33); into = None }) ~hs:true;
    item (Data { src = Reg (r 0); len = 255; count = Rest; into = Some (Reg (r 20)) }) ~head:(h ~nx:Jmp ~t:5 ());
    item (Data { src = Flg 9; len = 1; count = All; into = Some (Flg 10) }) ~rx:true ~hs:true;
    item (Const { value = 0; len = 16; reps = 8; expect = false });
    item (Const { value = 0b100; len = 3; reps = 256; expect = true }) ~head:(h ~t:200 ()) ~st:Receive;
    item (Skip (N 2));
    item (Skip (In (r 6))) ~head:(h ~nx:Call ~t:64 ());
    item (Stream { ch = 0; has_else = true; words = In (r 7); into = Some 1 }) ~head:(h ~t:77 ());
    item (Stream { ch = 5; has_else = false; words = N 4095; into = None });
    item (Until { ch = 2; has_else = true; until = c (Stable 0); count_to = r 8; ok = Some 3 }) ~head:(h ~t:88 ());
    item (Until { ch = 2; has_else = false; until = none; count_to = Elv 0; ok = None });
    item (Check { parity = false; ok = Some 39 });
    item (Check { parity = true; ok = None }) ~head:(h ~nx:Ret ());
    item (Hunt { pattern = 0xd555; len = 16; within = None }) ~st:Receive;
    item (Hunt { pattern = 0; len = 1; within = Some (r 9) }) ~st:Receive ~head:(h ~t:123 ());
  ]

let%expect_test "encode/decode round trip" =
  let bad = ref 0 in
  List.iter
    (fun w ->
      let x = encode p w in
      let back = decode p x in
      if back <> w then incr bad;
      printf "%016Lx %s%s\n" x (show w) (if back = w then "" else "\n  decodes as " ^ show back))
    words;
  printf "%d words, %d mismatches\n" (List.length words) !bad;
  [%expect {|
    000000b400000000 RUN nop | c false dl 0 | seq t 0 am 0
    17fc00b400000000 RUN nop | c false dl 0 | jmp t 511 am 0
    1846814e00000000 RUN nop | c ~f39 dl 0 | br t 17 am a
    24b020b400000000 RUN nop | c false dl 0 | call t 300 am 0 ai
    2803c0b400000000 RUN nop | c false dl 0 | ret t 0 am f
    300000b400000000 RUN nop | c false dl 0 | done t 0 am 0
    3bfc00b400000000 RUN nop | c false dl 0 | fail t 255 am 0
    080002b44063f0c3 RUN add r3 := r3 + zero + 1 /8 | c false dl 1 | next t 0 am 0
    080002b423801027 RUN add r39 := ~r0 + ~r1 + cy /16 | c false dl 0 inf | next t 0 am 0
    080004b40317f17e RUN logic pr := lutc(r5, zero) /5 | c false dl 0 | next t 0 am 0
    18a0063e402c409f RUN cmp f31 := r2 ge r4 chain | c f31 dl 1 | br t 40 am 0
    080008b407406fc7 RUN fsh r7 := acc | (r6:zero) >> 13 /16 | c false dl 0 | next t 0 am 0
    08000ab40073b07c RUN fshp elv1 := r1 crcv0 << by pr /12 | c false dl 0 | next t 0 am 0
    08000cb40164a248 RUN mux r8 := has_thr5 ? r9 : r10 | c false dl 0 | next t 0 am 0
    08000cb4027882c8 RUN mux r8 := pr>=30 ? r11 : r8 | c false dl 0 | next t 0 am 0
    08000eb400cdf30c RUN bset r12 := r12[15] <- ~stable5 | c false dl 0 | next t 0 am 0
    080010b400007f40 RUN btst f0 := elv0[7] | c false dl 0 | next t 0 am 0
    080012b40000f38d RUN sel pr := r14; r13 := r15 | c false dl 0 | next t 0 am 0
    080014700e88edd4 RUN fop f20 := lute8(rises7, slot7, c) | c falls0 dl 0 | next t 0 am 0
    080016b400445a90 RUN pop r16 := ch5[6] >> 8 /8 wait | c false dl 0 | next t 0 am 0
    080016b4000fa455 RUN pop f21 := ch0[1] >> 15 /1 last | c false dl 0 | next t 0 am 0
    080018b400002211 RUN push ch4[0] := r17 last | c false dl 0 | next t 0 am 0
    080018b400001dd6 RUN push ch3[7] := f22 | c false dl 0 | next t 0 am 0
    08001ab400000092 RUN thr ch2 := r18 | c false dl 0 | next t 0 am 0
    08001cb400005513 RUN sld stable5 := r20:r19 | c false dl 0 | next t 0 am 0
    08001eb5c0000017 RUN drv pin7 released | c false dl 7 | next t 0 am 0
    480002484ffff0c3 IMM add r3 := r3 + ~0xffff + 0 /4 | dl 1 | next t 0 am 0
    780c040a0d555fd5 IMM logic r21 := luta(zero, 0xd555) /16 | dl 0 | fail t 3 am 0
    4800062021770581 IMM cmp f1 := r22 lt 0x1770 | dl 0 inf | next t 0 am 0
    48000c08f000d5d7 IMM mux r23 := pr>=15 ? 0xd : r23 | dl 0 | next t 0 am 0
    4800120000000658 IMM sel pr := r25; r24 := 0x0 | dl 0 | next t 0 am 0
    50241804101ff000 IMM push ch1[0] := 0x1ff last | dl 0 | jmp t 9 am 0
    90a8007e000a505a TIMED false len 1320 | jmp t 42 am 0
    898c06bdfffffe29 TIMED pin1 len 16777215 elapsed r30/14 | next t 99 am 0
    800003fbffffbf39 TIMED falls1 len r31:+1 floor 131071 elapsed elv0/24 | seq t 0 am 0
    a81c087e000002c2 TIMED ~slot2 len 1 cont | ret t 7 am 0
    800007820001015b TIMED true len r0 floor 1 elapsed r1/16 | seq t 0 am 0
    c00003880fdf8582 ITEM data r2 /11 | rc 7 send | seq t 0 am 0
    c00000200fd0a004 ITEM data r4 /64 upto r33 | rc 0 hs | seq t 0 am 0
    d0140000053fff80 ITEM data r0 /255 rest into r20 | rc 0 | jmp t 5 am 0
    c0000060029f80c9 ITEM data f9 /1 into f10 | rc 0 rx hs | seq t 0 am 0
    c0000400007f0000 ITEM reserved 0x0 /16 x8 | rc 0 | seq t 0 am 0
    cb2004101ff20004 ITEM expect 0x4 /3 x256 | rc 0 receive | next t 200 am 0
    c0000800000000bf ITEM skip 2 | rc 0 | seq t 0 am 0
    e100080000000006 ITEM skip r6 | rc 0 | call t 64 am 0
    c9340c0000c00078 ITEM stream ch0 words r7 else into ch1 | rc 0 | next t 77 am 0
    c0000c00003ffff5 ITEM stream ch5 words 4095 | rc 0 | seq t 0 am 0
    c9601000000c848a ITEM until ch2 stable0 count r8 ok f3 else | rc 0 | next t 88 am 0
    c000100000ffd5a2 ITEM until ch2 false count elv0 ok - | rc 0 | seq t 0 am 0
    c00014000000004e ITEM check crc ok f39 | rc 0 | seq t 0 am 0
    e80014000000007f ITEM check parity ok - | rc 0 | ret t 0 am 0
    c000181003ffd555 ITEM hunt 0xd555 /16 within - | rc 0 receive | seq t 0 am 0
    c9ec181000900000 ITEM hunt 0x0 /1 within r9 | rc 0 receive | next t 123 am 0
    53 words, 0 mismatches
    |}]

let%expect_test "fields that do not fit are refused" =
  let try_ what f = match f () with _ -> printf "%s: accepted\n" what | exception Invalid_argument m -> printf "%s: %s\n" what m in
  try_ "dl 8" (fun () -> encode p (run Nop ~dl:8));
  try_ "r40" (fun () -> encode p (run (Thr { a = r 40; ch = 0 })));
  try_ "flag 40" (fun () -> encode p (run (Btst { f = 40; a = r 0; k = 0 })));
  try_ "BR on IMM" (fun () -> encode p (imm (Isel { d = r 0; a = r 0; imm = 0 }) ~head:(h ~nx:Br ())));
  try_ "JMP on an expect" (fun () -> encode p (item (Const { value = 1; len = 1; reps = 1; expect = true }) ~head:(h ~nx:Jmp ())));
  try_ "FAIL on TIMED" (fun () -> encode p (timed { c = none; len = Cycles 1; elapsed = None; cont = false } ~head:(h ~nx:Fail ())));
  try_ "hold 2^24" (fun () -> encode p (timed { c = none; len = Cycles (1 lsl 24); elapsed = None; cont = false }));
  try_ "elapsed 20 bits in a word" (fun () -> encode p (timed { c = c True; len = Cycles 0; elapsed = Some (r 0, 20); cont = false }));
  try_ "data of a flag, 2 bits" (fun () -> encode p (item (Data { src = Flg 0; len = 2; count = All; into = None })));
  try_ "slot 8" (fun () -> encode p (run Nop ~c:(c (Slot 8))));
  [%expect {|
    dl 8: RUN nop: dl = 8 does not fit 3 bits
    r40: register r40: the RF has 40 words
    flag 40: flag f40: there are 40 flags
    BR on IMM: NX 3 not allowed on this word
    JMP on an expect: NX 2 not allowed on this word
    FAIL on TIMED: NX 7 not allowed on this word
    hold 2^24: TIMED: to = 16777216 does not fit 24 bits
    elapsed 20 bits in a word: ~elapsed into a register: width 20, 1..16
    data of a flag, 2 bits: DATA of a flag: 1 bit, not 2
    slot 8: condition source slot 8: there are 8
    |}]
