(* Small programs, one per isa.ml section 9 row (built as IR, so each shows
   exactly the construct), for the golden words of test_compile.ml. *)
open Protodsl.Ir

let pin pin_name pin_id kind = { pin_name; pin_id; kind; min_gap = None }
let pa = pin "pa" 1 Inout
let pb = pin "pb" 2 Output
let pc = pin "pc" 3 Input
let r ?(k = Var) name id width = { e = Reg (k, name, id); width }
let c b = { e = Const b; width = String.length b }
let op o l width = { e = Op (o, l); width }
let ( &: ) a b = op "&:" [ a; b ] a.width
let ( |: ) a b = op "|:" [ a; b ] a.width
let ( ^: ) a b = op "^:" [ a; b ] a.width
let ( +: ) a b = op "+:" [ a; b ] a.width
let ( -: ) a b = op "-:" [ a; b ] a.width
let ( ==: ) a b = op "==:" [ a; b ] 1
let ( <: ) a b = op "<:" [ a; b ] 1
let ( ~: ) a = op "~:" [ a ] a.width
let ( @: ) a b = { e = Concat [ a; b ]; width = a.width + b.width }
let sel a hi lo = { e = Select (a, hi, lo); width = hi - lo + 1 }
let mux s l = { e = Mux (s, l); width = (List.hd l).width }

(* vars: 16-bit x a b, 32-bit y p q, flags f g h, a 2-bit selector s *)
let x = r "x" 10 16
let a = r ~k:Param "a" 11 16
let b = r ~k:Param "b" 12 16
let y = r "y" 13 32
let p = r ~k:Param "p" 14 32
let q = r ~k:Param "q" 15 32
let f = r "f" 16 1
let g = r ~k:Param "g" 17 1
let h = r ~k:Param "h" 18 1
let s = r ~k:Param "s" 19 2
let n = r "n" 20 8
let rx_ch = { chan_name = "rx"; chan_id = 1; chan_width = 8; chan_depth = 16; to_host = true }
let tx_ch = { chan_name = "tx"; chan_id = 2; chan_width = 32; chan_depth = 8; to_host = false }
let line = { tx = Some pa; rx = Some pa; idle = High; bit_order = Lsb_first; coding = Nrz; timing = Period { bit = Cycles 20; sample = None; resync = None }; inverted = false; de = None }
let line_rt = { line with timing = Period { bit = Cycles_of (a +: c "0000000000000100", Some (Cycles 8)); sample = None; resync = None } }

let program body =
  {
    prog_name = "t";
    instances =
      [ { i_name = "t"; process = { p_name = "t"; transactions = [ { t_name = "t"; body } ] }; pins = [ (pa, Uio 0); (pb, Uo 0); (pc, Ui 0) ]; on = None } ];
    copies = [];
    engines = Protodsl.Chip.default;
    placed = [ ("t", "std") ];
  }

(* four steps of a word each, for CALL sharing *)
let piece = [ Assign (x, x +: a); Assign (x, x ^: b); Assign (y, y +: p); Assign (x, x &: a) ]

(* name, section 9 row, steps *)
let cases =
  [
    ("fop", "&: |: ^: (1-bit: FOP)", [ Assign (f, g &: ~:h) ]);
    ("logic", "&: |: ^: LOGIC, IMM LOGIC", [ Assign (x, (a |: b) ^: c "0000000011111111") ]);
    ("add", "+: -: ADD low word first, cin CY", [ Assign (y, p +: q); Assign (x, a -: c "0000000000000011") ]);
    ("cmp", "==: <: CMP chain, F on the last", [ Assign (f, p <: q); Assign (f, ~:(a ==: c "0000000000000111")) ]);
    ("not", "~: in place (INV, LUT, swap)", [ Assign (x, ~:a &: b) ]);
    ("concat", "concat: FSH pieces, ACCUM, BSET, IMM LOGIC", [ Assign (x, sel a 7 0 @: (sel b 3 0 @: (g @: c "101"))) ]);
    ("select", "select: FSH, BTST", [ Assign (x, sel y 23 8); Assign (f, sel a 3 3) ]);
    ("mux2", "mux2 on a 1-bit var: MUX on C, IMM MUX", [ Assign (x, mux g [ a; b ]); Assign (x, mux g [ a; c "0001001000110100" ]) ]);
    ("muxn", "mux n: SEL then MUX PR >= k", [ Assign (x, mux s [ a; b; c "0000000000000101"; a ]) ]);
    ( "shift",
      "log_shift: FSHP, the amount in a register",
      [ Assign (x, { e = Shift (sel a 3 0, [ b; sel b 14 0 @: c "0" ]); width = 16 }) ] );
    ("push", "push: PUSH per entry, LAST on the last", [ Push (rx_ch, sel a 7 0); Push (tx_ch, p) ]);
    ("pop", "pop: POP per word, WAIT first, LAST last", [ Pop (tx_ch, y) ]);
    ("branch", "branch: c's ops, BR folded into the compare", [ Branch (a ==: b, [ Assign (x, c "0000000000000001") ], [ Assign (x, c "0000000000000010") ]) ]);
    ("drive", "drive: DRV", [ Drive (pb, High) ]);
    ("fail", "fail: NX = FAIL on the run's last word, or a pure end word", [ Assign (x, a); Fail 3 ]);
    ( "machine",
      "machine ~on: MID on its first word; goto: NOP JMP",
      [ Machine { start = 0; states = [ (0, [ Drive (pb, Low); Goto 1 ]); (1, [ Drive (pb, High); Goto 0 ]); (2, []) ]; on = [ ({ e = Is (pc, Low); width = 1 }, 2) ] } ] );
    ("hold", "hold: TIMED C = FALSE (TS = 1 for cycles_of)", [ Hold (Cycles 100); Hold (Cycles_of (a, Some (Cycles 4))) ]);
    ( "wait",
      "wait c ~timeout ~else_: TIMED, BR, the else at PC+1",
      [ Wait ({ e = Is (pc, High); width = 1 }, Some (Cycles 50), None, [ Fail 1 ]); Drive (pb, Low) ] );
    ("send", "send: items, the first with ST; field DATA, reserved CONST", [ Send (line, [ Reserved (c "10100101"); Field { x = sel a 7 0 @: sel b 7 0; bits = None; into = None; order = None }; Field { x; bits = None; into = None; order = None } ]) ]);
    ( "receive",
      "receive ~hunt ~within: HUNT, expect CONST with its leaf",
      [ Receive (line, Some { pattern = c "1011"; within = Some (c "00100000"); else_ = [ Fail 4 ] }, [ Expect (c "01", [ Fail 5 ]); Field { x; bits = None; into = None; order = None } ]) ] );
    ( "counted",
      "receive stream ~count: the UNTIL header, the setup's last word",
      [ Receive (line, None, [ Crc { width = 8; poly = 0x07; init = 0; xor_out = 0; ok = Some f; over = [ Stream { ch = rx_ch; words = None; until = Some { e = Is (pc, High); width = 1 }; count = Some n; into = None; else_ = None; keep = false } ] } ]) ] );
    ( "setup",
      "end of a run: a run-time length into its own register, the first item's work",
      [ Send (line_rt, [ Field { x = a +: b; bits = None; into = None; order = None } ]) ] );
    ( "frame_test",
      "a test in a frame: HS on the item before, INF words, arms",
      [ Send (line, [ Reserved (c "1"); Branch (g, [ Field { x; bits = None; into = None; order = None } ], [ Reserved (c "00") ]); Reserved (c "1") ]) ] );
    ("call", "a piece met twice: CALL on the word before, RET on its last", [ Assign (f, g) ] @ piece @ [ Assign (f, h) ] @ piece @ [ Assign (f, g) ]);
    ("call_entry", "a piece at the entry: not called (a table points at it)", piece @ [ Assign (f, g) ] @ piece);
    ("call_arm", "a piece at an arm's start: not called (the BR before)", [ Assign (f, h) ] @ piece @ [ Assign (f, g); Branch (f, piece, []) ]);
    ( "call_join",
      "a piece after a join: not called (the branch jumps into it)",
      let pb = Branch (f, [ Assign (x, a) ], []) :: List.tl piece in
      pb @ [ Assign (f, g); Branch (f, pb, []) ] );
    ("call_rest", "a piece at the entry: its rest called", piece @ [ Assign (f, g) ] @ piece @ [ Assign (f, h) ]);
    ( "data_msb",
      "a field over 255 bits MSB first: whole words of 240 bits at most from the top, then the bottom",
      [ Send ({ line with bit_order = Msb_first }, [ Field { x = r "wide" 21 300; bits = None; into = None; order = None } ]) ] );
    ( "data_lsb",
      "a field over 255 bits LSB first: from the bottom",
      [ Send (line, [ Field { x = r "wide" 21 300; bits = None; into = None; order = None } ]) ] );
  ]
