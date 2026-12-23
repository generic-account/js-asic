(* The bit unit's configuration tables (isa.ml section 10): line slots,
   contexts and CRC configurations, as the host writes them while the
   engine is idle. Plain OCaml, like Isa: the RTL (Bit_unit) takes field
   positions from here, the compiler and the tests build entries with it.

   Each entry packs its fields in the order of section 10 from bit 0 up,
   padded to whole bytes, low byte first (byte b of entry e of a table at
   [at]: address at + e * stride + b).

   Only what the bit unit reads is stored, each value once:
   - a pin field is a local pin or all 1s (none): no enable bit;
   - a line slot's timing fields are one union TP, laid out by TIM (a
     line's TIM never changes while it runs, so a field of another TIM is
     never read): pulses and clocked_by have no run-time lengths, and
     clocked_by no L0 / L1 (its min_period is the checker's);
   - a pulses symbol pair starts at one level (the DSL's rule), kept once;
   - a context region's enable is its parameter not being 0 (STF AFTER,
     CHR STOP) or a flag field not being none (CHR OK, WON).

   Line slot:
     TIM 2, TX RX CK pin_field_bits each, LN 2, IDLE 2, ORD 1, COD 2, TP:
       period      L0 timer_bits, R0 (EN 1, TWO 1, CP copy_bits), L1, R1,
                   SMP 2 (0 L1, 1 half, 2 three quarters), SJW 8
       clocked     L0, R0, L1, R1, EDGE 1 (0 Rise, 1 Fall), CKI 2, HOLD 16
       clocked_by  EDGE, HOLD at clocked's places
       pulses      READ 21 (L0's place: 0, where the symbols differ), then
                   Z0_LVL 2 (zero's and one's first level), Z0_LEN 20,
                   Z1_LVL 2, Z1_LEN 20, O0_LEN 20, O1_LVL 2, O1_LEN 20
   Context:
     LINE clog2 lines, CRC_EN 1, CRC clog2 crc_configs, PAR_EN 1,
     PAR_INIT 1, PAR_XOR 1, STF_AFTER 3 (0: no stuffing), STF_VAL 2 (0
     any, 1 a run of 0s, 2 of 1s), CHR_PAR 2 (0 none, 1 even, 2 odd),
     CHR_STOP 2 (0: no chars), CHR_OK flag_bits (none: no OK flag), MON 1,
     ARB 1, MON_IN 1, WON flag_bits (none: no won flag), H_REG pc_bits,
     H_MON pc_bits
   CRC: WIDTH_M1 5, POLY, INIT, XOR_OUT, RESIDUE crc_bits each. *)

type field = { name : string; lo : int; width : int }

let pin_bits (p : Isa.params) = Isa.clog2 p.pins

(* A pin field: a local pin, or all 1s for none. *)
let pin_field_bits (p : Isa.params) = Isa.clog2 (p.pins + 1)
let pin_none p = (1 lsl pin_field_bits p) - 1
let sym_bits = 20
let read_bits = sym_bits + 1 (* a pulses read point: inside a symbol of two segments *)
let hold_bits = 16

let pack l =
  List.rev (snd (List.fold_left (fun (lo, acc) (name, width) -> (lo + width, { name; lo; width } :: acc)) (0, []) l))

let at lo l = List.map (fun f -> { f with lo = f.lo + lo }) (pack l)

(* TP, by TIM (offsets from TP's bit 0). *)
let tp_fields (p : Isa.params) =
  let cb = Isa.copy_bits p and tb = p.timer_bits in
  let lens = pack [ ("l0", tb); ("r0_en", 1); ("r0_two", 1); ("r0_cp", cb); ("l1", tb); ("r1_en", 1); ("r1_two", 1); ("r1_cp", cb) ] in
  let o = List.fold_left (fun n f -> max n (f.lo + f.width)) 0 lens in
  lens
  @ at o [ ("smp", 2); ("sjw", 8) ]
  @ at o [ ("edge", 1); ("cki", 2); ("hold", hold_bits) ]
  @ pack [ ("read", read_bits); ("z0_lvl", 2); ("z0_len", sym_bits); ("z1_lvl", 2); ("z1_len", sym_bits); ("o0_len", sym_bits); ("o1_lvl", 2); ("o1_len", sym_bits) ]

let bits fields = List.fold_left (fun n f -> max n (f.lo + f.width)) 0 fields
let stride fields = (bits fields + 7) / 8

let line_fields (p : Isa.params) =
  let pf = pin_field_bits p in
  let common = pack [ ("tim", 2); ("tx", pf); ("rx", pf); ("ck", pf); ("ln", 2); ("idle", 2); ("ord", 1); ("cod", 2) ] in
  common @ List.map (fun f -> { f with lo = f.lo + bits common }) (tp_fields p)

let find fields name = match List.find_opt (fun f -> f.name = name) fields with Some f -> f | None -> Isa.err "Bit_config: no field %s" name
let line_field p name = find (line_fields p) name

let context_fields (p : Isa.params) =
  let fb = Isa.flag_bits p in
  pack
    [
      ("line", Isa.clog2 p.lines);
      ("crc_en", 1);
      ("crc", Isa.clog2 p.crc_configs);
      ("par_en", 1);
      ("par_init", 1);
      ("par_xor", 1);
      ("stf_after", 3);
      ("stf_val", 2);
      ("chr_par", 2);
      ("chr_stop", 2);
      ("chr_ok", fb);
      ("mon", 1);
      ("arb", 1);
      ("mon_in", 1);
      ("won", fb);
      ("h_reg", p.pc_bits);
      ("h_mon", p.pc_bits);
    ]

let crc_fields (p : Isa.params) =
  pack [ ("width_m1", 5); ("poly", p.crc_bits); ("init", p.crc_bits); ("xor_out", p.crc_bits); ("residue", p.crc_bits) ]

(* ------------------------------------------------------------------ *)
(* Entries                                                             *)
(* ------------------------------------------------------------------ *)

type timing =
  | Period of { smp : [ `L1 | `Half | `Three_quarters ]; sjw : int }
  | Clocked of { fall : bool; cki : Isa.level; hold : int }
  | Clocked_by of { fall : bool; hold : int }
  | Pulses of { zero : (Isa.level * int) * (Isa.level * int); one : (Isa.level * int) * (Isa.level * int) }

type coding = Nrz | Nrzi | Manchester
type runtime = { cp : int; two : bool } (* CP i (TWO: i low, i+1 high) *)

type line = {
  timing : timing;
  tx : int option;
  rx : int option;
  ck : int option;
  lanes : int; (* 1 .. 4 *)
  idle : Isa.level;
  lsb_first : bool;
  coding : coding;
  l0 : int; (* period: bit; clocked: t_low; pulses: read (0: where the symbols differ); clocked_by: min_period (not stored) *)
  l1 : int; (* period: sample (SMP = L1); clocked: t_high *)
  r0 : runtime option; (* period and clocked only *)
  r1 : runtime option;
}

let level_code l = Isa.code Isa.level_codes l

(* Bytes of an entry from field values (missing: 0). *)
let entry fields values =
  let n = stride fields in
  let b = Bytes.make n '\000' in
  List.iter
    (fun (name, v) ->
      let f = find fields name in
      if v < 0 || (f.width < 62 && v >= 1 lsl f.width) then Isa.err "Bit_config: %s = %d does not fit %d bits" name v f.width;
      for k = 0 to f.width - 1 do
        if (v lsr k) land 1 = 1 then (
          let pos = f.lo + k in
          Bytes.set b (pos / 8) (Char.chr (Char.code (Bytes.get b (pos / 8)) lor (1 lsl (pos mod 8)))))
      done)
    values;
  List.init n (fun i -> Char.code (Bytes.get b i))

let line_values (p : Isa.params) (l : line) =
  let pin name = function
    | None -> [ (name, pin_none p) ]
    | Some k ->
        if k < 0 || k >= p.pins then Isa.err "Bit_config: %s pin %d of %d" name k p.pins;
        [ (name, k) ]
  in
  let rt n = function None -> [] | Some { cp; two } -> [ (n ^ "_en", 1); (n ^ "_two", Bool.to_int two); (n ^ "_cp", cp) ] in
  let lens () = [ ("l0", l.l0); ("l1", l.l1) ] @ rt "r0" l.r0 @ rt "r1" l.r1 in
  let no_lens what ~l0 =
    if (l0 && l.l0 <> 0) || l.l1 <> 0 || l.r0 <> None || l.r1 <> None then Isa.err "Bit_config: a %s line has no %sL1 or run-time lengths" what (if l0 then "L0, " else "")
  in
  if l.lanes < 1 || l.lanes > 4 then Isa.err "Bit_config: %d lanes" l.lanes;
  let tim, tp =
    match l.timing with
    | Period { smp; sjw } ->
        if sjw < 0 || sjw > 255 then Isa.err "Bit_config: sjw %d" sjw;
        (0, lens () @ [ ("smp", match smp with `L1 -> 0 | `Half -> 1 | `Three_quarters -> 2); ("sjw", sjw) ])
    | Clocked { fall; cki; hold } -> (1, lens () @ [ ("edge", Bool.to_int fall); ("cki", level_code cki); ("hold", hold) ])
    | Clocked_by { fall; hold } ->
        (* L0 (min_period) is the checker's: not stored *)
        no_lens "clocked_by" ~l0:false;
        (2, [ ("edge", Bool.to_int fall); ("hold", hold) ])
    | Pulses { zero = (a, x), (b, y); one = (c, z), (d, w) } ->
        if a <> c then Isa.err "Bit_config: pulses symbols start with different levels";
        no_lens "pulses" ~l0:false;
        ( 3,
          [
            ("read", l.l0);
            ("z0_lvl", level_code a);
            ("z0_len", x);
            ("z1_lvl", level_code b);
            ("z1_len", y);
            ("o0_len", z);
            ("o1_lvl", level_code d);
            ("o1_len", w);
          ] )
  in
  [ ("tim", tim) ]
  @ pin "tx" l.tx @ pin "rx" l.rx @ pin "ck" l.ck
  @ [ ("ln", l.lanes - 1); ("idle", level_code l.idle); ("ord", Bool.to_int l.lsb_first) ]
  @ [ ("cod", match l.coding with Nrz -> 0 | Nrzi -> 1 | Manchester -> 2) ]
  @ tp

let line_bytes p l = entry (line_fields p) (line_values p l)

let context_bytes (p : Isa.params) (c : Isa.context) =
  let b = Bool.to_int in
  let none = Isa.flag_none p in
  let flag what = function
    | None -> [ (what, none) ]
    | Some f ->
        if f < 0 || f >= p.flags then Isa.err "Bit_config: %s flag %d" what f;
        [ (what, f) ]
  in
  let values =
    [ ("line", c.line); ("mon", b c.mon); ("arb", b c.arb); ("mon_in", b c.mon_in) ]
    @ (match c.crc with None -> [] | Some i -> [ ("crc_en", 1); ("crc", i) ])
    @ (match c.parity with None -> [] | Some (init, x) -> [ ("par_en", 1); ("par_init", b init); ("par_xor", b x) ])
    @ (match c.stuff with
      | None -> []
      | Some (after, v) ->
          if after < 1 || after > 7 then Isa.err "Bit_config: stuffed ~after:%d" after;
          [ ("stf_after", after); ("stf_val", match v with None -> 0 | Some false -> 1 | Some true -> 2) ])
    @ (match c.chars with
      | None -> flag "chr_ok" None
      | Some (par, stop, ok) ->
          if stop < 1 || stop > 3 then Isa.err "Bit_config: %d stop bits" stop;
          [ ("chr_par", match par with None -> 0 | Some `Even -> 1 | Some `Odd -> 2); ("chr_stop", stop) ] @ flag "chr_ok" ok)
    @ flag "won" c.won
    @ (match c.h_reg with None -> [] | Some t -> [ ("h_reg", t) ])
    @ match c.h_mon with None -> [] | Some t -> [ ("h_mon", t) ]
  in
  entry (context_fields p) values

type crc = { width : int; poly : int; init : int; xor_out : int }

(* The register after feeding xor_out's bits (bit width-1 first) from 0. *)
let residue c =
  let mask = (1 lsl c.width) - 1 in
  let feed reg bit =
    let f = bit lxor ((reg lsr (c.width - 1)) land 1) in
    ((reg lsl 1) lxor if f = 1 then c.poly else 0) land mask
  in
  let rec go reg k = if k < 0 then reg else go (feed reg ((c.xor_out lsr k) land 1)) (k - 1) in
  go 0 (c.width - 1)

let crc_bytes (p : Isa.params) c =
  if c.width < 1 || c.width > p.crc_bits then Isa.err "Bit_config: crc width %d" c.width;
  let m = (1 lsl c.width) - 1 in
  entry (crc_fields p)
    [ ("width_m1", c.width - 1); ("poly", c.poly land m); ("init", c.init land m); ("xor_out", c.xor_out land m); ("residue", residue c) ]
