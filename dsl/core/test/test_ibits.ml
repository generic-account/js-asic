(* Ibits (dsl/core/ibits.ml) against Hardcaml.Bits: every operator of
   Comb.S the interpreter's definitions use (and the rest of the common
   ones), on random operands of random widths up to Ibits.max_width; the
   same value, or both raise. test_ibits.exe [rounds]. *)
module B = Hardcaml.Bits
module I = Jscore.Ibits

let rounds = if Array.length Sys.argv > 1 then int_of_string Sys.argv.(1) else 20000
let fails = ref 0

let rnd w =
  let v = Random.bits () lor (Random.bits () lsl 30) lor (Random.bits () lsl 60) in
  let v = match Random.int 4 with 0 -> 0 | 1 -> -1 | _ -> v in
  B.of_int ~width:w v

let width () = match Random.int 4 with 0 -> 1 | 1 -> 1 + Random.int 4 | 2 -> 16 | _ -> 1 + Random.int I.max_width

let same name (b : unit -> B.t) (i : unit -> I.t) =
  let rb = try Ok (b ()) with e -> Error (Printexc.to_string e) in
  let ri = try Ok (i ()) with e -> Error (Printexc.to_string e) in
  match (rb, ri) with
  | Ok b, Ok i when B.width b = I.width i && B.to_string b = I.to_string i -> ()
  | Error _, Error _ -> ()
  | Ok b, Error _ when B.width b > I.max_width -> () (* Ibits' limit *)
  | _ ->
      incr fails;
      if !fails < 20 then
        Printf.printf "FAIL %s: bits %s, ibits %s\n" name
          (match rb with Ok b -> B.to_string b | Error e -> e)
          (match ri with Ok i -> I.to_string i | Error e -> e)

let () =
  Random.init 7;
  for _ = 1 to rounds do
    let w = width () in
    let a = rnd w and b = rnd w and c = rnd (if Random.int 8 = 0 then width () else w) in
    let s1 = rnd 1 in
    let ia = I.of_bits a and ib = I.of_bits b and ic = I.of_bits c and is1 = I.of_bits s1 in
    let k = Random.int (1 lsl min w 20) - if Random.bool () then 0 else 3 in
    let n = Random.int (w + 2) in
    let hi = Random.int (w + 1) and lo = Random.int (w + 1) - (if Random.int 20 = 0 then 1 else 0) in
    let op2 name fb fi = same name (fun () -> fb a b) (fun () -> fi ia ib); same (name ^ " mixed") (fun () -> fb a c) (fun () -> fi ia ic) in
    op2 "&:" B.( &: ) I.( &: );
    op2 "|:" B.( |: ) I.( |: );
    op2 "^:" B.( ^: ) I.( ^: );
    op2 "+:" B.( +: ) I.( +: );
    op2 "-:" B.( -: ) I.( -: );
    op2 "==:" B.( ==: ) I.( ==: );
    op2 "<>:" B.( <>: ) I.( <>: );
    op2 "<:" B.( <: ) I.( <: );
    op2 ">:" B.( >: ) I.( >: );
    op2 "<=:" B.( <=: ) I.( <=: );
    op2 ">=:" B.( >=: ) I.( >=: );
    op2 "<+" B.( <+ ) I.( <+ );
    op2 "@:" B.( @: ) I.( @: );
    if 2 * w <= I.max_width then (op2 "*:" B.( *: ) I.( *: ); op2 "*+" B.( *+ ) I.( *+ ));
    let opk name fb fi = same name (fun () -> fb a k) (fun () -> fi ia k) in
    opk "==:." B.( ==:. ) I.( ==:. );
    opk "<>:." B.( <>:. ) I.( <>:. );
    opk "<:." B.( <:. ) I.( <:. );
    opk ">:." B.( >:. ) I.( >:. );
    opk "<=:." B.( <=:. ) I.( <=:. );
    opk ">=:." B.( >=:. ) I.( >=:. );
    opk "+:." B.( +:. ) I.( +:. );
    opk "-:." B.( -:. ) I.( -:. );
    same "~:" (fun () -> B.( ~: ) a) (fun () -> I.( ~: ) ia);
    same "of_int" (fun () -> B.of_int ~width:w k) (fun () -> I.of_int ~width:w k);
    same "of_int neg" (fun () -> B.of_int ~width:w (-k)) (fun () -> I.of_int ~width:w (-k));
    same "zero" (fun () -> B.zero n) (fun () -> I.zero n);
    same "ones" (fun () -> B.ones n) (fun () -> I.ones n);
    same "select" (fun () -> B.select a hi lo) (fun () -> I.select ia hi lo);
    same "bit" (fun () -> B.bit a hi) (fun () -> I.bit ia hi);
    same "msb" (fun () -> B.msb a) (fun () -> I.msb ia);
    same "lsb" (fun () -> B.lsb a) (fun () -> I.lsb ia);
    same "sel_bottom" (fun () -> B.sel_bottom a n) (fun () -> I.sel_bottom ia n);
    (let r = 1 + Random.int I.max_width in same "uresize" (fun () -> B.uresize a r) (fun () -> I.uresize ia r));
    (let r = 1 + Random.int I.max_width in same "sresize" (fun () -> B.sresize a r) (fun () -> I.sresize ia r));
    same "sll" (fun () -> B.sll a n) (fun () -> I.sll ia n);
    same "srl" (fun () -> B.srl a n) (fun () -> I.srl ia n);
    same "sra" (fun () -> B.sra a n) (fun () -> I.sra ia n);
    (let r = Random.int 5 in same "repeat" (fun () -> B.repeat s1 (r * 3)) (fun () -> I.repeat is1 (r * 3)));
    (let r = Random.int 4 in same "repeat w" (fun () -> B.repeat a r) (fun () -> I.repeat ia r));
    same "mux2" (fun () -> B.mux2 s1 a b) (fun () -> I.mux2 is1 ia ib);
    same "mux2 mixed" (fun () -> B.mux2 s1 a c) (fun () -> I.mux2 is1 ia ic);
    same "mux2 sel" (fun () -> B.mux2 a b b) (fun () -> I.mux2 ia ib ib);
    (let sw = 1 + Random.int 4 in
     let sel = rnd sw in
     let l = List.init (1 + Random.int ((1 lsl sw) + 1)) (fun _ -> rnd w) in
     same "mux" (fun () -> B.mux sel l) (fun () -> I.mux (I.of_bits sel) (List.map I.of_bits l)));
    same "concat_lsb" (fun () -> B.concat_lsb [ a; s1; b ]) (fun () -> I.concat_lsb [ ia; is1; ib ]);
    same "concat_msb" (fun () -> B.concat_msb [ a; c ]) (fun () -> I.concat_msb [ ia; ic ]);
    same "bits_lsb" (fun () -> B.concat_msb (B.bits_lsb a)) (fun () -> I.concat_msb (I.bits_lsb ia));
    same "bits_msb" (fun () -> B.concat_lsb (B.bits_msb a)) (fun () -> I.concat_lsb (I.bits_msb ia));
    same "reverse" (fun () -> B.reverse a) (fun () -> I.reverse ia);
    same "to_int" (fun () -> B.of_int ~width:62 (B.to_int a)) (fun () -> I.of_int ~width:62 (I.to_int ia));
    same "to_bool" (fun () -> B.of_bool (B.to_bool a)) (fun () -> I.of_bool (I.to_bool ia));
    same "of_bool" (fun () -> B.of_bool (k land 1 = 1)) (fun () -> I.of_bool (k land 1 = 1));
    same "popcount" (fun () -> B.popcount a) (fun () -> I.popcount ia);
    same "round trip" (fun () -> a) (fun () -> I.of_bits (I.to_bits ia))
  done;
  if !fails > 0 then (Printf.printf "%d failure(s)\n" !fails; exit 1) else Printf.printf "ibits: %d rounds ok\n" rounds
