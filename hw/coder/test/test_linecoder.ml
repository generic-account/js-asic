(* Tests of the line coder (hw/coder): decode (encode bits) = bits for every
   code, the cells against independent reference encoders, stuff errors,
   flags, the hunt, and the bank packing (from docs/studies/linecode-src). *)
open Linecoder

(* ---- independent reference encoders (from the specs, not the tables) ---- *)

let ref_nrzi ~level bits =
  (* a 0 changes *)
  let l = ref level in
  List.map (fun b -> if not b then l := not !l; !l) bits

let ref_stuff_ones ~k bits =
  let run = ref 0 in
  List.concat_map
    (fun b ->
      if b then incr run else run := 0;
      if !run = k then (run := 0; [ b; false ]) else [ b ])
    bits

let ref_can bits =
  (* after 5 equal bits a complement, which starts the next run *)
  let last = ref None and run = ref 0 in
  List.concat_map
    (fun b ->
      (if Some b = !last then incr run else (last := Some b; run := 1));
      if !run = 5 then (last := Some (not b); run := 1; [ b; not b ]) else [ b ])
    bits

let ref_manchester bits = List.concat_map (fun b -> [ not b; b ]) bits

let ref_bmc ~level bits =
  let l = ref level in
  List.concat_map
    (fun b ->
      l := not !l;
      let c1 = !l in
      if b then l := not !l;
      [ c1; !l ])
    bits

let ref_ws2812 bits = List.concat_map (fun b -> [ true; b; false ]) bits
let ref_nec bits = List.concat_map (fun b -> if b then [ true; false; false; false ] else [ true; false ]) bits @ [ true ]
let ref_dcc bits = List.concat_map (fun b -> if b then [ true; false ] else [ true; true; false; false ]) bits
let ref_arinc bits = List.concat_map (fun b -> [ (b, not b); (false, false) ]) bits

let ref_ami bits =
  let p = ref false in
  List.concat_map (fun b -> if b then (let c = if !p then (false, true) else (true, false) in p := not !p; [ c; (false, false) ]) else [ (false, false); (false, false) ]) bits

let ref_spacewire bits =
  let d = ref false and s = ref false in
  List.map (fun b -> (if b = !d then s := not !s); d := b; (b, !s)) bits

(* APM from the Manchester wave (from a low line): a pulse at each transition, + on a rise, - on a fall *)
let ref_apm bits =
  let w = ref_manchester bits in
  let prev = ref false in
  List.map (fun l -> let c = (l && not !prev, (not l) && !prev) in prev := l; c) w

(* ---- tests ---- *)

let rnd n = List.init n (fun _ -> Random.bool ())
let fails = ref 0
let ok name cond = if not cond then (incr fails; Printf.printf "FAIL %s\n" name)

let roundtrip ?(level = false) c n =
  for _ = 1 to 200 do
    let bits = rnd n in
    let cells, _ = encode ~level c bits in
    let got, viol, _ = decode ~level c (levels cells) in
    ok (Printf.sprintf "%s roundtrip" c.name) (got = bits && viol = 0)
  done
let codes =
  [ nrz; inverted nrz; nrzi; nrzm; manchester; manchester_ii; biphase_mark; biphase_space; diff_manchester; miller; usb
  ; hdlc_nrz; hdlc_nrzi; can; ws2812; dshot; nec; sirc; dcc; joybus; peci; knx; arinc; spacewire; ami; apm ]

(* ---- the shared bank's tests and shared.v's vectors (linecode-2.md) ---- *)

let bytes_lsb l = List.concat_map (fun v -> List.init 8 (fun k -> (v lsr k) land 1 = 1)) l
let eth_frame payload = bytes_lsb ([ 0x55; 0x55; 0x55; 0x55; 0x55; 0x55; 0x55; 0xD5 ] @ payload)
let take_n n l = List.filteri (fun i _ -> i < n) l

(* scenarios: a bank of R rows and up to 6 ports, each a code and a
   direction, all at once (the events of every port interleaved, any gap) *)
let scenarios =
  [ ("eth", 8, [ (eth_tx, `Tx); (eth_rx, `Rx); (manchester, `Rx); (nrz, `Tx); ({ manchester_ii with name = "manchester II" }, `Tx); (inverted nrz, `Rx) ])
  ; ("usb", 8, [ (usb, `Tx); ({ usb with base = 1 }, `Rx); (nrz, `Tx); (usb, `Rx); (nrz, `Rx); ({ usb with base = 1 }, `Tx) ])
  ; ("can", 8, [ (can, `Tx); (can, `Rx); (biphase_mark, `Tx); (biphase_mark, `Rx); (can, `Rx); (biphase_mark, `Tx) ])
  ; ("pulses", 8, [ (ws2812, `Tx); (ws2812, `Rx); (nec, `Tx); (nec, `Rx); (ws2812, `Tx); (nec, `Rx) ])
  ; ("pairs", 8, [ (arinc, `Tx); (spacewire, `Tx); (arinc, `Tx); (nrzi, `Rx); (nrzi, `Tx); (spacewire, `Tx) ])
  ; ("ami", 8, [ (ami, `Tx); (arinc, `Tx); (nrzi, `Rx); (ami, `Tx); (nrzi, `Tx); (arinc, `Tx) ])
  ; ("asi", 8, [ (apm, `Tx); (manchester, `Rx); (nrz, `Tx); (apm, `Tx); (manchester, `Tx); (nrz, `Rx) ])
  ; ("mix16", 16, [ (usb, `Tx); (can, `Rx); (eth_tx, `Tx); ({ usb with base = 1 }, `Rx); (can, `Tx); (manchester, `Rx) ]) ]

let shared_tests () =
  (* 10BASE-T: the receiver hunts the SFD from any cell of the preamble on (the first k cells lost), then reads the payload *)
  for _ = 1 to 200 do
    let payload = List.init 16 (fun _ -> Random.int 256) in
    let cells = levels (fst (encode eth_tx (eth_frame payload))) in
    let k = Random.int 40 in
    let rx = List.init (Random.int 6) (fun _ -> false) @ List.filteri (fun i _ -> i >= k) cells in
    let got, _, _ = decode eth_rx rx in
    ok "eth: the hunt finds the SFD, the payload follows" (take_n 128 got = bytes_lsb payload)
  done;
  List.iter (fun (c : t) -> match check c with [] -> () | es -> List.iter (fun s -> ok (c.name ^ ": " ^ s) false) es) [ eth_tx; eth_rx ];
  (* packing: each code over the whole bank behaves as alone *)
  List.iter
    (fun (name, rows, ports) ->
      let tab, _, cs = pack ~rows (List.map fst ports) in
      List.iter2
        (fun (c0, dir) c ->
          ok (Printf.sprintf "%s: %s packed, checks" name c.name) (check ~max_states:rows c = []);
          if dir = `Tx && c0.aux <> Zout then
            for _ = 1 to 50 do
              let bits = rnd 30 in
              ok (Printf.sprintf "%s: %s packed = alone" name c.name)
                (levels (fst (encode c bits)) = levels (fst (encode c0 bits)))
            done)
        ports cs;
      Printf.printf "bank %-7s %2d of %2d rows: %s\n" name (Array.length tab) rows (String.concat ", " (List.map (fun (c : t) -> Printf.sprintf "%s @%d" c.name c.base) cs)))
    scenarios
let main () =
  Random.init 7;
  Printf.printf "%-22s %6s %s %s %s  %s\n" "coder" "states" "din" "dout" "aux" "cells a bit (min..max)";
  List.iter
    (fun c ->
      (match check c with [] -> () | es -> List.iter (fun s -> ok (c.name ^ ": " ^ s) false) es);
      let lo, hi = cells_per_bit c in
      Printf.printf "%-22s %6d %3s %4s %3s  %d..%d\n" c.name (states c) (if c.din then "x" else "") (if c.dout then "x" else "")
        (match c.aux with Off -> "" | Comp -> "~" | Zout -> "z") lo hi;
      if c.aux <> Zout then (roundtrip c 40; roundtrip ~level:true c 40))
    codes;
  (* against the references *)
  for _ = 1 to 300 do
    let bits = rnd 48 in
    let lv c = levels (fst (encode c bits)) in
    ok "usb = nrzi (stuff 6)" (lv usb = ref_nrzi ~level:false (ref_stuff_ones ~k:6 bits));
    ok "hdlc = stuff 5" (lv hdlc_nrz = ref_stuff_ones ~k:5 bits);
    ok "hdlc nrzi" (lv hdlc_nrzi = ref_nrzi ~level:false (ref_stuff_ones ~k:5 bits));
    ok "nrzi" (lv nrzi = ref_nrzi ~level:false bits);
    (* CAN from recessive idle (1) *)
    ok "can" (levels (fst (encode ~level:true can bits)) = ref_can bits);
    ok "manchester" (lv manchester = ref_manchester bits);
    ok "bmc" (lv biphase_mark = ref_bmc ~level:false bits);
    ok "ws2812" (lv ws2812 = ref_ws2812 bits);
    (* NEC: the stop burst comes with the last bit (a 0's deciding cell, or a 1's end up to state ends) *)
    ok "nec" (lv nec = ref_nec bits);
    ok "ami" (fst (encode ami bits) = ref_ami bits);
    ok "dcc" (lv dcc = ref_dcc bits);
    ok "arinc" (fst (encode arinc bits) = ref_arinc bits);
    ok "spacewire" (fst (encode spacewire bits) = ref_spacewire bits);
    ok "as-i apm" (fst (encode apm bits) = ref_apm bits);
    ok "usb aux" (List.for_all (fun (l, a) -> a = not l) (fst (encode usb bits)))
  done;
  (* USB: seven 1s (no change for 7 cells) is a stuff error *)
  let bad = ref_nrzi ~level:false [ false; true; true; true; true; true; true; true ] in
  let _, viol, _ = decode usb bad in
  ok "usb stuff error" (viol > 0);
  (* USB SYNC hunted, then the decoder in m = run 1: a packet's first 6 ones after SYNC's 1 are stuffed after 5 *)
  let sync = [ false; false; false; false; false; false; false; true ] in
  let pkt = rnd 40 in
  let cells, _ = encode usb (sync @ pkt) in
  let after = List.filteri (fun i _ -> i >= 8) (levels cells) in
  let st0 = Some { s = usb.m; pl = List.nth (levels cells) 7 } in
  let got, viol, _ = decode ~st0 usb after in
  ok "usb after the sync hunt" (got = pkt && viol = 0);
  (* HDLC: a flag after data is a violation (the receive ends there) *)
  let data = rnd 32 in
  let flag = [ false; true; true; true; true; true; true; false ] in
  let cells, st = encode hdlc_nrz data in
  let all = levels cells @ flag in
  let got, viol, _ = decode hdlc_nrz all in
  ok "hdlc closing flag" (viol = 1 && List.filteri (fun i _ -> i < 32) got = data);
  ignore st;
  (* CAN: 6 equal bits is a stuff error *)
  let _, viol, _ = decode ~level:true can [ false; false; false; false; false; false ] in
  ok "can stuff error" (viol = 1);
  (* Manchester: a decoder one cell off finds a violation, re-aligns and reads on *)
  let bits = [ true; true; false; true; false; false; true; true ] @ rnd 24 in
  let cells = levels (fst (encode manchester bits)) in
  let got, viol, _ = decode manchester (List.tl cells) in
  let tail = List.filteri (fun i _ -> i >= List.length got - 16) got in
  let want = List.filteri (fun i _ -> i >= List.length bits - 16) bits in
  ok (Printf.sprintf "manchester re-aligns (violations %d)" viol) (viol >= 1 && tail = want);
  shared_tests ();
  (* raw cells: the data bits, din / dout / inv applied, back to base *)
  let c = { (inverted nrzi) with base = 0 } in
  let st = ref (fresh c ~level:false) and lv = ref [] in
  let bits = rnd 40 in
  List.iter (fun d -> let l, a, tk, st' = tx_cell ~raw:true c !st ~d in ok "raw take, aux" (tk && a = not l); lv := l :: !lv; st := st') bits;
  ok "raw = nrzi inverted" (List.rev !lv = List.map not (ref_nrzi ~level:false (List.map not bits)));
  Printf.printf "%s (%d failures)\n" (if !fails = 0 then "all PASS" else "FAILED") !fails;
  exit (if !fails = 0 then 0 else 1)

let () = main ()
