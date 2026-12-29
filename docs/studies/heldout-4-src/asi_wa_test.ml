(* asi_wa: asi_test.ml for asi_wa.ml: the 4 shared open-drain lanes, a
   pulse a low (uio 0 negative, uio 1 positive).
   AS-i slave: the bench is the master. It drives each request as APM
   pulses on an / ap (2 us low (asi_wa) from each current edge, on the 3 us
   half-bit grid; bit time 6 us, or 0.5 % slow), then decodes the slave's
   pulses (falls on an / ap): the response's start pulse must come 93..96 us (5580..5760
   cycles) after the request's (1.5..2 bit times of slave pause), its pulses on the
   3 us grid (180 cycles), negative first, alternating, the end pulse
   positive 36 us after the start, parity even. A request to another
   address, with a parity error or with a pulse missing gets no answer. *)
open Protodsl
open Dut
open Harness
module I = Interp

let cell = 180

(* request bits ST SB A4..A0 I4..I0 PB EB, PB even over SB..I0 *)
let request ?(bad_parity = false) ~sb ~a ~i () =
  let bits = (false :: sb :: List.init 5 (fun k -> (a lsr (4 - k)) land 1 = 1)) @ List.init 5 (fun k -> (i lsr (4 - k)) land 1 = 1) in
  let pb = List.fold_left (fun x y -> x <> y) false (List.tl bits) in
  bits @ [ pb <> bad_parity; true ]

(* the pulses (cell index, negative?) of a bit list *)
let pulses bits =
  let rec go k = function
    | [] -> []
    | [ b ] -> [ (k, not b) ]
    | b :: (c :: _ as r) -> ((k, not b) :: (if b = c then [ (k + 1, b) ] else [])) @ go (k + 2) r
  in
  go 0 bits

let run_case ?(rate = 1.0) ?(drop = -1) name ~frame ~cur ~want =
  Printf.printf "asi: %s\n" name;
  let bn = bench [ Proto.ir Asi_wa.asi_board ] [ ("an", [ (0, Proto.uio 0) ]); ("ap", [ (0, Proto.uio 1) ]); ("u2", [ (0, Proto.uio 2) ]); ("u3", [ (0, Proto.uio 3) ]) ] in
  let c = chip bn 0 in
  I.write c "asi_slave" "addr" (bits 5 0x0B);
  ignore (I.push c "asi_slave" "inputs" (bits 4 cur));
  I.start c "asi_slave" "slave";
  let t0 = 2000 in
  let ps = List.filteri (fun j _ -> j <> drop) (pulses frame) in
  let at k = t0 + int_of_float (Float.round (float_of_int (k * cell) *. rate)) in
  let on neg now = List.exists (fun (k, n) -> n = neg && now >= at k && now < at k + 120) ps in
  drive bn "an" (fun now -> if on true now then Some { I.value = false; enable = true } else None);
  drive bn "ap" (fun now -> if on false now then Some { I.value = false; enable = true } else None);
  run bn (t0 + 9000);
  let late = List.filter (fun (t, _) -> t > t0 + 5000) in
  let rn = List.filter_map (fun (t, v) -> if v then None else Some (t, true)) (late (edges bn "an"))
  and rp = List.filter_map (fun (t, v) -> if v then None else Some (t, false)) (late (edges bn "ap")) in
  let rs = List.sort compare (rn @ rp) in
  match want with
  | None -> check "no response" (rs = [])
  | Some (info, outs) ->
      check_eq "outputs FIFO" show_hexes [ outs ] (drain c "asi_slave" "outputs");
      (match rs with
      | [] -> check "a response" false
      | (s, _) :: _ ->
          Printf.printf "  (response start pulse %d cycles after the request's)\n" (s - t0);
          check "response start pulse 93..96 us (5580..5760) after the request's (slave pause 1.5..2 bits)" (s - t0 >= 5580 && s - t0 <= 5760);
          check "start pulse negative" (snd (List.hd rs));
          check "every pulse on the 3 us grid" (List.for_all (fun (t, _) -> (t - s) mod cell = 0) rs);
          let rec alt = function a :: (b :: _ as r) -> snd a <> snd b && alt r | _ -> true in
          check "pulses alternate in sign" (alt rs);
          let last = List.nth rs (List.length rs - 1) in
          check "end pulse positive, 36 us (n = 6) after the start" ((not (snd last)) && fst last - s = 6 * 6 * 60);
          let hi = List.sort_uniq compare (List.map2 (fun (r, _) (f, _) -> f - r) (List.sort compare (List.filter_map (fun (t, v) -> if v then None else Some (t, 0)) (late (edges bn "an" @ edges bn "ap")))) (List.sort compare (List.filter_map (fun (t, v) -> if v then Some (t, 0) else None) (late (edges bn "an" @ edges bn "ap"))))) in
          check_eq "each pulse 3 us (180) low" show_ints [ 180 ] hi;
          (* decode: bit j is the middle pulse at cell 2j: positive = 1 *)
          let mid j = match List.find_opt (fun (t, _) -> t - s = 2 * j * cell) rs with Some (_, n) -> Some (not n) | None -> None in
          let bs = List.init 7 mid in
          check "a middle pulse in every bit" (List.for_all Option.is_some bs);
          let bs = List.map (Option.value ~default:false) bs in
          let v = List.fold_left (fun a k -> (a lsl 1) lor if List.nth bs k then 1 else 0) 0 [ 1; 2; 3; 4 ] in
          check_eq "response I3..I0" show_hex info v;
          check "response parity even (I3..I0, PB)" (not (List.fold_left ( <> ) false (List.filteri (fun k _ -> k >= 1 && k <= 5) bs))))

let run () =
  run_case "data exchange to 11, outputs 0x5, inputs 0xA" ~frame:(request ~sb:false ~a:0x0B ~i:0x05 ()) ~cur:0xA ~want:(Some (0xA, 0x05));
  run_case "data exchange to 12 (not ours)" ~frame:(request ~sb:false ~a:0x0C ~i:0x05 ()) ~cur:0xA ~want:None;
  if Sys.getenv_opt "E2E_OUT" = None then begin
    run_case "write parameter 0x3 to 11 (echo)" ~frame:(request ~sb:true ~a:0x0B ~i:0x03 ()) ~cur:0x6 ~want:(Some (0x3, 0x13));
    run_case "data exchange, parity error" ~frame:(request ~bad_parity:true ~sb:false ~a:0x0B ~i:0x05 ()) ~cur:0xA ~want:None;
    run_case "data exchange, a pulse missing (the 5th)" ~drop:4 ~frame:(request ~sb:false ~a:0x0B ~i:0x05 ()) ~cur:0xA ~want:None;
    run_case "data exchange, master 0.5 % slow" ~rate:1.005 ~frame:(request ~sb:false ~a:0x0B ~i:0x0F ()) ~cur:0x1 ~want:(Some (0x1, 0x0F));
    run_case "data exchange, master 0.5 % fast" ~rate:0.995 ~frame:(request ~sb:false ~a:0x0B ~i:0x00 ()) ~cur:0xF ~want:(Some (0xF, 0x00))
  end
