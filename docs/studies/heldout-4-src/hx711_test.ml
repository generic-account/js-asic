(* HX711 reader against a behavioural HX711 (data sheet Fig. 2 and
   Table 3): DOUT falls when a conversion is ready; each PD_SCK rise
   shifts the next bit out 3 cycles (50 ns, under T2 = 0.1 us) later; the
   25th rise pulls DOUT high; the pulse count (25/26/27) sets the next
   conversion's gain; PD_SCK high > 60 us is power-down, and the low after
   it resets the gain to A/128. A new conversion is ready [conv] cycles
   after the last pulse (the real chip: 12.5 or 100 ms; shortened). *)
open Protodsl
open Dut
open Harness
module I = Interp

let ui = Proto.ui and uo = Proto.uo
let p = "hx711_reader"

type model = {
  mutable dout : bool;
  mutable ready_at : int;
  mutable data : int list; (* conversions still to give, 24-bit *)
  mutable cur : int;
  mutable k : int; (* rises seen in this read *)
  mutable last_rise : int;
  mutable prev_sck : bool;
  mutable high_since : int;
  mutable down : bool;
  mutable gains : int list; (* pulse counts of each finished read, newest first *)
  mutable pending : (int * bool) option; (* a DOUT change due *)
  mutable powerdowns : int;
}

let model data = { dout = true; ready_at = 500; data; cur = 0; k = 0; last_rise = 0; prev_sck = false; high_since = 0; down = false; gains = []; pending = None; powerdowns = 0 }
let conv = 3000

let level_of bn name = match bn.last.(net bn name) with Some v -> v | None -> true

let tick m bn t =
  let sck = level_of bn "sck" in
  (match m.pending with Some (c, v) when c <= t -> m.dout <- v; m.pending <- None | _ -> ());
  if sck && not m.prev_sck then begin
    m.high_since <- t;
    if not m.down then begin
      m.k <- m.k + 1;
      m.last_rise <- t;
      if m.k <= 24 then m.pending <- Some (t + 3, (m.cur lsr (24 - m.k)) land 1 = 1)
      else if m.k = 25 then m.pending <- Some (t + 3, true)
    end
  end;
  if (not sck) && m.prev_sck && m.down then begin
    (* leaving power-down: reset, gain A/128 *)
    m.down <- false; m.gains <- 0 :: m.gains; m.k <- 0; m.ready_at <- t + conv
  end;
  if sck && t - m.high_since > 3600 && not m.down then begin
    m.down <- true; m.powerdowns <- m.powerdowns + 1; m.dout <- true;
    if m.k > 0 then (m.gains <- m.k :: m.gains; m.k <- 0)
  end;
  (* a read ends 10 us after its last pulse's fall *)
  if (not sck) && m.k >= 25 && t - m.last_rise > 600 then begin
    m.gains <- m.k :: m.gains; m.k <- 0; m.ready_at <- t + conv
  end;
  if m.k = 0 && (not m.down) && t >= m.ready_at && m.dout then begin
    match m.data with
    | v :: r -> m.cur <- v; m.data <- r; m.dout <- false
    | [] -> ()
  end;
  m.prev_sck <- sck


let rises l = List.filter_map (fun (c, v) -> if v then Some c else None) l
let falls l = List.filter_map (fun (c, v) -> if v then None else Some c) l
let uniq l = List.sort_uniq compare l

let setup data =
  let bn = bench [ Proto.ir Hx711.hx711_board ] [ ("sck", [ (0, uo 0) ]); ("dout", [ (0, ui 0) ]) ] in
  let m = model data in
  drive bn "dout" (fun t -> tick m bn t; Some { I.value = m.dout; enable = true });
  (bn, m)

let check_clock bn =
  let e = edges bn "sck" in
  let r = rises e and f = falls e in
  let highs = List.map2 (fun a b -> b - a) (List.filteri (fun i _ -> i < List.length f) r) f in
  let lows = List.filter (fun d -> d < 1000) (List.map2 (fun a b -> b - a) (List.filteri (fun i _ -> i < List.length r - 1) f) (List.tl r)) in
  check_eq "PD_SCK high (T3) 1 us = 60 cycles, every pulse" show_ints [ 60 ] (uniq highs);
  check_eq "PD_SCK low between pulses (T4) 1 us = 60" show_ints [ 60 ] (uniq lows)

let reads () =
  print_endline "hx711 (1): reads at 25, 26, 27 pulses";
  let vals = [ 0x123456; 0x800000; 0x7FFFFF; 0xFFFFFF ] in
  let bn, m = setup vals in
  let c = chip bn 0 in
  let got = ref [] in
  List.iter
    (fun ex ->
      I.write c p "extra" (bits 2 ex);
      I.start c p "read_one";
      run_until ~limit:200_000 bn (fun () -> I.status c p <> I.Busy);
      got := !got @ drain c p "samples")
    [ 1; 2; 3; 1 ];
  run bn 1000;
  check_eq "samples (24-bit 2's complement, MSB first)" show_hexes vals !got;
  check_eq "pulses per read (Table 3: 25 A/128, 26 B/32, 27 A/64)" show_ints [ 25; 26; 27; 25 ] (List.rev m.gains);
  check_clock bn;
  (* T1: first rise >= 0.1 us (6 cycles) after DOUT falls *)
  let df = falls (edges bn "dout") and sr = rises (edges bn "sck") in
  let df = List.filter (fun d -> not (List.exists (fun r -> r > d - 300 && r <= d) sr)) df in (* the ready falls, not data bits *)
  let t1 = List.map (fun d -> List.find (fun r -> r > d) sr - d) df in
  Printf.printf "  (DOUT fall -> first PD_SCK rise: %s cycles)\n" (show_ints t1);
  check "T1 >= 6 cycles (0.1 us) each read" (List.for_all (fun x -> x >= 6) t1)

let stream_and_powerdown () =
  print_endline "hx711 (2): continuous reads, then power-down and wake";
  let bn, m = setup [ 1; 2; 3; 0x400000; 5 ] in
  let c = chip bn 0 in
  I.write c p "extra" (bits 2 1);
  I.start c p "stream_all";
  (* stop while it waits for the 5th DOUT fall (the model gives it [conv] after the 4th read) *)
  run_until ~limit:100_000 bn (fun () -> I.level c p "samples" = 4);
  run bn 500;
  I.stop c p;
  run bn 10;
  check_eq "streamed samples" show_hexes [ 1; 2; 3; 0x400000 ] (drain c p "samples");
  check_clock bn;
  let n0 = List.length (edges bn "sck") in
  I.start c p "power_down";
  run bn 6000;
  check_eq "power-down entered (PD_SCK high > 60 us)" show_int 1 m.powerdowns;
  ignore (I.push c p "wake" (bits 1 1));
  run_until ~limit:1000 bn (fun () -> I.status c p <> I.Busy);
  run bn 10;
  let e = List.filteri (fun i _ -> i >= n0) (edges bn "sck") in
  (match e with
  | [ (r, true); (f, false) ] -> Printf.printf "  (power-down high %d cycles)\n" (f - r); check "power-down high > 3600 cycles (60 us)" (f - r > 3600)
  | _ -> check ("one long PD_SCK pulse: " ^ show_edges e) false);
  (* after wake the gain is back to A/128: a read with 25 pulses gives 5 *)
  I.start c p "read_one";
  run_until ~limit:200_000 bn (fun () -> I.status c p <> I.Busy);
  check_eq "read after wake" show_hexes [ 5 ] (drain c p "samples")

let run () =
  reads ();
  stream_and_powerdown ()
