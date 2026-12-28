(* DHT22: host (chip 0) against the sensor model (chip 1) on one
   open-drain wire; then the sensor's bit timing stretched to the data
   sheet's limits by an outside model; a bad checksum; a pulse out of
   range (a code violation); no sensor. The v1 scenarios
   (heldout-2-src/dht22_test.ml) and the last two. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uio = Proto.uio
let us n = 60 * n

let ph () = program "dht22_host" Proto.(Dht22.[ place dht22_host [ dq => uio 0 ] ])
let ps () = program "dht22_sensor" Proto.(Dht22.[ place dht22_sensor [ sdq => uio 1 ] ])

let run_read bn c =
  I.start c "dht22_host" "read";
  run bn 5;
  run_until ~limit:2_000_000 bn (fun () -> I.status c "dht22_host" <> I.Busy);
  I.status c "dht22_host"

let loop () =
  print_endline "dht22: host <-> sensor model";
  let bn = bench [ ph (); ps () ] [ ("dq", [ (0, uio 0); (1, uio 1) ]) ] in
  let c = chip bn 0 and s = chip bn 1 in
  I.write c "dht22_host" "min_interval" (bits 28 (us 12000));
  I.write s "dht22_sensor" "s_rh" (bits 16 652) (* 65.2 % *);
  I.write s "dht22_sensor" "s_temp" (bits 16 (0x8000 lor 101)) (* -10.1 C *);
  I.write s "dht22_sensor" "s_bad" (bits 1 0);
  I.start s "dht22_sensor" "sense";
  check_eq "too soon after reset" show_status (I.Failed 4) (run_read bn c);
  run bn (us 12000);
  check_eq "read" show_status I.Done (run_read bn c);
  check_eq "rh" show_int 652 (int (I.read c "dht22_host" "rh"));
  check_eq "temp" show_hex 0x8065 (int (I.read c "dht22_host" "temp"));
  let e = edges bn "dq" in
  Printf.printf "  %d edges on dq: %s\n" (List.length e) (show_edges (List.filteri (fun i _ -> i < 12) e));
  check_eq "too soon" show_status (I.Failed 4) (run_read bn c);
  run bn (us 12000);
  I.stop s "dht22_sensor";
  run bn 10;
  I.write s "dht22_sensor" "s_bad" (bits 1 1);
  I.start s "dht22_sensor" "sense";
  check_eq "bad checksum" show_status (I.Failed 3) (run_read bn c)

(* An outside sensor with chosen timings, us: go, rel, reh, low, h0, h1, en *)
let ext_sensor name (go, rel, reh, lo, h0, h1, en) data =
  Printf.printf "dht22: outside sensor, %s timing\n" name;
  let bn = bench [ ph () ] [ ("dq", [ (0, uio 0) ]) ] in
  let c = chip bn 0 in
  I.write c "dht22_host" "min_interval" (bits 28 (us 3000));
  run bn (us 3000);
  let rel_at = ref None and seen_low = ref false and wave = ref [||] in
  let bits40 = List.init 40 (fun i -> (data lsr (39 - i)) land 1 = 1) in
  let build t0 =
    let t = ref (t0 + us go) and l = ref [] in
    let low d = l := (!t, !t + us d) :: !l; t := !t + us d in
    let high d = t := !t + us d in
    low rel; high reh;
    List.iter (fun b -> low lo; high (if b then h1 else h0)) bits40;
    low en;
    Array.of_list (List.rev !l)
  in
  I.start c "dht22_host" "read";
  let n = ref 0 in
  while I.status c "dht22_host" = I.Busy || !n < 5 do
    incr n;
    let lvl = match bn.last.(net bn "dq") with Some v -> v | None -> true in
    if !rel_at = None then (
      if not lvl then seen_low := true;
      if !seen_low && lvl then (
        rel_at := Some bn.now;
        wave := build bn.now;
        drive bn "dq" (fun now ->
            if Array.exists (fun (a, b) -> now >= a && now < b) !wave then Some { I.value = false; enable = true } else None)));
    step bn;
    if !n > 2_000_000 then failwith "stuck"
  done;
  (I.status c "dht22_host", int (I.read c "dht22_host" "rh"), int (I.read c "dht22_host" "temp"))

let data = (0x0292 lsl 24) lor (0x0065 lsl 8) lor ((0x02 + 0x92 + 0x00 + 0x65) land 0xFF)

let limits () =
  List.iter
    (fun (name, t) ->
      let st, rh, tp = ext_sensor name t data in
      check_eq (name ^ ": status") show_status I.Done st;
      check_eq (name ^ ": rh") show_hex 0x0292 rh;
      check_eq (name ^ ": temp") show_hex 0x0065 tp)
    [ ("typical", (30, 80, 80, 50, 26, 70, 50)); ("fast", (20, 75, 75, 48, 22, 68, 45)); ("slow", (200, 85, 85, 55, 30, 75, 55)) ]

(* a 0's high of 40 us: neither 26 nor 70 within 8 *)
let out_of_range () =
  let st, _, _ = ext_sensor "a 0-high of 40 us" (30, 80, 80, 50, 40, 70, 50) data in
  check_eq "Bad_bit" show_status (I.Failed 5) st

let no_sensor () =
  print_endline "dht22: no sensor";
  let bn = bench [ ph () ] [ ("dq", [ (0, uio 0) ]) ] in
  let c = chip bn 0 in
  I.write c "dht22_host" "min_interval" (bits 28 (us 3000));
  run bn (us 3000);
  check_eq "No_response" show_status (I.Failed 1) (run_read bn c)

let tests = [ ("dht22_loop", loop); ("dht22_limits", limits); ("dht22_out_of_range", out_of_range); ("dht22_no_sensor", no_sensor) ]
