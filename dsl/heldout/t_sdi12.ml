(* SDI-12: recorder (uio 0) and sensor (uio 1) on one wire with a
   pull-down (the sensors' marking), stepped here (Harness nets pull up).
   The v1 scenarios (heldout-2-src/sdi12_test.ml), and an answer with the
   sensor's CRC. *)
open Protodsl
open Protointerp
open Harness
module I = Interp
module B = Hardcaml.Bits

let p_rec = I.index (Proto.uio 0) and p_sen = I.index (Proto.uio 1)

type b = { c : I.t; mutable now : int; mutable last : bool; mutable edges : (int * bool) list; mutable hook : unit -> unit }

let prog () = program ~engines:Proto.Chip.[ times 2 full ] "sdi12" Proto.(Sdi12.[ place recorder [ rec_sdi => uio 0 ]; place sensor [ sen_sdi => uio 1 ] ])

let make () =
  let c = I.create (prog ()) in
  { c; now = 0; last = false; edges = []; hook = (fun () -> ()) }

let step b =
  let o = I.outputs b.c in
  let w = Array.map (fun x -> I.resolve ~pull:false [ x ]) o in
  let v = I.resolve ~pull:false [ o.(p_rec); o.(p_sen) ] in
  if Sys.getenv_opt "DBG" <> None && b.now mod 50_000 = 0 then
    Printf.printf "%d rec %b/%b sen %b/%b v %b\n" b.now o.(p_rec).value o.(p_rec).enable o.(p_sen).value o.(p_sen).enable v;
  w.(p_rec) <- v;
  w.(p_sen) <- v;
  if v <> b.last then b.edges <- (b.now, v) :: b.edges;
  b.last <- v;
  ignore (I.step b.c w);
  b.now <- b.now + 1;
  b.hook ()

let run_until ?(limit = 20_000_000) b f =
  let n = ref 0 in
  while not (f ()) do
    if !n >= limit then failwith (Printf.sprintf "not after %d cycles" limit);
    step b;
    incr n
  done

let cmd s =
  let l = List.init (String.length s) (fun i -> Char.code s.[i]) in
  B.concat_msb (List.init (12 - List.length l) (fun _ -> B.of_int ~width:7 0) @ List.rev_map (B.of_int ~width:7) l)

let str l = String.concat "" (List.map (fun x -> match x with 13 -> "<CR>" | 10 -> "<LF>" | _ -> String.make 1 (Char.chr x)) l)
let show_s s = "\"" ^ s ^ "\""

(* answer words: (end, bad, char) *)
let split ws = List.filter (fun w -> w land 0x100 = 0) ws |> List.map (fun w -> w land 0x7F), List.filter (fun w -> w land 0x100 <> 0) ws

(* a host for the sensor: when a command ends, answer with [f cmd]; a
   character with bit 7 (the CR of an answer with a CRC) asks for the CRC
   before it *)
let host b f =
  let buf = ref [] in
  b.hook <-
    (fun () ->
      match I.pop b.c "sensor" "commands" with
      | None -> ()
      | Some w ->
          let w = int w in
          buf := (w land 0x7F) :: !buf;
          if w land 0x80 <> 0 then (
            let s = str (List.rev !buf) in
            buf := [];
            String.iter (fun ch -> ignore (I.push b.c "sensor" "response" (bits 8 (Char.code ch)))) (f s)))

let transact b s =
  ignore (I.push b.c "recorder" "command" (cmd s));
  let t0 = b.now in
  I.start b.c "recorder" "transact";
  run_until b (fun () -> b.now > t0 + 2 && I.status b.c "recorder" <> I.Busy);
  t0

let runs b from =
  let e = List.rev b.edges |> List.filter (fun (c, _) -> c >= from) in
  let rec go = function (c1, v) :: ((c2, _) :: _ as r) -> (v, c2 - c1) :: go r | _ -> [] in
  go e

(* SDI-12's CRC: CRC-16/ARC over the characters, then 3 characters 0x40 | 6 bits *)
let crc16 s =
  String.fold_left
    (fun r ch ->
      let r = ref (r lxor Char.code ch) in
      for _ = 1 to 8 do
        r := if !r land 1 = 1 then (!r lsr 1) lxor 0xA001 else !r lsr 1
      done;
      !r)
    0 s

let with_crc s =
  let c = crc16 s in
  s ^ String.init 3 (fun k -> Char.chr (0x40 lor ((c lsr (6 * (2 - k))) land 0x3F)))

let sdi12 () =
  let b = make () in
  I.write b.c "recorder" "tries_max" (bits 3 4);
  I.write b.c "recorder" "listen_ms" (bits 26 (60_000 * 300));
  I.write b.c "sensor" "address" (bits 7 (Char.code '0'));
  I.start b.c "sensor" "serve";
  for _ = 1 to 100_000 do step b done;

  print_endline "sdi12: \"0!\" (acknowledge active, answered by the sensor itself)";
  let t0 = transact b "0!" in
  check_eq "status" show_status I.Done (I.status b.c "recorder");
  Printf.printf "  took %d cycles; edges %s\n" (b.now - t0) (show_edges (List.filteri (fun i _ -> i < 60) (List.rev b.edges)));
  let chars, ends = split (drain b.c "recorder" "answer") in
  check_eq "answer" show_s "0<CR><LF>" (str chars);
  check_eq "attempts" show_ints [ 0x100 ] ends;
  (match runs b t0 with
  | (true, brk) :: (false, mark) :: _ ->
      check "break >= 12 ms" (brk >= 720_000);
      check "marking >= 8.33 ms" (mark >= 500_000)
  | _ -> check "break and marking" false);
  let widths = List.sort_uniq compare (List.map snd (runs b t0)) in
  check "every level a whole number of 50000-cycle bits after the break (±10)"
    (List.for_all (fun w -> w > 1_000_000 || w >= 400_000 || abs (w - (50_000 * ((w + 25_000) / 50_000))) <= 10) widths);

  (* the response's first start bit: 8.33 ms (marking) to 15 ms after the command's last stop bit *)
  let e = List.rev b.edges |> List.filter (fun (c, _) -> c >= t0) in
  let rises = List.filter_map (fun (c, v) -> if v then Some c else None) e in
  (* command "0!" = 2 characters: the second's start rise; its stop ends 10 bits later *)
  let cmd_end = List.nth rises 1 + (20 * 50_000) in
  let first = List.find (fun c -> c > cmd_end) rises in
  let ms = float (first - cmd_end) /. 60_000. in
  Printf.printf "  response start bit %.2f ms after the command's stop bit\n" ms;
  check "8.33 ms <= that <= 15 ms" (ms >= 8.33 && ms <= 15.);

  print_endline "sdi12: \"0M!\" (start measurement; the host answers 00052)";
  host b (function "0M!" -> "00052\r\n" | "0D0!" -> "0+1.23-4.5\r\n" | "0MC!" -> "00052\r\n" | "0D1!" -> "0+1.23-4.5\x8d\n" | _ -> "");
  ignore (transact b "0M!");
  check_eq "status" show_status I.Done (I.status b.c "recorder");
  let chars, ends = split (drain b.c "recorder" "answer") in
  check_eq "answer" show_s "00052<CR><LF>" (str chars);
  check_eq "attempts" show_ints [ 0x100 ] ends;

  print_endline "sdi12: service request \"0<CR><LF>\" (recorder listen)";
  I.start b.c "recorder" "listen";
  for _ = 1 to 600_000 do step b done;
  List.iter (fun ch -> ignore (I.push b.c "sensor" "srq" (bits 7 (Char.code ch)))) [ '0'; '\r'; '\n' ];
  run_until b (fun () -> I.status b.c "recorder" <> I.Busy);
  check_eq "status" show_status I.Done (I.status b.c "recorder");
  let chars, _ = split (drain b.c "recorder" "answer") in
  check_eq "service request" show_s "0<CR><LF>" (str chars);

  print_endline "sdi12: \"0D0!\" (send data; the host answers)";
  ignore (transact b "0D0!");
  let chars, _ = split (drain b.c "recorder" "answer") in
  check_eq "answer" show_s "0+1.23-4.5<CR><LF>" (str chars);

  print_endline "sdi12: \"0D1!\" (data with the sensor's CRC)";
  ignore (transact b "0D1!");
  let chars, _ = split (drain b.c "recorder" "answer") in
  check_eq "answer" show_s (with_crc "0+1.23-4.5" ^ "<CR><LF>") (str chars);

  print_endline "sdi12: \"?!\" (address query)";
  ignore (transact b "?!");
  let chars, _ = split (drain b.c "recorder" "answer") in
  check_eq "answer" show_s "0<CR><LF>" (str chars);

  print_endline "sdi12: \"5!\" (no such sensor): 4 attempts, then No_response";
  let t0 = transact b "5!" in
  check_eq "status" show_status (I.Failed 0) (I.status b.c "recorder");
  let chars, ends = split (drain b.c "recorder" "answer") in
  check_eq "nothing received" show_ints [] (chars @ ends);
  let brk = List.filter (fun (v, w) -> v && w >= 600_000) (runs b t0) in
  Printf.printf "  breaks in the 4 attempts: %d; took %.1f ms\n" (List.length brk) (float (b.now - t0) /. 60_000.);

  print_endline "sdi12: after 100 ms of marking the sensor sleeps (needs a break)";
  for _ = 1 to 7_000_000 do step b done;
  check_eq "sensor awake flag" show_int 0 (int (I.read b.c "sensor" "awake"))

let tests = [ ("sdi12", sdi12) ]
