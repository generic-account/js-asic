(* HDQ host against a behavioural bq gauge (SLUA408A Table 1 device
   timing): it decodes the host's pulses by their low width (a break is
   >= 190 us low), answers a read t(RSPS) = 250 us after the R/W bit's fall
   with bits of a 220 us cycle (t(CYCD) 190..250), low 40 us for a 1
   (t(DW1) 32..50) and 110 us for a 0 (t(DW0) 80..145), and stores writes.
   Registers 0x0C/0x0D hold a 16-bit counter that rolls over 0x01FF ->
   0x0200 as its high byte is first read (SLUA408A "Reading 16-Bit
   Words"); 0x0E/0x0F a fixed 0x1234. *)
open Protodsl
open Dut
open Harness
module I = Interp

let us n = 60 * n

(* on the RTL (e2e sets E2E_OUT) the bench is cut to the first read and
   the no-device read: the whole bench is ~2.9 M cycles *)
let short = Sys.getenv_opt "E2E_OUT" <> None

type dev = {
  present : bool;
  regs : int array;
  mutable prev : bool;
  mutable fall : int;
  mutable nbits : int;
  mutable acc : int;
  mutable cmd : int option;
  mutable pulses : (int * int) list; (* the device's own: start, low cycles *)
  mutable busy_until : int;
  mutable host : (int * int) list; (* the host's pulses: fall, low cycles (reversed) *)
  mutable log : string list;
  mutable counter : int;
  mutable served_hi : bool;
}

let respond d t0 byte =
  let cyc = us 220 in
  d.pulses <- d.pulses @ List.init 8 (fun i -> (t0 + (i * cyc), if (byte lsr i) land 1 = 1 then us 40 else us 110));
  d.busy_until <- t0 + (8 * cyc)

let reg_value d a =
  match a with
  | 0x0C -> d.counter land 0xFF
  | 0x0D ->
      let v = (d.counter lsr 8) land 0xFF in
      if not d.served_hi then (d.served_hi <- true; d.counter <- d.counter + 1);
      v
  | a -> d.regs.(a)

let device bn d =
  drive bn "dq" (fun now ->
      let lv = match bn.last.(net bn "dq") with Some v -> v | None -> true in
      if now >= d.busy_until then begin
        if d.prev && not lv then d.fall <- now
        else if lv && not d.prev && d.fall >= 0 then begin
          let f0 = d.fall in
          let w = now - f0 in
          d.fall <- -1;
          d.host <- (f0, w) :: d.host;
          if w >= us 180 then (d.nbits <- 0; d.acc <- 0; d.cmd <- None; d.log <- "break" :: d.log)
          else begin
            let bit = if w < us 65 then 1 else 0 in
            d.acc <- d.acc lor (bit lsl d.nbits);
            d.nbits <- d.nbits + 1;
            if d.nbits = 8 then begin
              (match d.cmd with
              | None ->
                  let a = d.acc land 0x7F in
                  if d.acc land 0x80 = 0 then begin
                    d.log <- Printf.sprintf "read %02x" a :: d.log;
                    if d.present then respond d (f0 + us 250) (reg_value d a);
                    d.cmd <- None
                  end
                  else d.cmd <- Some a
              | Some a ->
                  d.log <- Printf.sprintf "write %02x=%02x" a d.acc :: d.log;
                  d.regs.(a) <- d.acc;
                  d.cmd <- None);
              d.nbits <- 0;
              d.acc <- 0
            end
          end
        end
      end;
      d.prev <- lv;
      if List.exists (fun (s, l) -> now >= s && now < s + l) d.pulses then Some { I.value = false; enable = true } else None)

let mk present =
  let d =
    { present; regs = Array.init 128 (fun i -> (i * 7) land 0xFF); prev = true; fall = -1; nbits = 0; acc = 0; cmd = None; pulses = [];
      busy_until = 0; host = []; log = []; counter = 0x01FF; served_hi = false }
  in
  d.regs.(0x0E) <- 0x34;
  d.regs.(0x0F) <- 0x12;
  d

let run_tx bn c name limit =
  I.start c "hdq_host" name;
  let t0 = bn.now in
  (try run_until ~limit bn (fun () -> match I.status c "hdq_host" with I.Busy -> false | _ -> true)
   with Failure m -> Printf.printf "  FAIL %s: %s; dq edges %s\n" name m (show_edges (List.filteri (fun i _ -> i < 60) (edges_from bn "dq" t0))); incr failures; I.stop c "hdq_host"; run bn 10)

(* the host's timing: each break 190 us low, the first bit falls 230 us
   after the break's fall, bits 190 us apart, lows 40 / 115 us *)
let check_host d =
  let h = List.rev d.host in
  let brks = List.filter (fun (_, w) -> w >= us 180) h in
  let bitsw = List.sort_uniq compare (List.filter_map (fun (_, w) -> if w < us 180 then Some w else None) h) in
  check_eq "break low t(B) = 190 us (11400 cycles)" show_ints [ us 190 ] (List.sort_uniq compare (List.map snd brks));
  check_eq "host bit lows 40 / 115 us (2400 / 6900)" show_ints [ us 40; us 115 ] bitsw;
  (* spacing after each break: 8 command bits (16 for a write) *)
  let rec spacing acc = function
    | (f, w) :: rest when w >= us 180 ->
        let bits = List.filteri (fun i _ -> i < 8) (List.filter (fun (g, _) -> g > f && g < f + us 1800) rest) in
        let fs = List.map fst bits in
        let first = match fs with x :: _ -> x - f | [] -> -1 in
        let d = match fs with [] -> [] | x :: r -> snd (List.fold_left (fun (p, a) y -> (y, (y - p) :: a)) (x, []) r) in
        spacing ((first, List.sort_uniq compare d) :: acc) rest
    | _ :: rest -> spacing acc rest
    | [] -> List.rev acc
  in
  let sp = spacing [] h in
  check "every command: first bit falls 230 us (13800) after the break's fall (t(B) + t(BR))" (sp <> [] && List.for_all (fun (f, _) -> f = us 230) sp);
  check "every command: bits 190 us (11400) apart (t(CYCH))" (List.for_all (fun (_, d) -> d = [ us 190 ]) sp)

let main () =
  print_endline "hdq: host -> behavioural bq gauge";
  let d = mk true in
  let bn = bench [ Proto.ir Hdq.hdq_board ] [ ("dq", [ (0, Proto.uio 0) ]) ] in
  device bn d;
  let c = chip bn 0 in
  run bn 100;
  I.write c "hdq_host" "reg" (bits 7 0x15);
  run_tx bn c "read" 400_000;
  check_eq "read 0x15: status" show_status I.Done (I.status c "hdq_host");
  check_eq "read 0x15 = regs.(0x15)" show_hex ((0x15 * 7) land 0xFF) (int (I.read c "hdq_host" "value"));
  if short then check_host d else begin
  I.write c "hdq_host" "reg" (bits 7 0x22);
  I.write c "hdq_host" "wdata" (bits 8 0xA5);
  run_tx bn c "write" 400_000;
  check_eq "write 0x22 = A5 stored" show_hex 0xA5 d.regs.(0x22);
  run bn (us 300);
  I.write c "hdq_host" "reg" (bits 7 0x22);
  run_tx bn c "read" 400_000;
  check_eq "read back 0x22" show_hex 0xA5 (int (I.read c "hdq_host" "value"));
  I.write c "hdq_host" "reg" (bits 7 0x0E);
  run_tx bn c "read_word" 1_500_000;
  check_eq "read_word 0x0E (stable): 0x1234" show_hex 0x1234 (int (I.read c "hdq_host" "word"));
  I.write c "hdq_host" "reg" (bits 7 0x0C);
  run_tx bn c "read_word" 1_500_000;
  check_eq "read_word 0x0C (rolls over 01FF -> 0200 mid-read): 0x0200" show_hex 0x0200 (int (I.read c "hdq_host" "word"));
  Printf.printf "  (device log: %s)\n" (String.concat ", " (List.rev d.log));
  check_eq "device saw" (fun s -> s)
    "break,read 15,break,write 22=a5,break,read 22,break,read 0f,break,read 0e,break,read 0f,break,read 0d,break,read 0c,break,read 0d,break,read 0c"
    (String.concat "," (List.rev d.log));
  check_host d end

let no_device () =
  print_endline "hdq: no device (t(RSPS) max 320 us passes)";
  let d = mk false in
  let bn = bench [ Proto.ir Hdq.hdq_board ] [ ("dq", [ (0, Proto.uio 0) ]) ] in
  device bn d;
  let c = chip bn 0 in
  run bn 100;
  I.write c "hdq_host" "reg" (bits 7 0x15);
  let t0 = bn.now in
  run_tx bn c "read" 400_000;
  check_eq "read: No_response" show_status (I.Failed 0) (I.status c "hdq_host");
  (* the break falls at once; the R/W bit at +1560 us; the timeout at +1560+320 *)
  let took = bn.now - t0 in
  Printf.printf "  (read with no device took %d cycles; R/W fall + 320 us = %d)\n" took (us (1560 + 320));
  check "No_response by t(RSPS) max (within 20 cycles after R/W fall + 320 us)" (took >= us (1560 + 320) && took <= us (1560 + 320) + 20)

let run () =
  main ();
  no_device ()
