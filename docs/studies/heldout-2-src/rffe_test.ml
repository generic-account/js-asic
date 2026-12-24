(* RFFE master against a behavioural RFFE slave (USID 5) written from the
   spec: SSC = SDATA 0->1->0 with SCLK low; bits sampled at SCLK fall;
   the slave drives read data from 1 cycle after SCLK rise, does the final
   BPC (0 in SCLK high, released at the fall). A weak bus holder keeps
   SDATA's last level when nobody drives (RFFE has no pull-up). *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uo = Proto.uo and uio = Proto.uio

type phase = In of int * (int -> unit) | Out of bool list

type sl = {
  regs : int array;
  mutable sclk : bool;
  mutable sd : bool;
  mutable armed : int; (* 0 idle, 1 saw SDATA rise with SCLK low, 2 SSC done *)
  mutable plan : phase list;
  mutable acc : int;
  mutable got : int;
  mutable drv : bool option;
  mutable release_at_fall : bool;
  mutable parity_errors : int;
  mutable corrupt : bool; (* send a wrong parity on reads *)
  mutable seqs : int;
}

let odd_ok v nb = let rec pc v = if v = 0 then 0 else (v land 1) + pc (v lsr 1) in pc (v land ((1 lsl nb) - 1)) land 1 = 1
let par v = not (odd_ok v 8) (* the parity bit making v odd *)
let frame_bits v = List.init 8 (fun i -> (v lsr (7 - i)) land 1 = 1) @ [ par v ]

let mk () = { regs = Array.make 65536 0; sclk = false; sd = false; armed = 0; plan = []; acc = 0; got = 0; drv = None; release_at_fall = false; parity_errors = 0; corrupt = false; seqs = 0 }

let usid = 5

let check_frame s v nb = if not (odd_ok v nb) then s.parity_errors <- s.parity_errors + 1

let data_in s nb f = In (nb, fun v -> check_frame s v nb; f (v lsr 1))
let park = In (1, fun _ -> ())

let read_out s addrs =
  Out (List.concat_map (fun a -> let b = frame_bits s.regs.(a) in if s.corrupt then List.mapi (fun i x -> if i = 8 then not x else x) b else b) addrs @ [ false ])

let decode s v =
  check_frame s v 13;
  let sa = v lsr 9 and c = (v lsr 1) land 0xFF in
  if sa <> usid then s.plan <- []
  else (
    s.seqs <- s.seqs + 1;
    let rec writes a n = if n = 0 then [ park ] else data_in s 9 (fun d -> s.regs.(a) <- d) :: writes (a + 1) (n - 1) in
    if c land 0x80 <> 0 then (s.regs.(0) <- c land 0x7F; s.plan <- [ park ])
    else if c lsr 5 = 0b010 then s.plan <- writes (c land 31) 1
    else if c lsr 5 = 0b011 then s.plan <- [ park; read_out s [ c land 31 ] ]
    else if c lsr 4 = 0 then
      let bc = c land 15 in
      s.plan <- [ data_in s 9 (fun a -> s.plan <- writes a (bc + 1)) ]
    else if c lsr 4 = 0b0010 then
      let bc = c land 15 in
      s.plan <- [ data_in s 9 (fun a -> s.plan <- [ park; read_out s (List.init (bc + 1) (fun i -> (a + i) land 0xFF)) ]) ]
    else if c lsr 3 = 0b00110 || c lsr 3 = 0b00111 then
      let bc = c land 7 and rd = c lsr 3 = 0b00111 in
      s.plan <-
        [ data_in s 9 (fun hi ->
              s.plan <-
                [ data_in s 9 (fun lo ->
                      let a = (hi lsl 8) lor lo in
                      s.plan <- (if rd then [ park; read_out s (List.init (bc + 1) (fun i -> (a + i) land 0xFFFF)) ] else writes a (bc + 1))) ]) ]
    else s.plan <- [])

let tick s ~sclk ~sd =
  let rise = sclk && not s.sclk and fall = (not sclk) && s.sclk in
  (* SSC *)
  if (not sclk) && not s.sclk then (
    if sd && not s.sd then s.armed <- 1
    else if (not sd) && s.sd && s.armed = 1 then (s.armed <- 2; s.plan <- [ In (13, decode s) ]; s.acc <- 0; s.got <- 0; s.drv <- None));
  if sclk then (if s.armed = 1 then s.armed <- 0);
  (match s.plan with
  | Out (b :: r) :: rest when rise ->
      s.drv <- Some b;
      s.plan <- (if r = [] then rest else Out r :: rest);
      if r = [] then s.release_at_fall <- true
  | In (n, f) :: rest when fall && s.armed = 2 ->
      s.acc <- (s.acc lsl 1) lor (if sd then 1 else 0);
      s.got <- s.got + 1;
      if s.got = n then (
        let v = s.acc in
        s.acc <- 0; s.got <- 0; s.plan <- rest; f v)
  | _ -> ());
  if fall && s.release_at_fall then (s.drv <- None; s.release_at_fall <- false);
  s.sclk <- sclk;
  s.sd <- sd

let () =
  let p = Proto.ir Rffe.rffe_board in
  let bn = bench [ p ] [ ("sdata", [ (0, uio 0) ]); ("sclk", [ (0, uo 0) ]) ] in
  let c = chip bn 0 in
  let s = mk () in
  let lv n = match bn.last.(net bn n) with Some v -> v | None -> false in
  let pin = I.index (uio 0) in
  let contention = ref 0 and keeper = ref false in
  let sclk_hist = ref [] in
  drive bn "sdata" (fun _ ->
      let sclk = lv "sclk" and sd = lv "sdata" in
      sclk_hist := sclk :: !sclk_hist;
      tick s ~sclk ~sd;
      let chip_drives = (I.outputs c).(pin).enable in
      keeper := sd;
      match s.drv with
      | Some v ->
          if chip_drives then incr contention;
          Some { I.value = v; enable = true }
      | None -> if chip_drives then None else Some { I.value = !keeper; enable = true });
  let m = "rffe_master" in
  let w n wd v = I.write c m n (bits wd v) in
  let seq_ ?(sa = usid) ~cmd ~na ~nd ~rd bytes what =
    w "sa" 4 sa; w "cmd" 8 cmd; w "n_addr" 2 na; w "n_data" 5 nd; w "is_read" 1 (if rd then 1 else 0);
    List.iter (fun b -> ignore (I.push c m "wbytes" (bits 8 b))) bytes;
    I.start c m "sequence";
    run bn 2;
    run_until bn (fun () -> I.status c m <> I.Busy);
    Printf.printf "  %s: %s\n" what (show_status (I.status c m));
    drain c m "rbytes"
  in
  Printf.printf "rffe: master -> slave model (SCLK %d+%d cycles = %.1f MHz)\n" Rffe.lo Rffe.hi (60. /. float (Rffe.lo + Rffe.hi));
  ignore (seq_ ~cmd:(0b010_00011) ~na:0 ~nd:1 ~rd:false [ 0x5A ] "register write 3 = 5A");
  check_eq "reg 3" show_hex 0x5A s.regs.(3);
  check_eq "register read 3" show_hexes [ 0x5A ] (seq_ ~cmd:0b011_00011 ~na:0 ~nd:1 ~rd:true [] "register read 3");
  ignore (seq_ ~cmd:(0x80 lor 0x2B) ~na:0 ~nd:0 ~rd:false [] "register 0 write 2B");
  check_eq "reg 0" show_hex 0x2B s.regs.(0);
  ignore (seq_ ~cmd:0x03 ~na:1 ~nd:4 ~rd:false [ 0x40; 0x11; 0x22; 0x33; 0x44 ] "ext write BC=3 at 40");
  check_eq "regs 40..43" show_hexes [ 0x11; 0x22; 0x33; 0x44 ] (Array.to_list (Array.sub s.regs 0x40 4));
  check_eq "ext read BC=3 at 40" show_hexes [ 0x11; 0x22; 0x33; 0x44 ] (seq_ ~cmd:0x23 ~na:1 ~nd:4 ~rd:true [ 0x40 ] "ext read");
  ignore (seq_ ~cmd:0x31 ~na:2 ~nd:2 ~rd:false [ 0x12; 0x34; 0xA1; 0xB2 ] "ext write long BC=1 at 1234");
  check_eq "regs 1234.." show_hexes [ 0xA1; 0xB2 ] [ s.regs.(0x1234); s.regs.(0x1235) ];
  check_eq "ext read long" show_hexes [ 0xA1; 0xB2 ] (seq_ ~cmd:0x39 ~na:2 ~nd:2 ~rd:true [ 0x12; 0x34 ] "ext read long BC=1 at 1234");
  ignore (seq_ ~sa:6 ~cmd:0b010_00011 ~na:0 ~nd:1 ~rd:false [ 0x77 ] "register write to USID 6");
  check_eq "other USID ignored" show_hex 0x5A s.regs.(3);
  check_eq "slave parity errors" show_int 0 s.parity_errors;
  check_eq "sequences for USID 5" show_int 7 s.seqs;
  Printf.printf "  cycles master and slave both drive SDATA: %d\n" !contention;
  (* SCLK phases and the longest SCLK low inside sequences *)
  let h = Array.of_list (List.rev !sclk_hist) in
  let runs = ref [] and cur = ref 0 in
  Array.iteri (fun i v -> if i > 0 && v <> h.(i - 1) then (runs := (h.(i - 1), !cur) :: !runs; cur := 1) else incr cur) h;
  let highs = List.filter_map (fun (v, n) -> if v then Some n else None) !runs in
  let lows = List.filter_map (fun (v, n) -> if (not v) && n < 200 then Some n else None) !runs in
  Printf.printf "  SCLK high phases %s; low phases inside sequences %s\n" (show_ints (List.sort_uniq compare highs)) (show_ints (List.sort_uniq compare lows));
  s.corrupt <- true;
  ignore (seq_ ~cmd:0b011_00011 ~na:0 ~nd:1 ~rd:true [] "register read, slave sends bad parity");
  check "bad parity -> Bad_parity" (I.status c m = I.Failed 0);
  exit (if !failures = 0 then 0 else 1)
