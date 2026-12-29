(* lang-ext variant's bench (tamagawa_ext.ml): as tamagawa_test.ml, plus
   DE exactly over the request and the t_R window.

   Tamagawa T-format master against a behavioural encoder written from the
   spec (see tamagawa.ml): it reads the bus with a UART-style receiver at
   24 cycles a bit (start fall, sample mid-bit), checks the request's
   parity, delimiter and CRC (setting CA0 / CA1), and answers t_R after the
   request's last delimiter with the fields of the data ID. The bus is the
   RS-485 pair: the master's TX while its DE is high, else the encoder's
   driver, else idle high (fail-safe bias). *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let ui = Proto.ui and uo = Proto.uo

let bit = Tamagawa_ext.bit_cycles
let t_r = ref 60 (* 1 us: within the spec's t_R <= 3 us *)

type enc = {
  mutable abs : int;
  mutable abm : int;
  mutable enid : int;
  mutable almc : int;
  eeprom : int array;
  mutable bad_crc : bool; (* corrupt the response CRC *)
  mutable force_ca0 : bool;
  mutable silent : bool;
  (* receiver *)
  mutable rx_at : int; (* start-bit fall, or -1 *)
  mutable got : int list; (* request characters, reversed *)
  mutable delim_bad : bool;
  (* transmitter *)
  mutable out : (int * bool) list; (* (cycle, level) to drive *)
  mutable drv : bool option;
  mutable conflicts : int; (* encoder driving while the master's DE is high *)
  mutable requests : int list list;
  mutable resp_start : int;
}

let mk () =
  { abs = 0x01ABCD; abm = 0x00002A; enid = 0x17; almc = 0x00; eeprom = Array.init 128 (fun i -> i lxor 0x5A); bad_crc = false;
    force_ca0 = false; silent = false; rx_at = -1; got = []; delim_bad = false; out = []; drv = None; conflicts = 0; requests = [];
    resp_start = -1 }

let xor_all = List.fold_left ( lxor ) 0
let parity4 di = (di lxor (di lsr 1) lxor (di lsr 2) lxor (di lsr 3)) land 1
let cf_of di = 0b010 lor (di lsl 3) lor (parity4 di lsl 7)
let b n v = (v lsr (8 * n)) land 0xFF

(* the request is complete: [n] characters for its CF *)
let req_len cf = match (cf lsr 3) land 0xF with 6 -> 4 | 0xD -> 3 | _ -> 1

let respond e now chars =
  let cf = List.hd chars in
  let di = (cf lsr 3) land 0xF in
  let ca0 = e.force_ca0 || (cf land 7) <> 0b010 || parity4 di <> (cf lsr 7) in
  let ca1 = e.delim_bad in
  let crc_req_bad = List.length chars > 1 && xor_all chars <> 0 in
  let sf = (if ca0 || crc_req_bad then 0x40 else 0) lor (if ca1 then 0x80 else 0) lor (if e.almc <> 0 then 0x20 else 0) in
  let abs3 = [ b 0 e.abs; b 1 e.abs; b 2 e.abs ] and abm3 = [ b 0 e.abm; b 1 e.abm; b 2 e.abm ] in
  let body =
    match di with
    | 0 | 7 | 8 | 0xC -> (cf :: sf :: abs3)
    | 1 -> (cf :: sf :: abm3)
    | 2 -> [ cf; sf; e.enid ]
    | 3 -> (cf :: sf :: abs3) @ [ e.enid ] @ abm3 @ [ e.almc ]
    | 6 ->
        let a = List.nth chars 1 land 0x7F and d = List.nth chars 2 in
        e.eeprom.(a) <- d;
        [ cf; a; d ]
    | 0xD ->
        let a = List.nth chars 1 land 0x7F in
        [ cf; a; e.eeprom.(a) ]
    | _ -> [ cf; sf ]
  in
  let crc = xor_all body lxor if e.bad_crc then 0x01 else 0 in
  let frame = body @ [ crc ] in
  let t0 = now + !t_r in
  e.resp_start <- t0;
  e.out <-
    List.concat
      (List.mapi
         (fun k c ->
           let bits = (false :: List.init 8 (fun i -> (c lsr i) land 1 = 1)) @ [ true ] in
           List.mapi (fun i v -> (t0 + (((k * 10) + i) * bit), v)) bits)
         frame)
    @ [ (t0 + (List.length frame * 10 * bit), true) ]

let tick e now ~bus ~de =
  (* drive *)
  (match e.out with
  | (t, v) :: r when t <= now ->
      e.drv <- (if r = [] then None else Some v);
      e.out <- r
  | _ -> ());
  if e.drv <> None && de then e.conflicts <- e.conflicts + 1;
  (* receive the master's request (only while not answering) *)
  if e.drv = None && e.out = [] then begin
    if e.rx_at < 0 then (if not bus then e.rx_at <- now)
    else begin
      let k = now - e.rx_at in
      if k mod bit = bit / 2 then begin
        let i = k / bit in
        if i = 0 && bus then e.rx_at <- -1 (* a glitch *)
        else if i >= 1 && i <= 8 then (match e.got with c :: r when i > 1 -> e.got <- (c lor ((if bus then 1 else 0) lsl (i - 1))) :: r | _ -> e.got <- (if bus then 1 else 0) :: e.got)
        else if i = 9 then begin
          if not bus then e.delim_bad <- true;
          e.rx_at <- -1;
          let chars = List.rev e.got in
          if List.length chars >= req_len (List.hd chars) then begin
            e.requests <- chars :: e.requests;
            e.got <- [];
            if not e.silent then respond e (now + (bit / 2)) chars;
            e.delim_bad <- false
          end
        end
      end
    end
  end

let run () =
  let p = Proto.ir Tamagawa_ext.tamagawa_board in
  let bn = bench [ p ] [ ("tx", [ (0, uo 0) ]); ("de", [ (0, uo 1) ]); ("rx", [ (0, ui 0) ]) ] in
  let c = chip bn 0 in
  let m = "tamagawa_master" in
  let e = mk () in
  let lv n = match bn.last.(net bn n) with Some v -> v | None -> true in
  drive bn "rx" (fun now ->
      let de = lv "de" and tx = lv "tx" in
      let bus = if de then tx else match e.drv with Some v -> v | None -> true in
      tick e now ~bus ~de;
      Some { I.value = bus; enable = true });
  let go ?(adf = 0) ?(edf = 0) di =
    I.write c m "id" (bits 4 di);
    I.write c m "adf_out" (bits 8 adf);
    I.write c m "edf_out" (bits 8 edf);
    let t0 = bn.now in
    I.start c m "transfer";
    step bn;
    run_until bn (fun () -> I.status c m <> I.Busy) ~limit:100_000;
    t0
  in
  let r n = int (I.read c m n) in
  print_endline "tamagawa: master -> T-format encoder model";
  (* ID0: ABS *)
  let t0 = go 0 in
  check_eq "ID0 status" show_status I.Done (I.status c m);
  check_eq "ID0 request = CF 0x02" show_ints [ 0x02 ] (List.hd e.requests);
  check_eq "ID0 ABS" show_hex 0x01ABCD (r "abs");
  check_eq "ID0 SF" show_hex 0 (r "sf");
  (* edge timing: tx bits on the 24-cycle grid from the start bit *)
  let txe = edges_from bn "tx" t0 and dee = edges_from bn "de" t0 in
  let start = fst (List.hd txe) in
  check "tx edges on the 400 ns grid" (List.for_all (fun (t, _) -> (t - start) mod bit = 0) txe);
  (* CF 0x02 LSB first: 0 | 0 1 0 0 0 0 0 0 | 1: edges at bits 0 (fall), 2 (rise), 3 (fall), 9 (rise) *)
  check_eq "tx edges of CF 0x02 (bits)" show_ints [ 0; 2; 3; 9 ] (List.map (fun (t, _) -> (t - start) / bit) (List.filter (fun (t, _) -> t < start + (10 * bit)) txe));
  (match dee with
  | [ (up, true); (dn, false) ] ->
      Printf.printf "  DE up %d before the start bit, down %d after the delimiter's end; encoder starts %d after DE low\n" (start - up)
        (dn - (start + (10 * bit))) (e.resp_start - dn);
      check_eq "DE rises with the start bit" show_int start up;
      check_eq "DE falls at the delimiter's end" show_int (start + (10 * bit)) dn;
      check "DE low before the encoder answers" (dn < e.resp_start)
  | l -> check ("DE edges: " ^ show_edges l) false);
  check_eq "no bus conflict" show_int 0 e.conflicts;
  (* ID1, ID2, ID3 *)
  ignore (go 1);
  check_eq "ID1 status" show_status I.Done (I.status c m);
  check_eq "ID1 CF 0x8A" show_hex 0x8A (List.hd (List.hd e.requests));
  check_eq "ID1 ABM" show_hex 0x2A (r "abm");
  ignore (go 2);
  check_eq "ID2 CF 0x92, ENID" show_ints [ 0x92; 0x17 ] [ List.hd (List.hd e.requests); r "enid" ];
  e.abs <- 0x1FFFF; e.abm <- 0xFFFF; e.almc <- 0x04;
  ignore (go 3);
  check_eq "ID3 status" show_status I.Done (I.status c m);
  check_eq "ID3 CF 0x1A; ABS ENID ABM ALMC SF" show_hexes [ 0x1A; 0x1FFFF; 0x17; 0xFFFF; 0x04; 0x20 ]
    [ List.hd (List.hd e.requests); r "abs"; r "enid"; r "abm"; r "almc"; r "sf" ];
  e.almc <- 0;
  (* IDs 7, 8, C (resets): CF values *)
  List.iter (fun (di, cf) -> ignore (go di); check_eq (Printf.sprintf "ID%X CF" di) show_hex cf (List.hd (List.hd e.requests))) [ (7, 0xBA); (8, 0xC2); (0xC, 0x62) ];
  (* EEPROM write then read *)
  ignore (go ~adf:0x21 ~edf:0xC3 6);
  check_eq "ID6 request CF ADF EDF CRC" show_hexes [ 0x32; 0x21; 0xC3; 0x32 lxor 0x21 lxor 0xC3 ] (List.hd e.requests);
  check_eq "ID6 status, echo" show_hexes [ 0x21; 0xC3 ] [ r "adf"; r "edf" ];
  check_eq "ID6 wrote the EEPROM" show_hex 0xC3 e.eeprom.(0x21);
  ignore (go ~adf:0x21 0xD);
  check_eq "IDD request CF ADF CRC" show_hexes [ 0xEA; 0x21; 0xEA lxor 0x21 ] (List.hd e.requests);
  check_eq "IDD read back" show_hex 0xC3 (r "edf");
  (* errors *)
  e.bad_crc <- true;
  ignore (go 0);
  check_eq "bad response CRC: Crc_error" show_status (I.Failed 2) (I.status c m);
  e.bad_crc <- false;
  e.force_ca0 <- true;
  ignore (go 0);
  check_eq "CA0 in SF: Request_error" show_status (I.Failed 4) (I.status c m);
  e.force_ca0 <- false;
  e.silent <- true;
  let t1 = go 0 in
  check_eq "no encoder: Late (the t_R window ends first)" show_status (I.Failed 5) (I.status c m);
  Printf.printf "  no-response timeout after %d cycles\n" (bn.now - t1);
 e.silent <- false;
  t_r := 240 (* 4 us *);
  ignore (go 0);
  check_eq "answer after 4 us: Late" show_status (I.Failed 5) (I.status c m);
  run bn 3000 (* the encoder's late answer ends *);
  t_r := 60;
  ignore (go 0);
  check_eq "recovers" show_status I.Done (I.status c m);
  check_eq "no bus conflict overall" show_int 0 e.conflicts
