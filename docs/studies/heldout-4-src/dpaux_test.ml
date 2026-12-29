(* DP AUX source against a behavioural sink. The request's wire is
   decoded by the bench (cells on the 30-cycle UI grid: 26 zeros, sync
   end 2 UI high 2 UI low, the Manchester bits, STOP, release); the sink
   answers 100 us after the STOP at its own UI (0.5 us, and 0.55 / 0.45
   us: the spec's 0.4-0.6 range), with 26 zeros, sync end, the reply
   bytes, STOP. Cases: native read (ACK + 4 bytes), I2C write with MOT
   (ACK), I2C read (ACK + 2 bytes, first data bit 0 right after the sync
   end), native read DEFER, and an address-only I2C request with no
   reply: the 400 us timeout. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uio = Proto.uio
let ui = Dpaux.ui

(* a level from segments (level, cycles) from t0; None (released) after *)
let segs_drive t0 segs =
  let a = Array.of_list segs in
  let ends = Array.make (Array.length a) 0 in
  let acc = ref t0 in
  Array.iteri (fun i (_, d) -> acc := !acc + d; ends.(i) <- !acc) a;
  fun t ->
    if t < t0 then None
    else
      let rec find i = if i >= Array.length a then None else if t < ends.(i) then Some { I.value = fst a.(i); enable = true } else find (i + 1) in
      find 0

let man_segs u bytes =
  List.concat_map (fun b -> List.concat (List.init 8 (fun i -> if (b lsr (7 - i)) land 1 = 1 then [ (false, u); (true, u) ] else [ (true, u); (false, u) ]))) bytes

let reply_segs u bytes =
  List.concat (List.init 26 (fun _ -> [ (true, u); (false, u) ])) @ [ (true, 2 * u); (false, 2 * u) ] @ man_segs u bytes @ [ (true, 2 * u); (false, 2 * u) ]

(* decode the request: cells sampled mid-UI from the first cell (idle
   high, the first zero's first half is high: t0 = first fall - 30) *)
let decode_request bn from =
  let e = edges_from bn "aux" from in
  match e with
  | [] -> None
  | (f, _) :: _ ->
      let t0 = f - ui in
      let last = fst (List.nth e (List.length e - 1)) in
      let level t = List.fold_left (fun v (c, l) -> if c <= t then l else v) true e in
      let n = (last - t0) / ui in
      let cells = List.init n (fun i -> level (t0 + (i * ui) + (ui / 2))) in
      let on_grid = List.for_all (fun (c, _) -> (c - t0) mod ui = 0) e in
      let pre = List.filteri (fun i _ -> i < 52) cells and se = List.filteri (fun i _ -> i >= 52 && i < 56) cells in
      let body = List.filteri (fun i _ -> i >= 56) cells in
      let nb = (List.length body - 4) / 16 in
      let stop = List.filteri (fun i _ -> i >= nb * 16) body in
      let bytes =
        List.init nb (fun k ->
            List.fold_left (fun a i -> let c1 = List.nth body ((k * 16) + (2 * i)) and c2 = List.nth body ((k * 16) + (2 * i) + 1) in
              (a lsl 1) lor if (not c1) && c2 then 1 else 0) 0 (List.init 8 Fun.id))
      in
      let manch_ok = List.for_all (fun k -> List.nth body (2 * k) <> List.nth body ((2 * k) + 1)) (List.init (nb * 8) Fun.id) in
      let sync_ok = pre = List.concat (List.init 26 (fun _ -> [ true; false ])) && se = [ true; true; false; false ] in
      Some (bytes, sync_ok && manch_ok && stop = [ true; true; false; false ], on_grid, last)

let case bn c ~name ~comm ~addr ~len ~addr_only ~data ~want_req ~reply ~u =
  Printf.printf "dpaux: %s\n" name;
  I.write c "dp_source" "comm" (bits 4 comm);
  I.write c "dp_source" "addr" (bits 20 addr);
  I.write c "dp_source" "len" (bits 8 len);
  I.write c "dp_source" "addr_only" (bits 1 (if addr_only then 1 else 0));
  I.write c "dp_source" "n_data" (bits 5 (List.length data));
  List.iter (fun b -> ignore (I.push c "dp_source" "tx_data" (bits 8 b))) data;
  let from = bn.now in
  I.start c "dp_source" "transact";
  run bn ((56 + (16 * List.length want_req) + 4) * ui + 200);
  match decode_request bn from with
  | None -> check "a request on the wire" false
  | Some (bytes, frame_ok, grid_ok, stop_end) ->
      check_eq "request bytes" show_hexes want_req bytes;
      check "request: 26 zeros, sync end (2 UI high, 2 low), Manchester-II bits, STOP" frame_ok;
      check "request: every edge on the 0.5 us UI grid" grid_ok;
      (match reply with
       | Some r ->
           drive bn "aux" (segs_drive (stop_end + 6000) (reply_segs u r));
           run_until ~limit:200_000 bn (fun () -> I.status c "dp_source" <> I.Busy);
           check_eq "status" show_status I.Done (I.status c "dp_source");
           check_eq "reply bytes" show_hexes r (drain c "dp_source" "reply");
           check_eq "reply count" show_int (List.length r) (int (I.read c "dp_source" "rcount"))
       | None ->
           drive bn "aux" (fun _ -> None);
           run_until ~limit:200_000 bn (fun () -> I.status c "dp_source" <> I.Busy);
           check_eq "status: timeout" show_status (I.Failed 0) (I.status c "dp_source");
           let late = bn.now - stop_end in
           check (Printf.sprintf "timeout %d cycles after the STOP (400 us = 24000)" late) (abs (late - 24_000) < 60));
      drive bn "aux" (fun _ -> None);
      run bn 600

let run () =
  let bn = bench [ Proto.ir Dpaux.board ] [ ("aux", [ (0, uio 0) ]) ] in
  let c = chip bn 0 in
  run bn 200;
  case bn c ~name:"native read DPCD 0x00000, 4 bytes (sink UI 0.5 us)" ~comm:0x9 ~addr:0x00000 ~len:3 ~addr_only:false ~data:[]
    ~want_req:[ 0x90; 0x00; 0x00; 0x03 ] ~reply:(Some [ 0x00; 0x12; 0x0A; 0x84; 0x01 ]) ~u:30;
  case bn c ~name:"I2C write MOT to 0x50, 1 byte (sink UI 0.55 us)" ~comm:0x4 ~addr:0x50 ~len:0 ~addr_only:false ~data:[ 0x00 ]
    ~want_req:[ 0x40; 0x00; 0x50; 0x00; 0x00 ] ~reply:(Some [ 0x00 ]) ~u:33;
  case bn c ~name:"I2C read MOT from 0x50, 2 bytes (sink UI 0.45 us)" ~comm:0x5 ~addr:0x50 ~len:1 ~addr_only:false ~data:[]
    ~want_req:[ 0x50; 0x00; 0x50; 0x01 ] ~reply:(Some [ 0x00; 0x00; 0xFF ]) ~u:27;
  case bn c ~name:"native read, DEFER (sink UI 0.6 us)" ~comm:0x9 ~addr:0x00202 ~len:1 ~addr_only:false ~data:[]
    ~want_req:[ 0x90; 0x02; 0x02; 0x01 ] ~reply:(Some [ 0x20 ]) ~u:36;
  case bn c ~name:"I2C address-only (stop), no reply: timeout" ~comm:0x0 ~addr:0x50 ~len:0 ~addr_only:true ~data:[]
    ~want_req:[ 0x00; 0x00; 0x50 ] ~reply:None ~u:30
