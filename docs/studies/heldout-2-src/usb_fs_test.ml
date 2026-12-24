(* usb_fs board vs a full-speed host model (adapted from the usb_ls bench
   in dsl/interp/test/t_fanout_misc.ml): 5 cycles a bit, J = D+ high. *)
open Protodsl
open Protointerp
open Harness
module I = Interp
module B = Hardcaml.Bits

let p = Usb_fs.p
let bits_msb w v = List.init w (fun i -> (v lsr (w - 1 - i)) land 1 = 1)
let bits_lsb w v = List.init w (fun i -> (v lsr i) land 1 = 1)
let byte_of bs = List.fold_left (fun (a, i) b -> ((if b then a lor (1 lsl i) else a), i + 1)) (0, 0) bs |> fst

type ustage = Tx of (bool * bool) list | Gap of int | Rx of int * (upkt -> unit)
and upkt = { sop : int; se0 : int; j_at : int; bits : bool list; stuff_ok : bool; on_grid : bool }

(* (D+, D-) *)
let usb_j = (true, false) and usb_k = (false, true) and usb_se0 = (false, false)

let usb_crc5 bits =
  let r = List.fold_left (fun r b -> let f = b <> ((r lsr 4) land 1 = 1) in ((r lsl 1) lxor if f then 0x05 else 0) land 0x1F) 0x1F bits in
  bits_msb 5 (r lxor 0x1F)

let usb_crc16 bits =
  let r = List.fold_left (fun r b -> let f = b <> ((r lsr 15) land 1 = 1) in ((r lsl 1) lxor if f then 0x8005 else 0) land 0xFFFF) 0xFFFF bits in
  bits_msb 16 (r lxor 0xFFFF)

let pid_bits p = bits_lsb 8 ((lnot p land 0xF) lsl 4 lor p)
let sync_bits = bits_lsb 8 0x80
let token pid ~addr ~endp = let f = bits_lsb 7 addr @ bits_lsb 4 endp in sync_bits @ pid_bits pid @ f @ usb_crc5 f
let data_pkt pid bytes = let d = List.concat_map (bits_lsb 8) bytes in sync_bits @ pid_bits pid @ d @ usb_crc16 d
let handshake_pkt pid = sync_bits @ pid_bits pid

let rec bytes_of = function
  | [] -> []
  | l -> byte_of (List.filteri (fun i _ -> i < 8) l) :: bytes_of (List.filteri (fun i _ -> i >= 8) l)

let usb_states bits =
  let rec stuff run = function
    | [] -> if run = 6 then [ false ] else []
    | b :: rest -> if run = 6 then false :: stuff 0 (b :: rest) else b :: stuff (if b then run + 1 else 0) rest
  in
  let _, l = List.fold_left (fun (lv, acc) b -> let lv = if b then lv else if lv = usb_j then usb_k else usb_j in (lv, lv :: acc)) (usb_j, []) (stuff 0 bits) in
  List.rev l @ [ usb_se0; usb_se0; usb_j ]

let unstuff bits =
  let rec go run ok = function
    | [] -> ([], ok)
    | b :: rest ->
        if run = 6 then go 0 (ok && not b) rest
        else let l, ok = go (if b then run + 1 else 0) ok rest in (b :: l, ok)
  in
  go 0 true bits

type uhost = {
  mutable stages : ustage list;
  mutable since : int;
  mutable sop : int;
  mutable states : (bool * bool) list;
  mutable se0_at : int;
  mutable trans : int list;
  mutable prev : bool * bool;
}

let usb_drive h now =
  match h.stages with
  | Tx l :: _ -> let k = (now - h.since) / p in if k < List.length l then Some (List.nth l k) else None
  | _ -> None

let next_stage h now = h.stages <- List.tl h.stages; h.since <- now + 1; h.sop <- -1; h.states <- []; h.se0_at <- -1; h.trans <- []

let usb_observe h now lv =
  (match h.stages with
  | Tx l :: _ -> if now - h.since + 1 >= p * List.length l then next_stage h now
  | Gap n :: _ -> if now - h.since + 1 >= n then next_stage h now
  | Rx (timeout, k) :: _ ->
      if lv <> h.prev then h.trans <- now :: h.trans;
      if h.sop < 0 then (
        if lv = usb_k then (h.sop <- now; h.trans <- [ now ])
        else if now - h.since > timeout then (k { sop = -1; se0 = -1; j_at = -1; bits = []; stuff_ok = false; on_grid = false }; next_stage h now))
      else if h.se0_at < 0 then (
        if (now - h.sop) mod p = p / 2 then h.states <- h.states @ [ lv ];
        if lv = usb_se0 then h.se0_at <- now)
      else if lv = usb_j then (
        let levels = List.filter (fun s -> s <> usb_se0) h.states in
        let _, raw = List.fold_left (fun (pv, acc) s -> (s, (s = pv) :: acc)) (usb_j, []) levels in
        let bits, stuff_ok = unstuff (List.rev raw) in
        let on_grid = List.for_all (fun t -> t > h.se0_at || (t - h.sop) mod p = 0) h.trans in
        k { sop = h.sop; se0 = h.se0_at; j_at = now; bits; stuff_ok; on_grid };
        next_stage h now)
  | [] -> ());
  h.prev <- lv

let usb_run c h ~cycles =
  let conflicts = ref 0 in
  let lv = Array.make I.pins true in
  for _ = 1 to cycles do
    let now = I.cycle c in
    let o = I.outputs c in
    let dp, dm =
      match usb_drive h now with
      | Some (a, b) ->
          if o.(16).I.enable || o.(17).I.enable then incr conflicts;
          (a, b)
      | None -> ((if o.(16).I.enable then o.(16).I.value else true), if o.(17).I.enable then o.(17).I.value else false)
    in
    lv.(16) <- dp;
    lv.(17) <- dm;
    ignore (I.step c lv);
    usb_observe h now (dp, dm)
  done;
  !conflicts

let () =
  Printf.printf "usb_fs: usb_fs_board vs a full-speed host model, %d cycles a bit\n" p;
  let setup = [ 0x80; 0x06; 0x00; 0x01; 0x00; 0x00; 0x40; 0x00 ] in
  let c = I.create (Proto.ir Usb_fs.usb_fs_board) in
  let d = "usb_device" in
  ignore (I.push c d "ep0_in" (B.concat_msb [ bits 4 4; B.of_int64 ~width:64 0x01100112L ]));
  I.start c d "serve";
  let got = ref [] in
  let rx name = Rx (40 * p, fun pk -> got := (name, pk) :: !got) in
  let reset = List.init (600 / p) (fun _ -> usb_se0) (* 10 us of SE0 *) in
  let g n = n * p in
  let h =
    {
      stages =
        [ Gap 100; Tx reset; Gap (g 10); Tx (usb_states (token 0xD ~addr:0 ~endp:0)); Gap (g 4); Tx (usb_states (data_pkt 0x3 setup)); rx "ack";
          Gap (g 10); Tx (usb_states (token 0x9 ~addr:0 ~endp:0)); rx "data1"; Gap (g 3); Tx (usb_states (handshake_pkt 0x2)); Gap (g 10);
          Tx (usb_states (token 0x9 ~addr:0 ~endp:1)); rx "nak"; Gap (g 30) ];
      since = 0; sop = -1; states = []; se0_at = -1; trans = []; prev = usb_j;
    }
  in
  let conflicts = usb_run c h ~cycles:(1800 * p) in
  check_eq "no bus conflicts" show_int 0 conflicts;
  check_eq "device" show_status I.Busy (I.status c d);
  check_eq "events: reset, SETUP (good, 10 bytes), IN EP0 ACKed" show_hexes [ 0x100; 0x58A; 0x400 ] (drain c d "events");
  check_eq "out_bytes: SETUP data + CRC" show_hexes (setup @ [ 0xDD; 0x94 ]) (drain c d "out_bytes");
  List.iter
    (fun (n, want) ->
      match List.assoc_opt n !got with
      | None -> check (n ^ ": received") false
      | Some pk ->
          check_eq (n ^ ": bytes (SYNC first)") show_hexes want (bytes_of pk.bits);
          check (n ^ ": stuffing right, every edge on the grid") (pk.stuff_ok && pk.on_grid);
          Printf.printf "  %s: SOP %d, EOP SE0 %d cycles (%d ns; T_FEOPT 160..175 ns)\n" n pk.sop (pk.j_at - pk.se0)
            ((pk.j_at - pk.se0) * 50 / 3))
    [ ("ack", [ 0x80; 0xD2 ]);
      ("data1", [ 0x80; 0x4B; 0x12; 0x01; 0x10; 0x01 ] @ bytes_of (usb_crc16 (List.concat_map (bits_lsb 8) [ 0x12; 0x01; 0x10; 0x01 ])));
      ("nak", [ 0x80; 0x5A ]) ];
  exit (if !failures = 0 then 0 else 1)
