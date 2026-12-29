(* Cyclesim tests of the port's line coder (tport.ml section 7, feature
   coder) against the reference (Linecoder.tx_cell / rx_cell: the same
   step functor over Bits):
   - the bank scenarios of docs/studies/linecode-2.md section 5: 6 ports
     run in lockstep (one cycle loop, one bank value), each its own code,
     base, direction and timing (a, b), words of random lengths queued as
     soon as txr; TX: the pin and the aux (ck_o) in every cycle of every
     cell; RX: the bits read and the violation flag (cells flipped at
     random);
   - raw words (f[12]) between coded ones, vend (an RX word ends at a
     violation), the carrier gate;
   - 10BASE-T on the coder with rsy (the resync rule of linecode-2
     section 6): the port decodes the frame itself (eth_rx: the SFD hunt
     rows, then Manchester), at skew up to +-3 % and jitter +-0.5 cycle;
     TX: each cell exactly 3 cycles. *)
module Tp = Js_asic.Tport
module L = Linecoder
open Hardcaml

let p = { Tp.default with feat = { Tp.all with manch = false; coder = true; hs = true } }

module T = Tp.Make (struct
    let p = p
  end)

module Sim = Cyclesim.With_interface (T.I) (T.O)

let sb = L.sb_of_rows p.rows
let row_w = L.row_w ~sb

type port =
  { sim : Sim.t
  ; i : Bits.t ref T.I.t
  ; o : Bits.t ref T.O.t (* before the edge: this cycle's combinational outputs *)
  ; oa : Bits.t ref T.O.t (* after: the registers of the next cycle *)
  ; mutable now : int
  ; mutable other : int -> int (* the other side's wire in cycle t *)
  ; mutable net0 : int -> int
  ; pin : (int, int * int * int) Hashtbl.t (* cycle -> pin_o, pin_oe, ck_o *)
  ; mutable bus : (unit -> unit) option
  ; mutable rd : bool
  }

let set (r : Bits.t ref) w v = r := Bits.of_int ~width:w v

let bank_bits words =
  Bits.concat_lsb (List.init p.rows (fun r -> Bits.of_int ~width:row_w (try List.nth words r with _ -> 0)))

let create bank =
  let sim = Sim.create T.create in
  let h =
    { sim; i = Cyclesim.inputs sim; o = Cyclesim.outputs ~clock_edge:Before sim; oa = Cyclesim.outputs sim; now = 0
    ; other = (fun _ -> 0); net0 = (fun _ -> 0); pin = Hashtbl.create 1024; bus = None; rd = false }
  in
  h.i.bank := bank;
  h.i.reset := Bits.vdd;
  Cyclesim.cycle sim;
  h.i.reset := Bits.gnd;
  h

let wire h t =
  match Hashtbl.find_opt h.pin t with Some (o, oe, _) when oe = 1 -> o | _ -> if t < 0 then 0 else h.other t

let step h =
  let t = h.now in
  set h.i.pin_s 1 (wire h (t - 2));
  set h.i.nets 4 (h.net0 (t - 2));
  set h.i.tbase 16 (t land 0xffff);
  (match h.bus with Some f -> f () | None -> ());
  if h.rd then h.i.rd := Bits.vdd;
  Cyclesim.cycle h.sim;
  Hashtbl.replace h.pin t (Bits.to_int !(h.o.pin_o), Bits.to_int !(h.o.pin_oe), Bits.to_int !(h.o.ck_o));
  (* the latches' copies, one cycle late *)
  if h.bus <> None then (h.i.wd_q := !(h.i.wd); h.i.f_q := !(h.i.f));
  h.i.wr := Bits.gnd;
  h.i.rd := Bits.gnd;
  h.bus <- None;
  h.rd <- false;
  h.now <- t + 1

(* a bus write in this cycle (the next [step]) *)
let write h ~op ~f ~wd =
  h.bus <-
    Some
      (fun () ->
        h.i.wr := Bits.vdd;
        set h.i.op 2 op;
        set h.i.f Tp.f_width f;
        set h.i.wd 16 wd)

let write1 h ~op ~f ~wd = write h ~op ~f ~wd; step h

let cfg h ?(ck = 0) ~mode ~a ~b ~x15 () =
  let mb = List.fold_left (fun acc k -> acc lor (1 lsl k)) 0 mode in
  write1 h ~op:Tp.op_cfg ~f:Tp.r_mode ~wd:mb;
  write1 h ~op:Tp.op_cfg ~f:Tp.r_a ~wd:a;
  write1 h ~op:Tp.op_cfg ~f:Tp.r_b ~wd:b;
  write1 h ~op:Tp.op_cfg ~f:(Tp.f_ext Tp.x_ck) ~wd:ck;
  write1 h ~op:Tp.op_cfg ~f:(Tp.f_ext Tp.x_coder) ~wd:x15

let item_f ?(tx = false) ?(keep = false) ?(last = false) ?(rep = false) ?(raw = false) n =
  let b x k = if x then 1 lsl k else 0 in
  ((n - 1) land 0xf) lor b tx Tp.f_tx lor b keep Tp.f_keep lor b last Tp.f_last lor b rep Tp.f_rep lor b raw Tp.f_raw

let txr h = Bits.to_int !(h.oa.txr) = 1
let rxv h = Bits.to_int !(h.oa.rxv) = 1
let q h = Bits.to_int !(h.oa.q)
let flags h = Bits.to_int !(h.oa.flags)
let bits_of v n = List.init n (fun k -> (v lsr k) land 1 = 1)
let word_of l = List.fold_left (fun (acc, k) b -> ((if b then acc lor (1 lsl k) else acc), k + 1)) (0, 0) l |> fst

let rec split_words ?(min_n = 1) l =
  match l with
  | [] -> []
  | _ ->
    let n = min (List.length l) (min_n + Random.int (17 - min_n)) in
    List.filteri (fun i _ -> i < n) l :: split_words ~min_n (List.filteri (fun i _ -> i >= n) l)

(* ---- one port's job: a TX frame or an RX frame, run cycle by cycle ---- *)

type job =
  { h : port
  ; name : string
  ; tick : unit -> unit (* this cycle's bus decision; called before [step] *)
  ; check : unit -> string option (* after the run: None = pass *)
  }

(* a TX frame of [bits] in words of random lengths (raw: the words that
   bypass the coder, [rawk] the index of one, or -1) *)
let tx_job ?(rawk = -1) ~bank (c : L.t) ~a ~b ~bits =
  let h = create bank in
  cfg h ~mode:[ Tp.m_idle_drv ] ~a ~b ~x15:(L.port_word c) ();
  let words = Array.of_list (split_words bits) in
  let nw = Array.length words in
  let k = ref 0 and w0 = ref (-1) in
  let tick () =
    if !k < nw && (txr h || !k = 0) && h.bus = None then begin
      let w = words.(!k) in
      if !k = 0 then w0 := h.now;
      write h ~op:Tp.op_item ~f:(item_f ~tx:true ~last:(!k = nw - 1) ~raw:(!k = rawk) (List.length w)) ~wd:(word_of w);
      incr k
    end
  in
  let check () =
    (* the reference: word by word (raw words bypass), the frame's cells *)
    let st = ref (L.fresh c ~level:c.inv) and cells = ref [] in
    Array.iteri
      (fun wi w ->
        let q = ref w and first = ref true in
        let lastw = wi = nw - 1 in
        if wi = rawk then
          List.iter (fun d -> let l, x, _, st' = L.tx_cell ~raw:true c !st ~d in cells := (l, x) :: !cells; st := st') w
        else
          while not (!q = [] && ((not !first) || true) && (L.needs c !st || (lastw && L.frame_end c !st))) do
            first := false;
            let d = match !q with b :: _ -> b | [] -> false in
            let l, x, tk, st' = L.tx_cell c !st ~d in
            cells := (l, x) :: !cells;
            st := st';
            if tk then q := List.tl !q
          done)
      words;
    let cells = List.rev !cells in
    let per = a + b in
    let s = !w0 + 3 in
    let bad = ref [] in
    List.iteri
      (fun ci (l, x) ->
        for j = 0 to per - 1 do
          let t = s + (ci * per) + j in
          match Hashtbl.find_opt h.pin t with
          | Some (o, oe, ck) -> if oe <> 1 || o <> Bool.to_int l || ck <> Bool.to_int x then bad := (t, ci) :: !bad
          | None -> bad := (t, ci) :: !bad
        done)
      cells;
    (* then idle (the frame is last) *)
    let tend = s + (List.length cells * per) in
    (match Hashtbl.find_opt h.pin (tend + 1) with
     | Some (o, _, _) when o <> 0 -> bad := (tend + 1, -1) :: !bad
     | _ -> ());
    if flags h land 1 <> 0 then bad := (0, -2) :: !bad;
    match !bad with
    | [] -> None
    | l -> let t, ci = List.nth l (List.length l - 1) in Some (Printf.sprintf "%d bad cycles, first %d (cell %d of %d)" (List.length l) t ci (List.length cells))
  in
  { h; name = c.name ^ " tx"; tick; check }

(* an RX frame: the sender's cells on the wire, a cell every a + b cycles,
   each sampled at its middle by the port's reads; one in ~20 flipped *)
let rx_job ?(vend = false) ~bank (c : L.t) ~sender ~a ~b ~bits =
  let h = create bank in
  cfg h ~mode:[] ~a ~b ~x15:(L.port_word ~vend c) ();
  let cells = List.map (fun l -> if Random.int 20 = 0 then not l else l) (L.levels (fst (L.encode ~level:sender.L.inv sender bits))) in
  let cells = Array.of_list cells in
  (* the reference over the cells (then the idle line, 0): the bits, and
     whether a violation comes before the last bit; with vend one 16-bit
     word, ended at its 16th bit or at the first violation *)
  let ext = Array.append cells (Array.make 64 false) in
  let st = ref (L.fresh c ~level:c.inv) and got = ref [] and mis_before = ref false and vmis = ref false in
  let viols = ref [] in
  (try
     Array.iteri
       (fun ci cell ->
         let bt, v, st' = L.rx_cell c !st ~cell in
         st := st';
         if v then viols := ci :: !viols;
         if vend && v then (vmis := true; raise Exit);
         (match bt with Some x -> got := x :: !got; if !viols <> [] then mis_before := true | None -> ());
         if vend && List.length !got = 16 then raise Exit;
         if (not vend) && ci >= Array.length cells - 1 then raise Exit)
       ext
   with Exit -> ());
  let ref_bits = List.rev !got in
  let nb = List.length ref_bits in
  let words = Array.of_list (if vend then [ List.init 16 (fun _ -> false) ] else if nb = 0 then [] else split_words ~min_n:6 (List.init nb (fun _ -> false))) in
  let nw = Array.length words in
  let per = a + b in
  let k = ref 0 and s = ref (-1) and res = ref [] in
  let tick () =
    if rxv h then (h.rd <- true; res := (q h, List.length words.(List.length !res)) :: !res)
    else if !k < nw && (txr h || !k = 0) && h.bus = None && (not vend || !k = 0) then begin
      if !k = 0 then begin
        s := h.now + 2;
        (* read j at s + a + j per samples the wire at s + a - 2 + j per *)
        let t0 = !s + a - 2 - (per / 2) in
        h.other <- (fun t -> let j = (t - t0) / per in if t < t0 || j >= Array.length cells then 0 else Bool.to_int cells.(j))
      end;
      write h ~op:Tp.op_item ~f:(item_f ~keep:true ~last:(!k = nw - 1) (List.length words.(!k))) ~wd:0;
      incr k
    end
  in
  let check () =
    let res = List.rev !res in
    let mis = flags h land 4 <> 0 in
    let want_mis = if vend then !vmis else !mis_before in
    let got =
      if vend then (match res with [ (v, _) ] -> List.filteri (fun i _ -> i >= 16 - nb) (bits_of v 16) | _ -> [])
      else List.concat_map (fun (v, n) -> List.filteri (fun i _ -> i >= 16 - n) (bits_of v 16)) res
    in
    if flags h land 1 <> 0 then Some "under: the bench was late"
    else if vend && List.length res <> 1 then Some (Printf.sprintf "vend: %d results" (List.length res))
    else if got <> ref_bits then Some (Printf.sprintf "bits: got %d, want %d" (List.length got) nb)
    else if mis <> want_mis then Some (Printf.sprintf "mis %b, want %b" mis want_mis)
    else None
  in
  { h; name = c.name ^ " rx"; tick; check }

let run jobs ~cycles =
  for _ = 1 to cycles do
    List.iter (fun j -> j.tick (); step j.h) jobs
  done;
  List.filter_map (fun j -> Option.map (fun e -> j.name ^ ": " ^ e) (j.check ())) jobs

let rnd n = List.init n (fun _ -> Random.bool ())
let bytes_lsb l = List.concat_map (fun v -> List.init 8 (fun k -> (v lsr k) land 1 = 1)) l
let eth_frame payload = bytes_lsb ([ 0x55; 0x55; 0x55; 0x55; 0x55; 0x55; 0x55; 0xD5 ] @ payload)

let scenarios =
  let open L in
  [ ("eth", [ (eth_tx, `Tx); (eth_rx, `Rx); (manchester, `Rx); (nrz, `Tx); (manchester_ii, `Tx); (inverted nrz, `Rx) ])
  ; ("usb", [ (usb, `Tx); ({ usb with base = 1 }, `Rx); (nrz, `Tx); (usb, `Rx); (nrz, `Rx); ({ usb with base = 1 }, `Tx) ])
  ; ("can", [ (can, `Tx); (can, `Rx); (biphase_mark, `Tx); (biphase_mark, `Rx); (can, `Rx); (biphase_mark, `Tx) ])
  ; ("pulses", [ (ws2812, `Tx); (ws2812, `Rx); (nec, `Tx); (nec, `Rx); (ws2812, `Tx); (nec, `Rx) ])
  ; ("pairs", [ (arinc, `Tx); (spacewire, `Tx); (arinc, `Tx); (nrzi, `Rx); (nrzi, `Tx); (spacewire, `Tx) ])
  ; ("ami", [ (ami, `Tx); (arinc, `Tx); (nrzi, `Rx); (ami, `Tx); (nrzi, `Tx); (arinc, `Tx) ])
  ; ("asi", [ (apm, `Tx); (manchester, `Rx); (nrz, `Tx); (apm, `Tx); (manchester, `Tx); (nrz, `Rx) ])
  ; ("miller", [ (miller, `Tx); (miller, `Rx); (inverted nrzi, `Rx); (nrzi, `Tx); (inverted nrzi, `Tx); (nrz, `Rx) ])
  ; ("dm-knx", [ (diff_manchester, `Tx); (diff_manchester, `Rx); (knx, `Tx); (knx, `Rx); (inverted knx, `Tx); (inverted knx, `Rx) ])
  ; ("hdlc", [ (hdlc_nrzi, `Tx); (hdlc_nrzi, `Rx); (nrz, `Tx); (hdlc_nrzi, `Rx); (nrz, `Rx); (hdlc_nrzi, `Tx) ])
  ; ("hdlc2", [ (hdlc_nrz, `Tx); (hdlc_nrz, `Rx); (nrz, `Tx) ])
  ; ("dcc", [ (dcc, `Tx); (dcc, `Rx); (ws2812, `Tx); (ws2812, `Rx) ])
  ; ("pulse2", [ (dshot, `Tx); (dshot, `Rx) ])
  ; ("pulse3", [ (joybus, `Tx); (joybus, `Rx); (sirc, `Tx); (sirc, `Rx) ])
  ; ("pulse4", [ (peci, `Tx); (peci, `Rx); (biphase_space, `Tx); (biphase_space, `Rx) ]) ]

let%expect_test "the coder on 6 ports at once, one bank: TX cells and RX bits against the reference" =
  Random.init 5;
  let total = ref 0 and fails = ref [] in
  List.iter
    (fun (name, ports) ->
      for round = 1 to 3 do
        let tab, endf, cs = L.pack ~rows:p.rows (List.map fst ports) in
        let bank = bank_bits (L.bank_words ~rows:p.rows (tab, endf)) in
        let jobs =
          List.map2
            (fun (c0, dir) c ->
              let a = 1 + Random.int 3 and b = 1 + Random.int 3 in
              incr total;
              match dir with
              | `Tx -> tx_job ~bank c ~a ~b ~bits:(rnd (1 + Random.int 60))
              | `Rx ->
                let sender, bits = if c0.L.rx_only then (List.nth cs 0, eth_frame (List.init 3 (fun _ -> Random.int 256))) else (c, rnd (8 + Random.int 60)) in
                rx_job ~bank c ~sender ~a ~b ~bits)
            ports cs
        in
        let errs = run jobs ~cycles:3000 in
        List.iter (fun e -> fails := Printf.sprintf "%s/%d %s" name round e :: !fails) errs
      done)
    scenarios;
  Printf.printf "%d port runs, %d failures\n" !total (List.length !fails);
  List.iter print_endline (List.rev !fails);
  [%expect {| 231 port runs, 0 failures |}]

let%expect_test "raw words between coded words; vend; the carrier" =
  Random.init 9;
  let bad = ref 0 in
  for _ = 1 to 20 do
    List.iter
      (fun c ->
        let tab, endf, cs = L.pack ~rows:p.rows [ c ] in
        let bank = bank_bits (L.bank_words ~rows:p.rows (tab, endf)) in
        let c = List.hd cs in
        let bits = rnd (20 + Random.int 40) in
        let nwords = List.length (split_words bits) in
        ignore nwords;
        let j = tx_job ~rawk:1 ~bank c ~a:1 ~b:2 ~bits in
        match run [ j ] ~cycles:2000 with [] -> () | e -> incr bad; List.iter print_endline e)
      [ L.manchester; L.usb; L.can; L.nrzi ]
  done;
  Printf.printf "raw: %d failures\n" !bad;
  (* vend: an HDLC receive ends at the closing flag (its 6th 1) *)
  let bad = ref 0 in
  for _ = 1 to 30 do
    List.iter (fun c ->
        let tab, endf, cs = L.pack ~rows:p.rows [ c ] in
        let bank = bank_bits (L.bank_words ~rows:p.rows (tab, endf)) in
        let c = List.hd cs in
        let j = rx_job ~vend:true ~bank c ~sender:c ~a:1 ~b:1 ~bits:(rnd 12) in
        match run [ j ] ~cycles:400 with [] -> () | e -> incr bad; List.iter print_endline e)
      [ L.hdlc_nrz; L.manchester; L.usb ]
  done;
  Printf.printf "vend: %d failures\n" !bad;
  (* the carrier: marks are the level AND net[cnet] *)
  let tab, endf, cs = L.pack ~rows:p.rows [ L.nec ] in
  let h = create (bank_bits (L.bank_words ~rows:p.rows (tab, endf))) in
  let c = List.hd cs in
  h.net0 <- (fun t -> if t mod 4 < 2 then 0b10 else 0);
  cfg h ~mode:[ Tp.m_idle_drv ] ~a:3 ~b:3 ~x15:(L.port_word ~car:true ~cnet:1 c) ();
  let w0 = h.now in
  write1 h ~op:Tp.op_item ~f:(item_f ~tx:true ~last:true 8) ~wd:0xA5;
  for _ = 1 to 300 do step h done;
  let cells = L.levels (fst (L.encode c (bits_of 0xA5 8))) in
  let bad = ref 0 in
  List.iteri (fun ci l -> for j = 0 to 5 do
      let t = w0 + 3 + (ci * 6) + j in
      let o, _, _ = Hashtbl.find h.pin t in
      let want = Bool.to_int l land (if (t - 2) mod 4 < 2 then 1 else 0) in
      if o <> want then incr bad done) cells;
  Printf.printf "carrier: %d cells, %d bad cycles\n" (List.length cells) !bad;
  [%expect {|
    raw: 0 failures
    vend: 0 failures
    carrier: 25 cells, 0 bad cycles
    |}]

(* ---- 10BASE-T: the port decodes (eth_rx) with rsy on both edges ---- *)

let wave ~t0 ~h0 ~j cells =
  let cells = Array.of_list (cells @ List.init 6 (fun _ -> true)) in
  let n = Array.length cells in
  let bnd = Array.init (n + 1) (fun k -> t0 +. (float k *. h0) +. if k = 0 || k = n then 0. else Random.float (2. *. j) -. j) in
  fun t ->
    let x = float t in
    if x < bnd.(0) || x >= bnd.(n) then 0
    else (
      let lo = ref 0 and hi = ref n in
      while !hi - !lo > 1 do
        let m = (!lo + !hi) / 2 in
        if x >= bnd.(m) then lo := m else hi := m
      done;
      Bool.to_int cells.(!lo))

let eth_bank, eth_tx, eth_rx =
  let tab, endf, cs = L.pack ~rows:p.rows [ L.eth_tx; L.eth_rx ] in
  (bank_bits (L.bank_words ~rows:p.rows (tab, endf)), List.nth cs 0, List.nth cs 1)

let eth_rx_run ~skew ~j ~payload_n ~lost =
  let h = create eth_bank in
  let payload = List.init payload_n (fun _ -> Random.int 256) in
  let frame = L.levels (fst (L.encode eth_tx (eth_frame payload))) in
  let frame = List.filteri (fun i _ -> i >= lost) frame in
  let t0 = 40. +. Random.float 3. in
  let h0 = 3. *. (1. +. skew) in
  h.other <- wave ~t0 ~h0 ~j frame;
  cfg h ~mode:[ Tp.m_rsy; Tp.m_erise; Tp.m_efall ] ~a:1 ~b:2 ~x15:(L.port_word eth_rx) ();
  write1 h ~op:Tp.op_item ~f:(item_f ~keep:true ~rep:true 16) ~wd:0;
  let got = ref [] in
  let tend = int_of_float (t0 +. (float (List.length frame + 6) *. h0)) + 60 in
  while h.now < tend do
    if rxv h then (got := List.rev (bits_of (q h) 16) @ !got; h.rd <- true);
    step h
  done;
  let got = List.rev !got and want = bytes_lsb payload in
  let n = List.length want in
  let got = List.filteri (fun i _ -> i < n) got in
  n - List.length got + List.fold_left2 (fun a x y -> if x = y then a else a + 1) 0 got (List.filteri (fun i _ -> i < List.length got) want)

let%expect_test "10BASE-T on the coder: the port's own decode, rsy (both edges), a = 1, b = 2" =
  Random.init 11;
  (* TX: every cell exactly 3 cycles *)
  let bits = eth_frame (List.init 64 (fun _ -> Random.int 256)) in
  let j = tx_job ~bank:eth_bank eth_tx ~a:1 ~b:2 ~bits in
  (match run [ j ] ~cycles:(List.length bits * 6 + 400) with
   | [] -> Printf.printf "TX: %d bits, every cell 3 cycles on the pin: ok\n" (List.length bits)
   | e -> List.iter print_endline e);
  Printf.printf "%-8s %-6s %6s %s\n" "skew" "jitter" "frames" "payload bit errors";
  List.iter
    (fun (skew, j) ->
      let frames = 10 in
      let e = ref 0 in
      for _ = 1 to frames do
        e := !e + eth_rx_run ~skew ~j ~payload_n:64 ~lost:(Random.int 40)
      done;
      Printf.printf "%-+8g %-6g %6d %d\n" skew j frames !e)
    [ 0., 0.; 1e-4, 0.; -1e-4, 0.; 1e-3, 0.; -1e-3, 0.; 1e-2, 0.; -1e-2, 0.; 3e-2, 0.; -3e-2, 0.; 1e-4, 0.25; 1e-4, 0.5; -1e-4, 0.5 ];
  List.iter (fun skew -> Printf.printf "1500-byte frame at %+g: %d errors\n" skew (eth_rx_run ~skew ~j:0. ~payload_n:1500 ~lost:(Random.int 40))) [ 1e-4; -1e-4 ];
  [%expect {|
    TX: 576 bits, every cell 3 cycles on the pin: ok
    skew     jitter frames payload bit errors
    +0       0          10 0
    +0.0001  0          10 0
    -0.0001  0          10 0
    +0.001   0          10 0
    -0.001   0          10 0
    +0.01    0          10 0
    -0.01    0          10 0
    +0.03    0          10 0
    -0.03    0          10 0
    +0.0001  0.25       10 0
    +0.0001  0.5        10 0
    -0.0001  0.5        10 0
    1500-byte frame at +0.0001: 0 errors
    1500-byte frame at -0.0001: 0 errors
    |}]
