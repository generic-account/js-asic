(* Held-out set 1: MIPI I3C Basic SDR controller (private write / read,
   ENTDAA, IBI; docs/studies/heldout-1-src/i3c.ml, its notes) in the core.
   Host names, as the old ones: FIFOs cmds (18 bits: 2 words, low first:
   op 17:16, addr 15:8, count 7:0), wdata, rdata, status, ibis, daa (64
   bits: 4 words, low first), pins scl sda_od sda_pp (the two SDA pins
   tied on the board, the old's), transaction serve.

   How the old behaviour maps (no new statement or field):
   - three ports in lockstep on one cell ([cell] cycles, half an SCL
     period: 16 cycles = 3.75 MHz SCL): SCL a plain NRZ line whose words
     are its levels (low, high, ...: 8 SCL periods a 16-cell word), its
     rest a segment (High: the bus free; Low: a pause); sda_od (open
     drain) and sda_pp (push-pull, released at rest) each one bit a
     period (Rate (cell + 2) (cell - 2): the change 1 cycle after SCL's
     fall, the read 2 cycles after its rise), MSB first. A transfer is a
     run of SCL periods with one SDA port's words: the SCL word At T, the
     SDA word At T + 1, the rest queued in the order the ports take them
     (Lib-style generator, [transfer]); between transfers SCL is held low
     (I3C SCL may stretch in its low phase), as the old's fresh
     transfers. So the old G-ODPP workaround stays (two pins, each switch
     a pause), but every switch is cheap;
   - START, Sr and STOP are segments of sda_od At times inside the SCL
     levels (SDA low with SCL high, t_CAS a cycle more than 40 ns; STOP
     after SCL's rise): the old's G-REST (a clock resting at its idle
     level) and G-DRIVE-IN-LAST-BIT (a drive inside the T bit's high
     phase: the read abort's Sr) are gone: SCL's rest is a segment, the
     Sr's low an At inside the T bit's high phase (put when the transfer
     starts: last is known before; with T = 0 the target holds SDA low
     there too, so the waveform is the old's either way);
   - arbitration on the 7E header: check Arb on sda_od; a loss reads on
     (the IBI's address), we drive its ACK as the old's by_receiver;
   - the ACK slots and the reads after a header are their own transfers
     (a pause first), like the old's od / pp switch.
   Rate: SCL 3.75 MHz (30 % of 12.5 MHz; slower is allowed): one SCL
   period two cells, as qspi_dtr's cell; the thread keeps a 16-cell SCL
   word queued. Gaps: none of the core's; the old's G-READBACK (OD high
   >= 3 cycles) is moot at this rate. *)
open Jscore
open Core
open Lib

let cell = match Sys.getenv_opt "I3C_CELL" with Some s -> int_of_string s | None -> 8

(* a stamp to the first At of a transfer: more than the last SCL word
   (the last blocking put of a transfer returns as it starts: the next
   transfer starts after this one's end); t_CAS (> 38.4 ns); bus free *)
let margin = (16 * cell) + 32 and t_cas = 3 and t_buf = 78

(* status codes *)
let s_ok = 0 and s_nack = 1 and s_ibi_won = 2 and s_ended = 3 and s_daa_done = 4

(* an SDA item of a transfer: sent (and read back: [Xfer], into a reg) or read *)
type it = Tx of expr * int | Xfer of expr * int * reg | Rx of reg * int

let word ?(check = `No) ~drive ~read ~last v n = Word { v; n = K n; drive; read; check; rep = false; last; raw = false }
let seg level len = Seg { level; len = K len }

(* [transfer ~pre items] on [port]: the SDA items' bits, one SCL period
   each, from T (the first period's SCL fall; t holds T - the prefix: the
   caller's stamp + margin). [pre]: `At (SCL falls at T from a pause or
   the bus free), `Sr (SCL rises at T - 2 cells, sda_od low a cell later,
   released at T + 1: a repeated START), `Start (sda_od low at T - t_CAS,
   SCL high: a START; port = od). [abort] (cond, t2): when cond, sda_od
   low inside the last bit's high phase (an Sr there; it holds; At t2).
   Returns after the last bit (SCL held low). *)
let transfer ~scl ~od ~port ~t ~pre ?abort items =
  let c = cell in
  let n_of = function Tx (_, n) | Xfer (_, n, _) | Rx (_, n) -> n in
  let total = List.fold_left (fun s i -> s + n_of i) 0 items in
  let rec groups s = if s <= 0 then [] else min 8 s :: groups (s - 8) in
  let scl_word k = word ~drive:true ~read:false ~last:false (K (0x5555 land ((1 lsl (2 * k)) - 1))) (2 * k) in
  let scl_items =
    (match pre with `Sr -> [ (-2 * c, word ~drive:true ~read:false ~last:false (K 3) 2) ] | _ -> [])
    @ List.mapi (fun j k -> (16 * c * j, scl_word k)) (groups total)
    @ [ (2 * c * total, seg `Low 0) ]
  in
  let nitems = List.length items in
  let _, sda_items =
    List.fold_left
      (fun (cum, acc) i ->
        let last = List.length acc = nitems - 1 in
        let w = match i with Tx (v, n) -> word ~drive:true ~read:false ~last v n | Xfer (v, n, _) -> word ~check:(if port == od then `Arb else `No) ~drive:true ~read:true ~last v n | Rx (_, n) -> word ~drive:false ~read:true ~last (K 0) n in
        (cum + n_of i, acc @ [ (1 + (2 * c * cum), 1 + (2 * c * (cum + n_of i)), i, w) ]))
      (0, []) items
  in
  let add d = if d = 0 then [] else [ Set (t, Op (Add, R t, K d)) ] in
  let sda0 = match sda_items with (_, _, _, w) :: _ -> w | [] -> invalid_arg "I3c_s1.transfer: no items" in
  let scl0 = snd (List.hd scl_items) in
  let init, ofs =
    match pre with
    | `At -> ([ Put (scl, scl0, Some t) ] @ add 1 @ [ Put (port, sda0, Some t) ], 1)
    | `Sr -> ([ Put (scl, scl0, Some t) ] @ add c @ [ Put (od, seg `Low (c + 1), Some t); Put (od, seg `Released 0, None) ] @ add (c + 1) @ [ Put (port, sda0, Some t) ], 1)
    | `Start -> ([ Put (od, seg `Low (t_cas + 1), Some t) ] @ add t_cas @ [ Put (scl, scl0, Some t); Put (od, sda0, None) ], 0)
  in
  let ab_at = (2 * c * (total - 1)) + c + (c / 2) in
  let init = match abort with Some (cond, t2) -> init @ [ If (cond, [ Set (t2, Op (Add, R t, K (ab_at - ofs))); Put (od, seg `Low 0, Some t2) ], []) ] | None -> init in
  (* the rest, in the order the ports take them: a put when its port's
     item before starts (the queue's room), a get at its item's end *)
  let rest l pn = List.filteri (fun k _ -> k >= 1) (List.mapi (fun k (s, w) -> (k, s, w)) l) |> List.map (fun (k, _, w) -> (2 * fst (List.nth l (k - 1)), [ Put (pn, w, None) ])) in
  let puts = rest scl_items scl @ rest (List.map (fun (s, _, _, w) -> (s, w)) sda_items) port in
  let gets = List.filter_map (fun (_, e, i, _) -> match i with Rx (r, n) | Xfer (_, n, r) -> Some ((2 * e) + 1, [ Get (port, r, n) ]) | Tx _ -> None) sda_items in
  let sorted = List.stable_sort (fun (a, _) (b, _) -> compare a b) (puts @ gets) in
  let stream = List.concat_map snd sorted in
  (* then past the pause segment's start (SCL's queue empty, its level
     set: an AT is a delay segment holding the level it sees as it is
     written, on an idle port), at least: after the last put (it returns
     as its port's item before starts, or up to the port's accept
     earlier) or the last get (its read) *)
  let fin = 2 * c * total in
  let tail = match List.rev sorted with (k, _) :: _ when k land 1 = 0 -> fin + 12 - (k / 2) | (k, _) :: _ -> fin + 12 - ((k / 2) - c + 2) | [] -> 12 in
  init @ stream @ [ delay tail ]

let i3c_controller () =
  let scl = pin "scl" and sda_od = pin "sda_od" and sda_pp = pin "sda_pp" in
  proc "i3c_controller" [ (scl, `Out); (sda_od, `Od); (sda_pp, `Io) ] (fun () ->
      let cmds = chan ~to_host:false "cmds" and wdata = chan ~to_host:false "wdata" in
      let rdata = chan ~to_host:true "rdata" and status = chan ~to_host:true "status" and ibis = chan ~to_host:true "ibis" and daa = chan ~to_host:true "daa" in
      let lo = var "lo" 16 and hi = var "hi" 16 and op = var "op" 2 and target = var "target" 8 and count = var "count" 8 and n = var "n" 8 in
      let addr = var "addr" 7 and rw = var "rw" 1 and t = var "t" 16 and t2 = var "t2" 16 and w = var "w" 16 and byte_ = var "byte_" 8 and tb = var "tb" 1 in
      let last = var "last" 1 and nack = var "nack" 1 and da = var "da" 7 in
      let g = Array.init 4 (fun k -> var (Printf.sprintf "g%d" k) 16) in
      let fall = falls sda_od in
      let c = cell in
      let bit_rate = rate (K (c + 2)) (K (c - 2)) in
      let scl_c = coder ~idle:High ~msb:true (rate (K 1) (K (c - 1))) in
      let od_c = coder ~od:true ~idle:Released ~msb:true bit_rate and pp_c = coder ~idle:Released ~msb:true bit_rate in
      let go = [ Stamp t; Set (t, Op (Add, R t, K margin)) ] in
      let xfer ?abort ~port ~pre items = go @ transfer ~scl ~od:sda_od ~port ~t ~pre ?abort items in
      let odd v = Op (Or, Op (Shl, v, K 1), Op (Xor, Par v, K 1)) (* v, then its odd parity bit *) in
      let report code v = Push (status, Op (Or, K (code lsl 13), v)) in
      (* P from a pause (SCL low): sda_od low ([full]; else it is already),
         SCL high a cell later, SDA released a cell after that; the bus free *)
      let stop ?(full = true) () =
        go
        (* full: a fresh low (the port may hold a low segment: an At behind
           it queued behind another is not exact) *)
        @ (if full then [ Abort (`Port sda_od); Put (sda_od, seg `Low 0, Some t) ] else [])
        @ [ Set (t, Op (Add, R t, K c)); Put (scl, seg `High 0, Some t); Set (t, Op (Add, R t, K c)); Put (sda_od, seg `Released 0, Some t);
            Set (t, Op (Add, R t, K t_buf)); Wait ([], Some (At_t t, None)) ]
      in
      (* a read byte and its T bit (the target: 1 more); [last]: the Sr in
         the T bit's high phase *)
      let read_byte = xfer ~abort:(R last, t2) ~port:sda_pp ~pre:`At [ Rx (byte_, 8); Rx (tb, 1) ] in
      let blocks =
        [ { name = "init"; body = [ Config (scl, scl_c); Config (sda_od, od_c); Config (sda_pp, pp_c); delay t_buf ] };
          { name = "Idle";
            body = [ Abort (`Cond fall); If (Op (Eq, Pin sda_od, K 0), [ Goto "Ibi" ], []); Wait ([ (Data cmds, Some "Cmd"); (Fired fall, Some "Ibi") ], None) ] };
          { name = "Cmd";
            body =
              [ Abort (`Port sda_od); Pop (cmds, lo); Pop (cmds, hi); Set (op, Ext (R hi, 0, 2)); Set (target, Ext (R lo, 8, 8)); Set (count, Ext (R lo, 0, 8)) ]
              (* S 7E/W, under arbitration (an IBI or hot-join may win) *)
              @ xfer ~port:sda_od ~pre:`Start [ Xfer (K 0xFC, 8, w) ]
              @ [ If (Ev (Flag sda_od), [ Goto "Lost" ], []) ]
              @ xfer ~port:sda_od ~pre:`At [ Rx (nack, 1) ]
              @ [ If (Op (Eq, R op, K 2), [ Goto "Daa" ], []); Set (addr, Ext (R target, 0, 7)); Set (rw, Ext (R op, 0, 1)) ]
              @ xfer ~port:sda_pp ~pre:`Sr [ Tx (Op (Or, Op (Shl, R addr, K 1), R rw), 8) ]
              @ xfer ~port:sda_od ~pre:`At [ Rx (nack, 1) ]
              @ [ If (R nack, stop () @ [ report s_nack (R target); Goto "Idle" ], []); Set (n, R count); If (R rw, [ Goto "Read" ], [ Goto "Write" ]) ] };
          (* lost: a target's IBI / hot-join address won (read on into w);
             we are its receiver: our ACK *)
          { name = "Lost";
            body =
              [ Abort (`Port sda_od); Set (addr, Ext (R w, 1, 7)); Set (rw, Ext (R w, 0, 1)) ]
              @ xfer ~port:sda_od ~pre:`At [ Tx (K 0, 1) ]
              @ [ report s_ibi_won (K 0); Goto "Ibi_t" ] };
          { name = "Write";
            body =
              [ Pop (wdata, byte_) ]
              @ xfer ~port:sda_pp ~pre:`At [ Tx (odd (R byte_), 9) ]
              @ [ Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 0), [ Goto "Write" ], []) ]
              @ stop () @ [ report s_ok (R count); Goto "Idle" ] };
          { name = "Read";
            body =
              [ Set (last, Op (Eq, R n, K 1)) ] @ read_byte
              @ [ Push (rdata, R byte_); Set (n, Op (Sub, R n, K 1));
                  If (Op (Eq, R tb, K 0), stop () @ [ report s_ended (Op (Sub, R count, R n)); Goto "Idle" ], []);
                  If (R last, stop ~full:false () @ [ report s_ok (R count); Goto "Idle" ], []); Goto "Read" ] };
          { name = "Daa"; body = xfer ~port:sda_pp ~pre:`At [ Tx (odd (K 0x07), 9) ] @ [ Set (da, Ext (R target, 0, 7)); Set (n, R count) ] };
          { name = "Daa_next";
            body =
              xfer ~port:sda_pp ~pre:`Sr [ Tx (K 0xFD, 8) ]
              @ xfer ~port:sda_od ~pre:`At [ Rx (nack, 1) ]
              @ [ If (Op (Or, R nack, Op (Eq, R n, K 0)), stop () @ [ report s_daa_done (R da); Goto "Idle" ], []) ]
              (* every unassigned target drives PID, BCR, DCR open drain (the
                 lowest wins): we only read; then DA + parity, its ACK *)
              @ xfer ~port:sda_od ~pre:`At [ Rx (g.(3), 16); Rx (g.(2), 16); Rx (g.(1), 16); Rx (g.(0), 16) ]
              @ xfer ~port:sda_od ~pre:`At [ Tx (odd (R da), 8); Rx (nack, 1) ]
              @ [ If (R nack, stop () @ [ report s_nack (R da); Goto "Idle" ], []) ]
              @ List.map (fun k -> Push (daa, R g.(k))) [ 0; 1; 2; 3 ]
              @ [ Set (da, Op (Add, R da, K 1)); Set (n, Op (Sub, R n, K 1)); Goto "Daa_next" ] };
          (* START request (SDA low, SCL high): clock its address, ACK it *)
          { name = "Ibi"; body = xfer ~port:sda_od ~pre:`At [ Rx (w, 8); Tx (K 0, 1) ] @ [ Set (addr, Ext (R w, 1, 7)); Set (rw, Ext (R w, 0, 1)) ] };
          { name = "Ibi_t";
            body =
              [ If (Op (Eq, R rw, K 0), stop () @ [ Push (ibis, Op (Shl, R addr, K 9)); Goto "Idle" ], []); Set (last, K 1) ]
              @ read_byte
              @ [ Push (ibis, Op (Or, Op (Or, Op (Shl, R addr, K 9), K 0x100), R byte_)); If (R tb, stop ~full:false () @ [ Goto "Idle" ], []) ]
              @ stop () @ [ Goto "Idle" ] } ]
      in
      [ { tr_name = "serve"; blocks } ])

let all = [ ("i3c_controller", i3c_controller, []) ]
