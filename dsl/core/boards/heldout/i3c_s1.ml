(* Held-out set 1: MIPI I3C Basic SDR controller (private write / read,
   ENTDAA, IBI; docs/studies/heldout-1-src/i3c.ml, its notes) in the core.
   Host names, as the old ones: FIFOs cmds (18 bits: 2 words, low first:
   op 17:16, addr 15:8, count 7:0), wdata, rdata, status, ibis, daa (64
   bits: 4 words, low first), pins scl sda_od sda_pp (the two SDA pins
   tied on the board, the old's), transaction serve.

   How the old behaviour maps (no new statement or field):
   - three ports on one grid ([cell] cycles, half an SCL period: 8 =
     3.75 MHz SCL): SCL a plain NRZ line whose words are its levels (low,
     high, ...: 8 SCL periods a 16-cell word), idle High (the bus free);
     sda_od (open drain) and sda_pp (push-pull) idle Released, one bit an
     SCL period (Rate (cell + 2) (cell - 2): the change 1 cycle after
     SCL's fall, the read 2 cycles after its rise), MSB first;
   - from START to STOP SCL is ONE queued stream (only its first item At,
     on the idle port): a transfer (one SDA port's bits) is SCL words then
     a pause, a Low segment of [pause] cycles (I3C SCL may stretch low),
     the next transfer's SCL queued behind it; t is the stream's time, so
     each transfer's first SDA word is At on its idle port (every SDA
     word is [last]: the port idles after each transfer). The old G-ODPP
     workaround stays (two pins tied, each od / pp switch a transfer
     boundary), at no cost but a pause;
   - START, Sr and STOP are sda_od segments At times inside SCL's levels
     (SDA low with SCL high; t_CAS 3 cycles > 38.4 ns; the release a 1-bit
     word "1", so the port idles): the old's G-REST (a clock resting at
     its idle level: here SCL's idle is High, its pauses are segments)
     and G-DRIVE-IN-LAST-BIT (the read abort's Sr inside the T bit's high
     phase: an At there, the transfer ending in the STOP; [last] is known
     before; with T = 0 the target holds SDA low there too, so the
     waveform is the old's either way) are gone;
   - arbitration on the 7E header: check Arb on sda_od; a loss reads on
     (the IBI's address), we drive its ACK, as the old's by_receiver;
   - wdata empty when a byte is due: the pause is extended (a Low
     segment more) until the host pushes (the old: SCL held low).
   Rules found (Port_spec at_seg): an At written while the port is busy
   is flagged late (the RTL's fault), and a port holding a len-0 Seg is
   busy; an AT is a delay segment holding the level it sees as it is
   written. Hence no len-0 segments here and the one-stream SCL.
   For the schedule check (checked at 4 slots): the stream's time t is
   made exact by a wait to it after each stamp (a stamp is a window:
   deadlines timed from it after waits on port events were met late); a
   flag tested in two Ifs is not followed from one to the other, so the
   last read byte is one If around its whole path.
   Rate: SCL 3.75 MHz (30 % of 12.5 MHz; slower is allowed). The old's
   G-READBACK (OD high >= 3 cycles) is moot at this rate.
   e2e: the reference is open loop (the old run's SDA levels, timed for
   the old 12 MHz controller): the RTL and it read different garbage and
   branch apart (0 RTL faults); the bench's closed loop is Core_interp's. *)
open Jscore
open Core
open Lib

let cell = match Sys.getenv_opt "I3C_CELL" with Some s -> int_of_string s | None -> 8

(* the thread's time between transfers (SCL low), the cycle in it after
   which the SDA ports are idle (their last word ends a cycle after the
   pause starts; the AT's rule), a stamp to the first At from the bus
   free, t_CAS (> 38.4 ns), the bus free (t_BUF) *)
let pause = 384 and settle = 192 and margin = 128 and t_cas = 3 and t_buf = 78

(* status codes *)
let s_ok = 0 and s_nack = 1 and s_ibi_won = 2 and s_ended = 3 and s_daa_done = 4

(* an SDA item of a transfer: sent, sent and read back (into a reg: arbitration on od), or read *)
type it = Tx of expr * int | Xfer of expr * int * reg | Rx of reg * int

let word ?(check = `No) ~drive ~read ~last v n = Word { v; n = K n; drive; read; check; rep = false; last; raw = false; alt = false }
let seg level len = Seg { level; len = K len }
let one = word ~drive:true ~read:false ~last:true (K 1) 1

type ports = { scl : pin; od : pin; t : reg; t2 : reg }

(* in a pause ending at t: wait until the SDA ports are idle *)
let idle_sda p = [ Set (p.t2, Op (Sub, R p.t, K (pause - settle))); Wait ([], Some (At_t p.t2, None)) ]

(* [transfer ~pre ~tail items] on [port] (cycles from t, the stream's
   time at entry): [pre] `Start (from the bus free: sda_od low at 0, SCL
   At t_CAS: T), `Ibi (from the bus free, SDA held low by a target: SCL At
   0: T), `Cont (SCL queued at 0: T), `Sr (SCL high 2 cells from 0,
   sda_od low a cell in, released at T + 1, T = 2 cells); the items' bits
   one SCL period each from T, the SDA words At T + 1 and queued; [tail]
   `Pause (SCL low [pause] cycles, t := its end) or `Stop (SCL low 2 cells,
   then high; sda_od low from the last bit's high phase, released a cell
   after SCL's rise; the bus free; t past it). Puts are in the order the
   ports take them (when the item before starts), gets at their item's
   end. *)
let transfer p ~port ~pre ~tail items =
  let c = cell and t = p.t and t2 = p.t2 in
  let n_of = function Tx (_, n) | Xfer (_, n, _) | Rx (_, n) -> n in
  let total = List.fold_left (fun s i -> s + n_of i) 0 items in
  let tt = match pre with `Start -> t_cas | `Sr -> 2 * c | `Ibi | `Cont -> 0 in
  let e = tt + (2 * c * total) in
  let rec groups s = if s <= 0 then [] else min 8 s :: groups (s - 8) in
  let scl_word k = word ~drive:true ~read:false ~last:false (K (0x5555 land ((1 lsl (2 * k)) - 1))) (2 * k) in
  let scl_items =
    (match pre with `Sr -> [ (0, word ~drive:true ~read:false ~last:false (K 3) 2) ] | _ -> [])
    @ List.mapi (fun j k -> (tt + (16 * c * j), scl_word k)) (groups total)
    @ match tail with `Pause -> [ (e, seg `Low pause) ] | `Stop -> [ (e, seg `Low (2 * c)); (e + (2 * c), word ~drive:true ~read:false ~last:true (K 1) 1) ]
  in
  let nitems = List.length items in
  let _, sda_items =
    List.fold_left
      (fun (cum, acc) i ->
        let last = List.length acc = nitems - 1 in
        let w =
          match i with
          | Tx (v, n) -> word ~drive:true ~read:false ~last v n
          | Xfer (v, n, _) -> word ~check:(if port == p.od then `Arb else `No) ~drive:true ~read:true ~last v n
          | Rx (_, n) -> word ~drive:false ~read:true ~last (K 0) n
        in
        (cum + n_of i, acc @ [ (tt + 1 + (2 * c * cum), tt + 1 + (2 * c * (cum + n_of i)), i, w) ]))
      (0, []) items
  in
  let at d = [ Set (t2, Op (Add, R t, K d)) ] in
  let sda0 = match sda_items with (_, _, _, w) :: _ -> w | [] -> invalid_arg "I3c_s1.transfer: no items" in
  let scl0 = snd (List.hd scl_items) in
  (* the At puts first (on idle ports), then the queued firsts: a put
     behind an AT's delay waits for its end *)
  let init =
    match pre with
    | `Start -> [ Put (p.od, seg `Low (t_cas + 1), Some t) ] @ at t_cas @ [ Put (p.scl, scl0, Some t2); Put (p.od, sda0, None) ]
    | `Ibi -> [ Put (p.scl, scl0, Some t) ] @ at 1 @ [ Put (port, sda0, Some t2) ]
    | `Cont -> idle_sda p @ at 1 @ [ Put (port, sda0, Some t2); Put (p.scl, scl0, None) ]
    | `Sr -> idle_sda p @ at c @ [ Put (p.od, seg `Low (c + 1), Some t2) ] @ at (tt + 1) @ [ Put (port, sda0, Some t2); Put (p.scl, scl0, None) ]
  in
  (* the STOP's sda_od: low from the last bit's high phase (after its
     read), released a cell after SCL's rise *)
  let init =
    match tail with `Stop -> init @ at (e - (c / 2)) @ [ Put (p.od, seg `Low ((3 * c) + (c / 2)), Some t2) ] | `Pause -> init
  in
  let rest l pn = List.filteri (fun k _ -> k >= 1) (List.mapi (fun k (s, w) -> (k, s, w)) l) |> List.map (fun (k, _, w) -> (2 * fst (List.nth l (k - 1)), [ Put (pn, w, None) ])) in
  let puts = rest scl_items p.scl @ rest (List.map (fun (s, _, _, w) -> (s, w)) sda_items) port in
  (* sda_od's releases: the Sr's (queued behind its low, put as that
     starts: after SCL's next word), the STOP's *)
  let od_rel =
    (match pre with `Sr -> [ (2 * c, [ Put (p.od, one, None) ]) ] | _ -> [])
    @ match tail with `Stop -> [ (2 * (e - (c / 2)), [ Put (p.od, one, None) ]) ] | `Pause -> []
  in
  let gets = List.filter_map (fun (_, e, i, _) -> match i with Rx (r, n) | Xfer (_, n, r) -> Some ((2 * e) + 1, [ Get (port, r, n) ]) | Tx _ -> None) sda_items in
  let stream = List.stable_sort (fun (a, _) (b, _) -> compare a b) (puts @ od_rel @ gets) |> List.concat_map snd in
  init @ stream
  @ match tail with
    | `Pause -> [ Set (t, Op (Add, R t, K (e + pause))) ]
    | `Stop -> [ Set (t, Op (Add, R t, K (e + (3 * c) + t_buf))); Wait ([], Some (At_t t, None)) ]

(* P after a pause (t its end): sda_od low a cell before SCL's rise at t,
   released a cell after; the bus free *)
let stop p =
  let c = cell in
  idle_sda p @ [ Set (p.t2, Op (Sub, R p.t, K c)); Put (p.od, seg `Low (2 * c), Some p.t2); Put (p.scl, one, None); Put (p.od, one, None);
    Set (p.t, Op (Add, R p.t, K (c + t_buf))); Wait ([], Some (At_t p.t, None)) ]

let i3c_controller () =
  let scl = pin "scl" and sda_od = pin "sda_od" and sda_pp = pin "sda_pp" in
  proc "i3c_controller" [ (scl, `Out); (sda_od, `Od); (sda_pp, `Io) ] (fun () ->
      let cmds = chan ~to_host:false "cmds" and wdata = chan ~to_host:false "wdata" in
      let rdata = chan ~to_host:true "rdata" and status = chan ~to_host:true "status" and ibis = chan ~to_host:true "ibis" and daa = chan ~to_host:true "daa" in
      let lo = var "lo" 16 and hi = var "hi" 16 and op = var "op" 2 and target = var "target" 8 and count = var "count" 8 and n = var "n" 8 in
      let addr = var "addr" 7 and rw = var "rw" 1 and t = var "t" 16 and t2 = var "t2" 16 and w = var "w" 16 and byte_ = var "byte_" 8 and tb = var "tb" 1 in
      let nack = var "nack" 1 and da = var "da" 7 in
      let g = Array.init 4 (fun k -> var (Printf.sprintf "g%d" k) 16) in
      let p = { scl; od = sda_od; t; t2 } in
      let fall = falls sda_od in
      let c = cell in
      let bit_rate = rate (K (c + 2)) (K (c - 2)) in
      let scl_c = coder ~idle:High ~msb:true (rate (K 1) (K (c - 1))) in
      let od_c = coder ~od:true ~idle:Released ~msb:true bit_rate and pp_c = coder ~idle:Released ~msb:true bit_rate in
      let xfer ?(tail = `Pause) ~port ~pre items = transfer p ~port ~pre ~tail items in
      (* the stream's time from a stamp: a wait to it first makes it exact
         for the schedule check (a stamp is a window; the deadlines
         timed from it after waits on port events would be met late) *)
      let from_free = [ Stamp t; Set (t, Op (Add, R t, K 64)); Wait ([], Some (At_t t, None)) ] in
      let odd v = Op (Or, Op (Shl, v, K 1), Op (Xor, Par v, K 1)) (* v, then its odd parity bit *) in
      let report code v = Push (status, Op (Or, K (code lsl 13), v)) in
      let stop = stop p in
      (* a read byte and its T bit (the target: 1 more); [tail] `Stop: we
         end it (Sr in the T bit's high phase, then P) *)
      let read_byte tail = xfer ~tail ~port:sda_pp ~pre:`Cont [ Rx (byte_, 8); Rx (tb, 1) ] in
      let blocks =
        [ { name = "init"; body = [ Config (scl, scl_c); Config (sda_od, od_c); Config (sda_pp, pp_c) ] @ from_free };
          (* t: the bus free since (exact: a command already queued starts
             from it; one that comes later from a stamp) *)
          { name = "Idle";
            body =
              [ Abort (`Cond fall); If (Op (Eq, Pin sda_od, K 0), [ Goto "Ibi" ], []); If (Ev (Data cmds), [ Goto "Cmd" ], []);
                Wait ([ (Data cmds, Some "Cmd_late"); (Fired fall, Some "Ibi") ], None) ] };
          { name = "Cmd_late"; body = from_free };
          { name = "Cmd";
            body =
              [ Pop (cmds, lo); Pop (cmds, hi); Set (op, Ext (R hi, 0, 2)); Set (target, Ext (R lo, 8, 8)); Set (count, Ext (R lo, 0, 8)) ]
              (* S 7E/W, under arbitration (an IBI or hot-join may win) *)
              @ [ Set (t, Op (Add, R t, K margin)) ]
              @ xfer ~port:sda_od ~pre:`Start [ Xfer (K 0xFC, 8, w) ]
              @ [ If (Ev (Flag sda_od), [ Goto "Lost" ], []) ]
              @ xfer ~port:sda_od ~pre:`Cont [ Rx (nack, 1) ]
              @ [ If (Op (Eq, R op, K 2), [ Goto "Daa" ], []); Set (addr, Ext (R target, 0, 7)); Set (rw, Ext (R op, 0, 1)) ]
              @ xfer ~port:sda_pp ~pre:`Sr [ Tx (Op (Or, Op (Shl, R addr, K 1), R rw), 8) ]
              @ xfer ~port:sda_od ~pre:`Cont [ Rx (nack, 1) ]
              @ [ If (R nack, stop @ [ report s_nack (R target); Goto "Idle" ], []); Set (n, R count); If (R rw, [ Goto "Read" ], [ Goto "Write" ]) ] };
          (* lost: a target's IBI / hot-join address won (read on into w:
             the word repeats as a read; dropped); we are its receiver: our ACK *)
          { name = "Lost";
            body = [ Abort (`Port sda_od); Set (addr, Ext (R w, 1, 7)); Set (rw, Ext (R w, 0, 1)) ] @ xfer ~port:sda_od ~pre:`Cont [ Tx (K 0, 1) ] @ [ report s_ibi_won (K 0); Goto "Ibi_t" ] };
          (* no byte from the host yet: SCL held low a pause more *)
          { name = "Write"; body = [ If (Ev (Data wdata), [], [ Put (scl, seg `Low pause, None); Set (t, Op (Add, R t, K pause)); Goto "Write" ]) ] };
          { name = "Write_byte";
            body =
              [ Pop (wdata, byte_) ]
              @ xfer ~port:sda_pp ~pre:`Cont [ Tx (odd (R byte_), 9) ]
              @ [ Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 0), [ Goto "Write" ], []) ]
              @ stop @ [ report s_ok (R count); Goto "Idle" ] };
          (* one If on the last byte (the schedule check does not follow a
             flag's value from one If to another) *)
          { name = "Read";
            body =
              [ If (Op (Eq, R n, K 1),
                  read_byte `Stop @ [ Push (rdata, R byte_); If (Op (Eq, R tb, K 0), [ report s_ended (R count) ], [ report s_ok (R count) ]); Goto "Idle" ],
                  read_byte `Pause
                  @ [ Push (rdata, R byte_); Set (n, Op (Sub, R n, K 1)); If (Op (Eq, R tb, K 0), stop @ [ report s_ended (Op (Sub, R count, R n)); Goto "Idle" ], []); Goto "Read" ]) ] };
          { name = "Daa"; body = xfer ~port:sda_pp ~pre:`Cont [ Tx (odd (K 0x07), 9) ] @ [ Set (da, Ext (R target, 0, 7)); Set (n, R count) ] };
          { name = "Daa_next";
            body =
              xfer ~port:sda_pp ~pre:`Sr [ Tx (K 0xFD, 8) ]
              @ xfer ~port:sda_od ~pre:`Cont [ Rx (nack, 1) ]
              @ [ If (Op (Or, R nack, Op (Eq, R n, K 0)), stop @ [ report s_daa_done (R da); Goto "Idle" ], []) ]
              (* every unassigned target drives PID, BCR, DCR open drain (the
                 lowest wins): we only read; then DA + parity, its ACK *)
              @ xfer ~port:sda_od ~pre:`Cont [ Rx (g.(3), 16); Rx (g.(2), 16); Rx (g.(1), 16); Rx (g.(0), 16) ]
              @ xfer ~port:sda_od ~pre:`Cont [ Tx (odd (R da), 8); Rx (nack, 1) ]
              @ [ If (R nack, stop @ [ report s_nack (R da); Goto "Idle" ], []) ]
              @ List.map (fun k -> Push (daa, R g.(k))) [ 0; 1; 2; 3 ]
              @ [ Set (da, Op (Add, R da, K 1)); Set (n, Op (Sub, R n, K 1)); Goto "Daa_next" ] };
          (* START request (SDA low, SCL high): clock its address, ACK it *)
          { name = "Ibi"; body = from_free @ [ Set (t, Op (Add, R t, K margin)) ] @ xfer ~port:sda_od ~pre:`Ibi [ Rx (w, 8); Tx (K 0, 1) ] @ [ Set (addr, Ext (R w, 1, 7)); Set (rw, Ext (R w, 0, 1)) ] };
          { name = "Ibi_t";
            body =
              [ If (Op (Eq, R rw, K 0), stop @ [ Push (ibis, Op (Shl, R addr, K 9)); Goto "Idle" ], []) ]
              @ read_byte `Stop
              @ [ Push (ibis, Op (Or, Op (Or, Op (Shl, R addr, K 9), K 0x100), R byte_)); Goto "Idle" ] } ]
      in
      [ { tr_name = "serve"; blocks } ])

let all = [ ("i3c_controller", i3c_controller, []) ]
