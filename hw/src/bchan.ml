(* Channels of the barrel chip: 8 FIFOs, each a ring buffer in the data
   SRAM (words of 16 bits), with hardware pointers. Either side may push or
   pop any channel: the threads (one op per cycle, from the barrel's X
   stage) and the host (bchip.ml's data windows).

   Per channel: base (10 bits) and size (0..2047 words; 0 = off: never
   data, never room), head, tail and a full bit (count is derived:
   tail - head mod size, or size when full). Word j of the ring is SRAM word
   base + j (mod 1024), so a size above 1024 overlaps itself (the pointers
   stay consistent; the data does not). Writing base or size, or the reset register,
   empties the channel, so the pointers are always consistent:
     head < size, tail < size (0 when size = 0), count <= size,
     tail = head + count (mod size)            (bchan_props.ml proves it)

   One push and one pop per channel per cycle. If both sides push (or both
   pop) one channel in the same cycle, the host's op is taken and the
   thread's is refused ([t_ok] low: its instruction blocks and retries).
   A push is taken if count < size, a pop if count > 0 (before this
   cycle's ops: a push into a full channel is refused even when a pop
   frees a word in the same cycle).

   Ops take effect at the clock edge; [t_addr] / [h_addr] are the SRAM
   words of this cycle's op (push: base + tail, pop: base + head) and
   h_addr is base + head when the host is not pushing (its preview of the
   head word).

   Host registers at [base_addr] + 8 * ch (reg bus):
     +0 / +1  base low / high (bits 9:8)    +2 / +3  size low / high (bits 10:8)
     +4 / +5  count low / high (read only)  +6       write: empty the channel

   Package tokens (hw/pkg/pkg.ml; Bisa version 6, bisa.ml section 3; none
   in the default package, whose logic is the above alone):
   - bytes (every channel): size high bit 7 is the channel's bytes bit
     (read back there). A bytes channel's head, tail and count count bytes
     (12 bits), its capacity is cap = 2 * size, and byte j is in SRAM word
     base + j / 2 (mod 1024), lane j mod 2 (0 the low byte). [t_bytes]
     [t_lane] / [h_lane] give the op's lane, [bytes_v] [lane_v] each
     channel's bit and head lane (the host window's read); the data path
     (lane select, bit mask) is bchip's, by Bisa_sem's ring_* functions.
     Without bytes, cap = size and the pointers are words.
   - cursor (channels 0 and 1): a take cursor rd, a take bit and a moved
     bit (something is taken). [t_cur] is the thread's CHK sub-op
     (Bisa.chk_sub_code; 0 none) on [t_ch], in the cycle it issues:
       MARK    take := 1, rd := head, moved := 0
       COMMIT  if take: head := rd (full := 0 if moved); take := 0
       REWIND  take := 0, rd := head, moved := 0
     In take mode a thread pop reads base + rd and moves rd (moved := 1),
     not head; the thread's has data ([has_data]) is rd <> tail, or full
     and nothing taken; room still counts from head. A host pop of the
     channel is refused while take is set or in MARK's cycle. An emptying
     write clears take. So, with k the words taken (rd = head + k mod
     cap): k <= count, moved = (k > 0), has_data = count > k
     (bchan_props.ml 5).
   - thresh (channels 2 and 3): a room threshold thr (12 bits; host
     Hostmap.chan_thr_base + 2j, low byte then bits 11:8, write only; reset
     0) and its flag [thr] j = count < thr (Bisa.src_thr j, cond source
     40 + j). The image builder writes thr = depth - words + 1 entries,
     so the flag is "room >= words". *)
open! Base
open Hardcaml
open Signal

let channels = 8
let base_addr = Hostmap.chan_base
let pkg = Chip_pkg.Pkg.current
let bytes = Chip_pkg.Pkg.has pkg "bytes"
let cursor = Chip_pkg.Pkg.has pkg "cursor"
let thresh = Chip_pkg.Pkg.has pkg "thresh"
let has_cursor c = cursor && c < Bisa.cursor_channels
let has_thr c = thresh && c >= Bisa.thr_first && c < Bisa.thr_first + Bisa.thr_channels

(* pointer bits: words (size < 2048), or bytes (cap < 4096) *)
let pw = if bytes then 12 else 11

module I = struct
  type 'a t =
    { clock : 'a
    ; reset : 'a
    ; bus : 'a Reg_bus.Master.t [@rtlprefix "bus_"]
    ; t_push : 'a
    ; t_pop : 'a
    ; t_ch : 'a [@bits 3]
    ; t_cur : 'a [@bits 2] (* the thread's CHK sub-op on t_ch (cursor) *)
    ; h_push : 'a
    ; h_pop : 'a
    ; h_ch : 'a [@bits 3]
    }
  [@@deriving hardcaml]
end

module O = struct
  type 'a t =
    { has_data : 'a [@bits 8] (* the thread's view (cursor: after rd in take mode) *)
    ; has_room : 'a [@bits 8]
    ; t_ok : 'a (* the thread's push / pop is taken *)
    ; t_addr : 'a [@bits 10]
    ; h_ok : 'a
    ; h_addr : 'a [@bits 10]
    ; rdata : 'a [@bits 8] (* config / count read back, registered *)
    ; thr : 'a [@bits 2] (* thresh: count < thr of channels 2, 3 *)
    ; t_bytes : 'a (* bytes: t_ch is a bytes channel *)
    ; t_lane : 'a (* ... and the thread op's byte lane *)
    ; h_lane : 'a (* the host op's byte lane (h_ch; 0 on a word channel) *)
    ; bytes_v : 'a [@bits 8] (* each channel's bytes bit *)
    ; lane_v : 'a [@bits 8] (* each channel's head lane (0 on a word channel) *)
    }
  [@@deriving hardcaml]
end

(* the state, for the proofs *)
type monitor =
  { head : Signal.t list
  ; tail : Signal.t list
  ; count : Signal.t list (* derived: head, tail, full *)
  ; full : Signal.t list
  ; size : Signal.t list
  ; base : Signal.t list
  ; rdata_hi : Signal.t
      (* hsnap (bchip.ml): at the read address of count low (+4), count's
         high byte, registered as [rdata]; otherwise 0 (base and size are
         the host's own, never torn) *)
  ; cap : Signal.t list (* size, or 2 * size on a bytes channel (pw bits) *)
  ; bm : Signal.t list (* the bytes bit (gnd without the token) *)
  ; rd : Signal.t list (* the take cursor (= head without one) *)
  ; take : Signal.t list
  ; moved : Signal.t list
  ; thr_reg : Signal.t list (* the thresholds of channels 2, 3 (zero without) *)
  }

(* [no_push_conflict] (bchip, 1P with yield): a thread push is not
   refused for a host push of the same channel in the same cycle. There a
   host push goes only in a cycle with no thread op going (data1p's
   service), and a thread push whose channel has room goes, so the two never
   meet (a full channel refuses both); the term would close a loop t_ok ->
   the thread's request -> service -> h_push -> t_ok. *)
let create_with_monitor ?(no_push_conflict = false) (i : _ I.t) =
  let spec = Reg_spec.create ~clock:i.clock ~reset:i.reset () in
  let r ?enable d = reg spec ?enable d in
  let b = i.bus in
  let in_range = (b.addr >=:. base_addr) &: (b.addr <:. base_addr + (Hostmap.chan_stride * channels)) in
  let reg_ch = select b.addr 5 3
  and reg_k = select b.addr 2 0 in
  let wr k c = b.write &: in_range &: (reg_k ==:. k) &: (reg_ch ==:. c) in
  let chans =
    List.init channels ~f:(fun c ->
      let base = wire 10
      and size = wire 11 in
      base <== r (mux2 (wr 0 c) (select base 9 8 @: b.wdata) (mux2 (wr 1 c) (sel_bottom b.wdata 2 @: select base 7 0) base));
      size
      <== r (mux2 (wr 2 c) (select size 10 8 @: b.wdata) (mux2 (wr 3 c) (sel_bottom b.wdata 3 @: select size 7 0) size));
      let bm =
        if bytes
        then (
          let x = wire 1 in
          x <== r (mux2 (wr 3 c) (bit b.wdata 7) x);
          x)
        else gnd
      in
      let empty_it = wr 0 c |: wr 1 c |: wr 2 c |: wr 3 c |: wr 6 c in
      c, base, size, bm, empty_it)
  in
  let head = List.init channels ~f:(fun _ -> wire pw)
  and tail = List.init channels ~f:(fun _ -> wire pw)
  and full = List.init channels ~f:(fun _ -> wire 1) in
  let sizes = List.map chans ~f:(fun (_, _, s, _, _) -> s) in
  let bases = List.map chans ~f:(fun (_, b, _, _, _) -> b) in
  let bms = List.map chans ~f:(fun (_, _, _, m, _) -> m) in
  let caps = List.map2_exn sizes bms ~f:(fun s m -> if bytes then mux2 m (s @: gnd) (uresize s pw) else s) in
  (* the cursor's state (channels without one: rd = head, never taken) *)
  let curs =
    List.init channels ~f:(fun c ->
      if has_cursor c then wire pw, wire 1, wire 1 else List.nth_exn head c, gnd, gnd)
  in
  let rds = List.map curs ~f:(fun (x, _, _) -> x)
  and takes = List.map curs ~f:(fun (_, t, _) -> t)
  and moveds = List.map curs ~f:(fun (_, _, m) -> m) in
  (* occupancy: head = tail is empty or, with [full], cap words / bytes *)
  let count_of hd tl f cap =
    mux2 f cap (mux2 (tl >=: hd) (tl -: hd) (tl +: cap -: hd))
  in
  let has_data_b = List.map3_exn head tail full ~f:(fun hd tl f -> f |: (hd <>: tl)) in
  let has_data =
    List.init channels ~f:(fun c ->
      let hd = List.nth_exn has_data_b c in
      if has_cursor c
      then
        mux2 (List.nth_exn takes c)
          ((List.nth_exn rds c <>: List.nth_exn tail c) |: (List.nth_exn full c &: ~:(List.nth_exn moveds c)))
          hd
      else hd)
  in
  let has_room = List.map2_exn full sizes ~f:(fun f s -> ~:f &: (s <>:. 0)) in
  let pick l ch = mux ch l in
  let t_me c = i.t_ch ==:. c in
  let cur_is k c = (i.t_cur ==:. Bisa.chk_sub_code k) &: t_me c in
  (* a host pop is refused on a channel in take mode or in MARK's cycle *)
  let h_data =
    List.init channels ~f:(fun c ->
      let hd = List.nth_exn has_data_b c in
      if has_cursor c then hd &: ~:(List.nth_exn takes c) &: ~:(cur_is Bisa.Mark c) else hd)
  in
  let h_ok =
    (i.h_push &: pick has_room i.h_ch) |: (i.h_pop &: pick h_data i.h_ch)
  in
  let same = i.h_ch ==: i.t_ch in
  let conflict =
    if no_push_conflict
    then same &: i.t_pop &: i.h_pop
    else same &: ((i.t_push &: i.h_push) |: (i.t_pop &: i.h_pop))
  in
  let t_ok =
    ~:conflict &: ((i.t_push &: pick has_room i.t_ch) |: (i.t_pop &: pick has_data i.t_ch))
  in
  let wrap10 x = sel_bottom x 10 in
  let word m p = if bytes then mux2 m (srl p 1) p else p in
  (* one increment per side: the pointer its op moves, and whether a push
     meets the head (the channel becomes full) *)
  let side ch push ~thread =
    let cap = pick caps ch in
    let pop_ptr = if thread && cursor then mux2 (pick takes ch) (pick rds ch) (pick head ch) else pick head ch in
    let p = mux2 push (pick tail ch) pop_ptr in
    let p1 = p +:. 1 in
    let next = mux2 (p1 ==: cap) (zero pw) p1 in
    p, next, next ==: pick head ch
  in
  let t_p, t_next, t_meet = side i.t_ch i.t_push ~thread:true
  and h_p, h_next, h_meet = side i.h_ch i.h_push ~thread:false in
  List.iteri chans ~f:(fun c (_, _, _, _, empty_it) ->
    let me ch = ch ==:. c in
    let t_push = t_ok &: i.t_push &: me i.t_ch
    and t_pop = t_ok &: i.t_pop &: me i.t_ch
    and h_push = h_ok &: i.h_push &: me i.h_ch
    and h_pop = h_ok &: i.h_pop &: me i.h_ch in
    let hd = List.nth_exn head c
    and tl = List.nth_exn tail c
    and f = List.nth_exn full c in
    let push = t_push |: h_push in
    tl <== r (mux2 empty_it (zero pw) (mux2 t_push t_next (mux2 h_push h_next tl)));
    if has_cursor c
    then (
      let rd = List.nth_exn rds c
      and tk = List.nth_exn takes c
      and mv = List.nth_exn moveds c in
      let mark = cur_is Bisa.Mark c
      and commit = cur_is Bisa.Commit c &: tk
      and rewind = cur_is Bisa.Rewind c in
      let t_take = t_pop &: tk in
      let t_pop = t_pop &: ~:tk in
      (* a commit of k > 0 taken removes them: a pop of k *)
      let pop = t_pop |: h_pop |: (commit &: mv) in
      hd <== r (mux2 empty_it (zero pw) (mux2 t_pop t_next (mux2 h_pop h_next (mux2 commit rd hd))));
      f <== r (~:empty_it &: mux2 (push &: ~:pop) (mux2 t_push t_meet h_meet) (f &: ~:pop));
      rd <== r (mux2 empty_it (zero pw) (mux2 (mark |: rewind) hd (mux2 t_take t_next rd)));
      tk <== r (~:empty_it &: (mark |: (tk &: ~:commit &: ~:rewind)));
      mv <== r (~:empty_it &: ~:mark &: ~:commit &: ~:rewind &: (mv |: t_take)))
    else (
      let pop = t_pop |: h_pop in
      hd <== r (mux2 empty_it (zero pw) (mux2 t_pop t_next (mux2 h_pop h_next hd)));
      (* full after a lone push that meets the head; a pop empties a word *)
      f <== r (~:empty_it &: mux2 (push &: ~:pop) (mux2 t_push t_meet h_meet) (f &: ~:pop))));
  let count = List.init channels ~f:(fun c ->
    count_of (List.nth_exn head c) (List.nth_exn tail c) (List.nth_exn full c) (List.nth_exn caps c))
  in
  (* the thresholds *)
  let thr_regs =
    List.init Bisa.thr_channels ~f:(fun j ->
      let c = Bisa.thr_first + j in
      if has_thr c
      then (
        let a = Hostmap.chan_thr_base + (2 * j) in
        let t = wire pw in
        t
        <== r
              (mux2 (b.write &: (b.addr ==:. a)) (select t (pw - 1) 8 @: b.wdata)
                 (mux2 (b.write &: (b.addr ==:. a + 1)) (sel_bottom b.wdata (pw - 8) @: select t 7 0) t));
        t)
      else zero pw)
  in
  let thr =
    concat_lsb
      (List.mapi thr_regs ~f:(fun j t ->
         let c = Bisa.thr_first + j in
         if has_thr c then List.nth_exn count c <: t else gnd))
  in
  let addr ch p = pick bases ch +: wrap10 (word (pick bms ch) p) in
  let level = count_of (pick head reg_ch) (pick tail reg_ch) (pick full reg_ch) (pick caps reg_ch) in
  let rd_sel =
    mux
      reg_k
      [ select (pick bases reg_ch) 7 0
      ; uresize (select (pick bases reg_ch) 9 8) 8
      ; select (pick sizes reg_ch) 7 0
      ; (if bytes then pick bms reg_ch @: zero 4 @: select (pick sizes reg_ch) 10 8
         else uresize (select (pick sizes reg_ch) 10 8) 8)
      ; select level 7 0
      ; uresize (select level (pw - 1) 8) 8
      ; zero 8
      ]
  in
  let lane m p = if bytes then m &: lsb p else gnd in
  let o : _ O.t =
    { has_data = concat_lsb has_data
    ; has_room = concat_lsb has_room
    ; t_ok
    ; t_addr = addr i.t_ch t_p
    ; h_ok
    ; h_addr = addr i.h_ch h_p
    ; rdata = r (mux2 in_range rd_sel (zero 8))
    ; thr
    ; t_bytes = pick bms i.t_ch
    ; t_lane = lane (pick bms i.t_ch) t_p
    ; h_lane = lane (pick bms i.h_ch) h_p
    ; bytes_v = concat_lsb bms
    ; lane_v = concat_lsb (List.map2_exn bms head ~f:lane)
    }
  in
  let rdata_hi = uresize (r (mux2 (in_range &: (reg_k ==:. 4)) (select level 10 8) (zero 3))) 8 in
  ( o
  , { head; tail; count; full; size = sizes; base = bases; rdata_hi; cap = caps; bm = bms; rd = rds; take = takes; moved = moveds
    ; thr_reg = thr_regs
    } )
;;

let create ?no_push_conflict i = fst (create_with_monitor ?no_push_conflict i)
