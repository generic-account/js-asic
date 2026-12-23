(* An engine's channels (isa.ml section 10, Channel): one slot per channel,
   a flop FIFO (fifo.ml) or a frame buffer (channel.ml, its SRAM passed
   in), built at the width and depth the generator gives it; and the three
   ports to them: the core's (core.ml: POP, PUSH, has, has_thr), the bit
   unit's streams (Bit_port.To_chan / Of_chan) and the host's (the FIFO
   and FB regions of the engine's register map, after [Core.Map.size]).

   - WB masks what is written (an engine entry, a host byte) to the
     word's bits; a word keeps its slot's entries (k) and packing.
   - DEPTH: a flop FIFO's room and overflow count DEPTH + 1 words; a
     frame buffer's are its build (channel.ml's depth).
   - DIR and FB are the slot's build (the config's are not read).
   - A word's entry 0 finding no room drops the word, its other entries
     and bytes too, and sets OVF (core PUSH, a reader's stream, a host
     DATA write); a host DATA read with nothing to read, and the bit
     unit's [unf], set UNF.
   - Takes: a POP LAST takes and commits its word; a stream's takes
     commit or rewind on the bit unit's strobes, every channel at once.

   Host map per flop FIFO: DATA (ceil (width / 8) bytes, every one at the
   first: a word's bytes in order, low first), level (1), room (1); per
   frame buffer: channel.ml's 6 bytes. In channel order, FIFOs first. *)
open! Base

(* Our [Fifo], named before [open Hardcaml], whose own [Fifo] would hide it. *)
module Flop_fifo = Fifo

open Hardcaml
open Signal

let mux = Core.mux

type kind =
  | Flop
  | Frame of { entries : int (* SRAM rows *) }

type slot =
  { dir : Channel.direction
  ; kind : kind
  ; width : int
  ; depth : int
  }

module type Config = sig
  val p : Isa.params
  val base : int (* the engine's *)
  val slots : slot list (* one per channel *)
end

let data_bytes s = (s.width + 7) / 8

(* Host offsets (from the engine's base) of each slot's region. *)
let regions (p : Isa.params) slots =
  let start = Core.Map.size p in
  let flops = List.filter_mapi slots ~f:(fun c s -> match s.kind with Flop -> Some (c, data_bytes s + 2) | Frame _ -> None) in
  let frames = List.filter_mapi slots ~f:(fun c s -> match s.kind with Frame _ -> Some (c, 6) | Flop -> None) in
  List.folding_map (flops @ frames) ~init:start ~f:(fun at (c, n) -> at + n, (c, at))
  |> List.sort ~compare:(fun (a, _) (b, _) -> Int.compare a b)
  |> List.map ~f:snd
;;

let size p slots = Core.Map.size p + List.sum (module Int) slots ~f:(fun s -> match s.kind with Flop -> data_bytes s + 2 | Frame _ -> 6)

module Make (C : Config) = struct
  let p = C.p

  module Port = Bit_port.Make (struct
      let p = p
    end)

  let () =
    if List.length C.slots <> p.channels then raise_s [%message "Chan_port: one slot per channel"];
    List.iter C.slots ~f:(fun s ->
      if s.width < 1 || s.width > Bit_port.data_bits then raise_s [%message "Chan_port: width" (s.width : int)];
      if s.depth > p.fifo_words then raise_s [%message "Chan_port: depth" (s.depth : int)])
  ;;

  let chb = Isa.clog2 p.channels
  let count_bits = Isa.depth_bits p + 1
  let at_of = regions p C.slots

  module I = struct
    type 'a t =
      { clock : 'a
      ; clear : 'a
      ; bus : 'a Reg_bus.Master.t [@rtlprefix "bus_"]
      ; ch : 'a [@bits chb] (* the core's *)
      ; j : 'a [@bits 4]
      ; remove : 'a
      ; push : 'a
      ; push_data : 'a [@bits 16]
      ; bit : 'a Port.To_chan.t [@rtlprefix "bit_"]
      }
    [@@deriving hardcaml]
  end

  module O = struct
    type 'a t =
      { bus : 'a Reg_bus.Slave.t [@rtlprefix "bus_"]
      ; count : 'a list [@length p.channels] [@bits count_bits]
      ; entry : 'a [@bits 16]
      ; ovf : 'a [@bits p.channels]
      ; unf : 'a [@bits p.channels]
      ; chan : 'a Port.Of_chan.t [@rtlprefix "chan_"]
      ; words : 'a list [@length p.channels] [@bits 16] (* each slot's cursor word, entry 0 *)
      ; wb : 'a list [@length p.channels] [@bits 8] (* each slot's WB *)
      ; level : 'a list [@length p.channels] [@bits count_bits] (* whole words held (not an open one) *)
      }
    [@@deriving hardcaml]
  end

  let create_with_sram ram (i : _ I.t) =
    let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
    let cspec = Reg_spec.create ~clock:i.clock () in
    let bus = i.bus in
    let at off = bus.addr ==:. C.base + off in
    let core_here c = i.ch ==:. c in
    let bit_here c = i.bit.ch ==:. c in
    let per =
      List.mapi C.slots ~f:(fun c s ->
        let r = List.nth_exn at_of c in
        let tx = match s.dir with From_host -> true | To_host -> false in
        let k = (s.width + 15) / 16 in
        (* WB and DEPTH from the core's channel entry (written while idle) *)
        let cfg_field ~lo width =
          let bytes = List.range (lo / 8) (((lo + width - 1) / 8) + 1) in
          concat_lsb
            (List.map bytes ~f:(fun b ->
               let l = Int.max lo (8 * b) and h = Int.min (lo + width) ((8 * b) + 8) in
               reg cspec ~enable:(bus.write &: at (Core.Map.addr p "channel" ~e:c b)) (select bus.wdata ((h - 1) % 8) (l % 8))))
        in
        let wb = cfg_field ~lo:Core.Map.wb_lo 8 in
        let depth_cfg = cfg_field ~lo:Core.Map.depth_lo (Isa.depth_bits p) in
        let keep lo n = concat_lsb (List.init n ~f:(fun b -> uresize wb 9 >=:. lo + b)) in
        (* the engine's entry, the host's byte *)
        let e_push = (i.push &: core_here c) |: (i.bit.push &: bit_here c) in
        let e_data = mux2 (core_here c &: i.push) i.push_data i.bit.push_data in
        let take = (i.remove &: core_here c) |: (i.bit.take &: bit_here c) in
        let commit = (i.remove &: core_here c) |: i.bit.commit in
        let rewind = i.bit.rewind in
        let data_at = r in
        let host_w = bus.write &: at data_at
        and host_r = bus.read &: at data_at in
        let level_w = num_bits_to_represent s.depth in
        (* the writer's place in its word and whether it drops it: entries
           (to_host) or bytes (from_host) *)
        let wn = if tx then data_bytes s else k in
        let wstrobe = if tx then host_w else e_push in
        let pos = wire (Int.max 1 (num_bits_to_represent (wn - 1))) in
        let drop = wire 1 in
        let wfirst = pos ==:. 0 in
        let wlast = pos ==:. wn - 1 in
        let room_now = wire level_w in
        let accept = wstrobe &: mux2 wfirst (room_now <>:. 0) ~:drop in
        if wn > 1
        then (
          pos <== reg spec ~enable:wstrobe (mux2 wlast (zero (width pos)) (pos +:. 1));
          drop <== reg spec ~enable:(wstrobe &: wfirst) ~:accept)
        else (
          pos <== zero (width pos);
          drop <== gnd);
        let ovf = wstrobe &: wfirst &: ~:accept in
        let open_ = ~:wfirst &: ~:drop in
        (* pos counts the engine's entries (to_host) or the host's bytes *)
        let masked_entry = if tx then e_data else e_data &: mux pos (List.init k ~f:(fun jj -> keep (16 * jj) 16)) in
        let masked_byte =
          if tx then bus.wdata &: mux pos (List.init (data_bytes s) ~f:(fun b -> keep (8 * b) 8)) else bus.wdata
        in
        match s.kind with
        | Flop ->
          let module F =
            Flop_fifo.Make (struct
              let width = s.width
              let depth = s.depth
            end)
          in
          let ew = F.entry_width in
          (* from_host: the host's bytes make entries (2 a entry) *)
          let low = reg spec ~enable:(accept &: ~:(lsb pos)) (sel_bottom masked_byte 8) in
          let f_push, f_data =
            if tx
            then (
              let ends = lsb pos |: wlast in
              accept &: ends, uresize (mux2 (lsb pos) (sel_bottom masked_byte 8 @: low) (uresize masked_byte 16)) ew)
            else accept, sel_bottom masked_entry ew
          in
          (* to_host: the host reads the head word's bytes; the last pops *)
          let hb = wire (Int.max 1 (num_bits_to_represent (data_bytes s - 1))) in
          let av = wire F.level_bits and dout = wire s.width in
          let have = av <>:. 0 in
          let pop_r = if tx then gnd else host_r &: have &: (hb ==:. data_bytes s - 1) in
          if tx || data_bytes s = 1
          then hb <== zero (width hb)
          else hb <== reg spec ~enable:(host_r &: have) (mux2 (hb ==:. data_bytes s - 1) (zero (width hb)) (hb +:. 1));
          let o =
            F.create
              { F.I.clock = i.clock
              ; clear = i.clear
              ; push = f_push
              ; data_in = f_data
              ; take = (if tx then take else pop_r)
              ; commit = (if tx then commit else pop_r)
              ; rewind = (if tx then rewind else gnd)
              }
          in
          av <== o.available;
          dout <== o.data_out;
          (* logical room: DEPTH + 1 words *)
          let dl = uresize depth_cfg (Int.max level_w (Isa.depth_bits p) + 1) +:. 1 in
          let used = uresize o.level (width dl) +: uresize open_ (width dl) in
          let room_l = mux2 (used >=: dl) (zero (width dl)) (dl -: used) in
          let room_l = mux2 (room_l >: uresize o.room (width dl)) (uresize o.room (width dl)) room_l in
          room_now <== sel_bottom room_l level_w;
          let bytes = split_lsb ~exact:false ~part_width:8 (uresize dout (8 * data_bytes s)) in
          let rd off v = mux2 (at off) (uresize v 8) (zero 8) in
          let rdata =
            reduce
              ~f:( |: )
              [ (if tx then zero 8 else mux2 (at data_at &: have) (mux hb bytes) (zero 8))
              ; rd (data_at + data_bytes s) o.level
              ; rd (data_at + data_bytes s + 1) room_now
              ]
          in
          ( (if tx then uresize o.level count_bits else uresize room_now count_bits)
          , dout
          , (if tx then have else gnd)
          , rdata
          , ovf
          , (if tx then gnd else host_r &: ~:have)
          , (wb, uresize o.level count_bits) )
        | Frame { entries } ->
          let module F =
            Channel.Make (struct
              let entries = entries
              let width = s.width
              let depth = s.depth
              let direction = s.dir
              let base = C.base + data_at
            end)
          in
          let o =
            F.create_with_sram
              ram
              { F.I.clock = i.clock
              ; clear = i.clear
              ; bus =
                  { bus with
                    write = bus.write &: ~:(at data_at &: ~:accept)
                  ; wdata = mux2 (at data_at) masked_byte bus.wdata
                  }
              ; take
              ; commit
              ; rewind
              ; push = accept
              ; data_in = sel_bottom masked_entry F.entry_width
              }
          in
          room_now <== uresize o.room level_w;
          ( (if tx then uresize o.level count_bits else uresize o.room count_bits)
          , o.data_out
          , (if tx then o.ready &: (o.available <>:. 0) else gnd)
          , o.bus.rdata
          , ovf
          , (if tx then gnd else host_r &: (o.level ==:. 0))
          , (wb, uresize o.level count_bits) ))
    in
    let get f = List.map per ~f in
    let counts = get (fun (n, _, _, _, _, _, _) -> n) in
    let words = get (fun (_, d, _, _, _, _, _) -> uresize d Bit_port.data_bits) in
    let entry_of w = mux i.j (split_lsb ~exact:false ~part_width:16 w) in
    let host_rdata = List.filter_mapi per ~f:(fun c (_, _, _, rd, _, _, _) ->
      match (List.nth_exn C.slots c).kind with Flop -> Some (reg spec rd) | Frame _ -> Some rd) in
    { O.bus = { rdata = reduce ~f:( |: ) (zero 8 :: host_rdata) }
    ; count = counts
    ; entry = sel_bottom (entry_of (mux i.ch words)) 16
    ; ovf = concat_lsb (get (fun (_, _, _, _, o, _, _) -> o))
    ; unf = concat_lsb (get (fun (_, _, _, _, _, u, _) -> u)) |: i.bit.unf
    ; chan = { avail = concat_lsb (get (fun (_, _, a, _, _, _, _) -> a)); data = mux i.bit.ch words }
    ; words = List.map words ~f:(fun w -> sel_bottom w 16)
    ; wb = get (fun (_, _, _, _, _, _, (w, _)) -> w)
    ; level = get (fun (_, _, _, _, _, _, (_, l)) -> l)
    }
  ;;

  let create i = create_with_sram Sram.model i
end
