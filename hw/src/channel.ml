(* One directional frame buffer. Width is fixed at elaboration: 8 (two
   words per row, low byte first) or 16 (one row, low byte first on bus).
   base+0 DATA, +1/+2 level, +3/+4 room (little endian, whole words),
   +5 status: bit 0 safe to transfer, 1 overflow, 2 underrun, 3 high byte next.
   Write ones to clear the error bits. Poll ready before DATA. A rejected
   strobe sets the corresponding error without advancing. Status ready stays
   asserted until a transfer. DATA previews zero when unavailable.

   data_out shows the next unread word before the edge, zero on exhaustion.
   A read advances before commit; rewind wins over both. Level includes
   speculative reads, available excludes them. Full/empty tests use the
   pre-edge state, even on simultaneous removal/insertion.

   From_host: one queued write (always tail-1). A change of cursor fetches
   from RAM unless forwarded. Fetch beats draining the queue. A continuous
   sequential read delays a queued write by at most capacity-1 fetches;
   arbitrary repeated read/rewind can starve the host indefinitely.
   To_host: a push always wins. A missing head is fetched on the first
   non-push cycle (at most room successful pushes, then one fetch cycle;
   filling an empty queue forwards immediately). No engine bubbles, even
   on consecutive reads, pushes, or the cycle immediately after rewind. *)
open! Base
open Hardcaml
open Signal

type direction = From_host | To_host

module type Config = sig
  val entries : int
  val width : int
  val direction : direction
  val base : int
end

module Make (C : Config) = struct
  let () =
    (match C.entries with 256 | 512 | 1024 | 2048 -> () | _ -> invalid_arg "entries");
    if C.width <> 8 && C.width <> 16 then invalid_arg "width";
    if C.base < 0 || C.base > 65530 then invalid_arg "base"
  ;;

  let high_bits x = select x 15 8
  let tx = match C.direction with From_host -> true | To_host -> false
  let packed = C.width = 8
  let capacity = C.entries * (16 / C.width)
  let bits = num_bits_to_represent capacity
  let ptr = bits - 1

  module I = struct
    type 'a t =
      { clock : 'a
      ; clear : 'a
      ; bus : 'a Reg_bus.Master.t [@rtlprefix "bus_"]
      ; read : 'a
      ; commit : 'a
      ; rewind : 'a
      ; push : 'a
      ; data_in : 'a [@bits C.width]
      }
    [@@deriving hardcaml]
  end

  module O = struct
    type 'a t =
      { bus : 'a Reg_bus.Slave.t [@rtlprefix "bus_"]
      ; data_out : 'a [@bits C.width]
      ; level : 'a [@bits bits]
      ; available : 'a [@bits bits]
      ; room : 'a [@bits bits]
      ; host_ready : 'a
      }
    [@@deriving hardcaml]
  end

  let enough n words =
    let w = Int.max bits (width words) in
    uresize n w >=: uresize words w
  ;;

  let has_data (o : _ O.t) ~words = enough o.available words
  let has_room (o : _ O.t) ~words = enough o.room words

  let create_with_monitor ram (i : _ I.t) =
    let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
    let bus = i.bus in
    let at k = bus.addr ==:. (C.base + k) in
    (* One extra wrap bit makes modulo subtraction distinguish full from empty. *)
    let head = wire bits and cursor = wire bits and tail = wire bits in
    let level = tail -: head and available = tail -: cursor in
    let room = of_int ~width:bits capacity -: level in
    let valid = wire 1 and pending = wire 1 in
    let high = wire 1 in
    (* A direct bus master can replace a draining write on the same edge.
       The registered status below makes a stronger promise for SPI. *)
    let draining = wire 1 in
    let host_ready = if tx then (room <>:. 0) &: (~:pending |: draining) else valid in
    let access = at 0 &: (if tx then bus.write else bus.read) in
    let transfer = access &: host_ready in
    high <== reg spec (if packed then gnd else high ^: transfer);
    let whole = if packed then transfer else transfer &: high in
    let push = if tx then whole else i.push &: (room <>:. 0) in
    let input =
      if not tx then i.data_in
      else if packed then bus.wdata
      else bus.wdata @: reg spec ~enable:(transfer &: ~:high) bus.wdata
    in
    let take = if tx then i.read &: (available <>:. 0) else whole in
    let advance = cursor +: uresize take bits in
    let next = if tx then mux2 i.rewind head advance else advance in
    let last = tail +: uresize push bits in
    head <== reg spec (if tx then mux2 (i.commit &: ~:(i.rewind)) next head else next);
    cursor <== reg spec next;
    tail <== reg spec last;
    (* Keep the previous output across writes, independent of the macro's
       DOUT when REN is low. Forward both newly accepted and queued data. *)
    let queued = reg spec ~enable:push input in
    let keep = valid &: (next ==: cursor) in
    let fresh = push &: (next ==: tail) in
    let buffered = pending &: (next ==: tail -:. 1) in
    let need = (next <>: tail) &: ~:(keep |: buffered) in
    let fetch = if tx then need else need &: ~:push in
    let store = if tx then pending &: ~:fetch else push in
    draining <== store;
    pending <== reg spec (if tx then push |: (pending &: ~:store) else gnd);
    valid <== reg spec (keep |: fresh |: buffered |: fetch);
    let addr = mux2 fetch next (if tx then tail -:. 1 else tail) in
    let data = if tx then queued else input in
    let dout =
      ram
        { Sram.a_clk = i.clock
        ; a_men = fetch |: store
        ; a_ren = fetch
        ; a_wen = store
        ; a_addr = select addr (ptr - 1) (if packed then 1 else 0)
        ; a_din = (if packed then data @: data else data)
        ; a_bm =
            (if packed
             then mux2 (lsb addr) (of_int ~width:16 0xff00) (of_int ~width:16 255)
             else ones 16)
        }
    in
    let lane = if packed then mux2 (lsb cursor) (high_bits dout) (uresize dout 8) else dout
    in
    let front = wire C.width in
    let held = reg spec (mux2 fresh input (mux2 buffered queued front)) in
    front <== mux2 (reg spec fetch) lane held;
    let data_out = mux2 valid front (zero C.width) in
    let byte = if packed then front else mux2 high (high_bits front) (uresize front 8) in
    let sticky k event =
      reg_fb spec ~width:1 ~f:(fun q ->
        event |: (q &: ~:(bus.write &: at 5 &: bit bus.wdata k)))
    in
    let overflow = sticky 1 (if tx then access &: ~:host_ready else i.push &: (room ==:. 0)) in
    let underrun = sticky 2 (if tx then i.read &: (available ==:. 0) &: ~:(i.rewind) else access &: ~:valid) in
    let bytes n = [ uresize n 8; high_bits (uresize n 16) ] in
    (* Advertise only readiness that persists until the host strobe. *)
    let ready = if tx then (room <>:. 0) &: ~:pending else valid in
    let regs =
      [ (if tx then zero 8 else mux2 valid byte (zero 8)) ]
      @ bytes level @ bytes room
      @ [ zero 4 @: high @: underrun @: overflow @: ready ]
    in
    let rdata =
      List.foldi regs ~init:(zero 8) ~f:(fun k acc d -> mux2 (at k) d acc)
    in
    ( { O.bus = { rdata = reg spec rdata }; data_out; level; available; room; host_ready }
    , valid )
  ;;

  let create_with_sram ram i = fst (create_with_monitor ram i)
  let create i = create_with_sram Sram.model i
end
