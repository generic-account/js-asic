(* The 1P packages' data SRAM arbiter (hw/pkg/pkg.ml, data_sram =
   One_port; bchip.ml wires it): one RM_IHPSG13_1P_1024x16 port shared by
   the threads and the host, where the 2P chip gives the host port B.

   - The threads' request (X: LD, ST, LDX, STX, PUSH, POP, OUTC, INC;
     [t_req] is X holding one, blocked or not; with chip token yield, F3,
     one that goes: a blocked one leaves the port, barrel.ml [mem_req])
     always has the port: their timing is the 2P chip's, cycle for cycle.
   - The host's word write (a data word or a channel push: [h_wr], the
     odd byte's strobe) waits in a 1-deep register for a cycle with no
     thread request and no host pop ([service]); a push is then the
     channel's host push ([push]: bchan's pointers move in the cycle the
     word is written, so a thread never pops a word not yet there; a full
     ring drops it, [ch_ok] low). A write made while one is pending
     replaces it (the host's rule, Bhost section 2, keeps them apart:
     data1p_props.ml 7, hw/test_pkg's check_1p).
   - The host's reads go through a one-word buffer (q at qa, valid qv):
     the word it previews ([ra]: the data word of its address, or the head
     of its channel window; [want] in those ranges) is fetched in a free
     cycle with no write pending (a read sees the host's own write), and
     every SRAM write to qa also writes q, in the same edge as the SRAM.
     So qv implies q = mem[qa] (data1p_props.ml), and [hit] (q is the
     word at ra) is the 2P preview. The host waits (Bhost.host_gap) for
     it after a word change.
   With an empty slot table entry (the image builder keeps one in these
   packages) a free cycle comes every 8 cycles at the latest; with yield
   the builder may fill every entry when it shows a free cycle in every 8
   from the code (barrel_image.ml [free_cycle]). Under that contract a
   pending write goes within 8 cycles and a read is buffered within
   [read_bound] (data1p_props.ml 9, 10). With yield t_req is late (it
   follows the channels' t_ok), and so are service and push.
   With [bm] (the bytes token, bchan.ml's byte rings) a write has a bit
   mask ([bm], 1: written; the macro's BM pins): the threads' [t_bm], a
   host push's [ch_bm] (its ring byte's lane, from bchan in the push's
   cycle), a host data word all ones; the buffer's snoop writes the same
   bits. Without it the mask is all ones and nothing reads the inputs. *)
open! Base
open Hardcaml
open Signal

(* r4-t1-host: the host's read bound (data1p_props.ml 10): with a free
   cycle at least once in 8 and no host write pending, the buffer holds
   the word at ra once ra has held [read_bound] cycles. The host's byte
   gap (Bhost.host_gap, Host_spi_model) is read_bound - 2: the address
   moves 2 cycles after the host's last rise of a byte (sync, commit), and
   the host samples the next bit 7 [host_gap] + 4 clocks after that rise *)
let read_bound = 10

module Make (P : sig
    val aw : int (* word address bits *)
    val dw : int (* word bits *)
    val bm : bool (* write bit masks (bytes token) *)
  end) =
struct
  open P

  module I = struct
    type 'a t =
      { clock : 'a
      ; reset : 'a
      ; t_req : 'a
      ; t_addr : 'a [@bits aw]
      ; t_ren : 'a
      ; t_wen : 'a
      ; t_din : 'a [@bits dw]
      ; t_bm : 'a [@bits dw] (* bm: the threads' write mask *)
      ; h_wr : 'a (* a host word write: latch it *)
      ; h_push : 'a (* with h_wr: it is a channel push *)
      ; h_waddr : 'a [@bits aw] (* with h_wr, not a push: its word *)
      ; h_wdata : 'a [@bits dw]
      ; h_pop : 'a (* the host pops a channel this cycle (pointers only) *)
      ; want : 'a (* the host's address reads the SRAM (data or window range) *)
      ; ra : 'a [@bits aw] (* ... at this word *)
      ; ch_addr : 'a [@bits aw] (* bchan's h_addr: the ring word of the host push in [push]'s cycle *)
      ; ch_ok : 'a (* bchan's h_ok *)
      ; ch_bm : 'a [@bits dw] (* bm: the host push's mask in [push]'s cycle *)
      ; dout : 'a [@bits dw] (* the SRAM's output (registered read, held) *)
      }
    [@@deriving hardcaml]
  end

  module O = struct
    type 'a t =
      { addr : 'a [@bits aw] (* the SRAM port *)
      ; ren : 'a
      ; wen : 'a
      ; din : 'a [@bits dw]
      ; bm : 'a [@bits dw] (* the write's bit mask (all ones without [bm]) *)
      ; service : 'a (* the pending host write goes now *)
      ; push : 'a (* ... and is a channel push: bchan's h_push *)
      ; pend : 'a (* a host write is pending *)
      ; q : 'a [@bits dw] (* the host's read buffer *)
      ; qa : 'a [@bits aw]
      ; qv : 'a
      ; qf : 'a (* the buffer fills from the SRAM's output this cycle *)
      ; hit : 'a (* q is the word at ra *)
      ; wp : 'a (* the pending write as latched: a push, *)
      ; wa : 'a [@bits aw] (* its word (not a push), *)
      ; wd : 'a [@bits dw] (* its data (for the proof's invariant) *)
      }
    [@@deriving hardcaml]
  end

  let create (i : _ I.t) : _ O.t =
    let spec = Reg_spec.create ~clock:i.clock ~reset:i.reset () in
    let r ?enable d = reg spec ?enable d in
    let pend = wire 1 in
    let w_push = r ~enable:i.h_wr i.h_push
    and w_addr = r ~enable:(i.h_wr &: ~:(i.h_push)) i.h_waddr
    and w_data = r ~enable:i.h_wr i.h_wdata in
    let service = pend &: ~:(i.t_req) &: ~:(i.h_pop) in
    pend <== r (i.h_wr |: (pend &: ~:service));
    let qv = wire 1
    and qf = wire 1
    and qa = wire aw
    and q = wire dw in
    let hit = qv &: (qa ==: i.ra) in
    let fetch = i.want &: ~:hit &: ~:qf &: ~:(i.t_req) &: ~:pend in
    let addr = mux2 i.t_req i.t_addr (mux2 service (mux2 w_push i.ch_addr w_addr) i.ra) in
    let ren = mux2 i.t_req i.t_ren fetch in
    let wen = mux2 i.t_req i.t_wen (service &: (~:w_push |: i.ch_ok)) in
    let din = mux2 i.t_req i.t_din w_data in
    let snoop = wen &: (addr ==: qa) &: (qv |: qf) in
    qa <== r ~enable:fetch i.ra;
    qf <== r fetch;
    qv <== r (~:fetch &: (qv |: qf));
    let bm =
      if P.bm then mux2 i.t_req i.t_bm (mux2 w_push i.ch_bm (ones dw)) else ones dw
    in
    (if P.bm
     then (
       let old = mux2 qf i.dout q in
       q <== r (mux2 snoop ((din &: bm) |: (old &: ~:bm)) old))
     else q <== r (mux2 snoop din (mux2 qf i.dout q)));
    { addr; ren; wen; din; bm; service; push = service &: w_push; pend; q; qa; qv; qf; hit; wp = w_push; wa = w_addr; wd = w_data }
  ;;
end
