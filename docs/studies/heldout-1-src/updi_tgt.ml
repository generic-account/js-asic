(* A UPDI target model, the bench partner of updi_prog.ml (not a full
   UPDI: memory reads return addr_lo xor addr_hi, STS writes go to the
   host). Same instruction encodings. It does not time its baud from SYNC:
   GAP (target side): a UPDI target autobauds from the SYNC 0x55; the
   language can measure it ([wait ~elapsed] between edges) and use the var
   as a later line's [cycles_of], but a [chars] receive of the SYNC itself
   needs the period before it is known, so the SYNC would have to be timed
   by edge waits (8 waits, each a timed step) and the instruction byte
   received after it. Not needed for the programmer, so not done. *)
open Protodsl.Proto

let%pin updi_t = open_drain
let%param divisor_t = bits 16 and guard = bits 16 (* cycles *)

let tl = line ~tx:updi_t ~rx:updi_t ~bit_order:Lsb_first (Timing.period (cycles_of ~min:(cycles 128) divisor_t))
let ch ?ok ?else_ items = chars ~parity:`Even ~stop:2 ?ok ?else_ items
let byte v = of_int ~width:8 v

let%var op = bits 8 and a = bits 16 and d = bits 8 and cs_last = bits 8 and ptr = bits 16 and rep = bits 8 and ok = bits 1
let%to_host writes = bits 24 (* STS: address, data; KEY: 0xFFFF, the key's last byte *)

type st = Idle | Ld_ptr | Lost

let reply items = seq [ hold (cycles_of guard); send tl [ ch items ] ]
let ack = reply [ reserved (byte 0x40) ]
let get x = receive tl [ ch ~ok ~else_:[ goto Lost ] [ field x ] ]
let sib = List.map (fun c -> reserved (byte (Char.code c))) (List.init 16 (String.get "megaAVR P:0D:1-3"))
let top v = op.:[7, 5] ==:. v

let updi = function
  | Lost -> [ rep := zero 8; goto Idle ]
  | Idle ->
      [ receive tl [ ch ~ok ~else_:[ goto Lost ] [ expect (byte 0x55) ~else_:[ goto Lost ]; field op ] ];
        branch (~:ok) [ goto Lost ];
        branch (top 0b100) [ reply [ field (mux2 (op.:[3, 0] ==:. 0) (byte 0x30) cs_last) ]; goto Idle ];
        branch (top 0b110) [ get d; cs_last := d; goto Idle ];
        branch (top 0b000) [ get a; reply [ field (a.:[7, 0] ^: a.:[15, 8]) ]; goto Idle ];
        branch (top 0b010) [ get a; ack; get d; ack; push writes (a @: d); goto Idle ];
        branch (top 0b011) [ get a; ptr := a; ack; goto Idle ];
        branch (top 0b101) [ get d; rep := d; goto Idle ];
        branch (top 0b001) [ hold (cycles_of guard); goto Ld_ptr ];
        branch op.:[2, 2] [ reply sib; goto Idle ];
        get a; get a; get a; get a;
        push writes (of_int ~width:16 0xFFFF @: a.:[15, 8]);
        goto Idle ]
  | Ld_ptr ->
      [ send tl [ ch [ field ptr.:[7, 0] ] ];
        ptr := ptr +:. 1;
        branch (rep ==:. 0) [ goto Idle ];
        rep := rep -:. 1;
        goto Ld_ptr ]

let%transaction serve = [ machine Idle updi ]
let%process updi_target = [ serve ]
let%program updi_tgt_board = chip [ place updi_target [ updi_t => uio 0 ] ]
let programs = [ ("updi_tgt", updi_tgt_board) ]
