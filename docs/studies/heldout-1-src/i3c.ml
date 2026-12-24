(* MIPI I3C (Basic v1.1.1) SDR controller, 12.5 MHz push-pull.

   One forever transaction serves a command queue (a transaction's end
   would rest SCL low, which is not bus idle; see GAP rest).
     S 7E/W (open drain, arbitrated: an IBI or hot-join may win) ACK
       Sr addr/RnW (push-pull) ACK (open drain)
       write: byte T(odd parity) ... P
       read:  byte T(target: 1 more, 0 end) ...; the controller ends a
              T=1 by a Repeated START in the T bit's SCL high, then P
     ENTDAA: S 7E/W ACK  07 T  { Sr 7E/R ACK  PID(48) BCR DCR (open drain,
             targets arbitrate)  DA(7) PAR ACK }  until NACK  P
     IBI: a target pulls SDA low on the idle bus; the controller clocks
          its address (open drain), ACKs, reads the mandatory byte + T.

   GAP (od/pp): a pin's kind is fixed (open_drain or inout) and one pin is
   one process pin, so SDA cannot switch from open drain to push-pull
   between bits. WORKAROUND: two chip pins wired together on the board,
   sda_od (open drain: arbitration, ACKs, START/STOP) and sda_pp (inout,
   released except in push-pull bits). Costs a pin; every OD/PP switch is
   a fresh transfer (SCL held low in between: allowed, I3C SCL may stretch
   in the low phase).
   GAP (rest): SCL is ours (push-pull). A clock we drive rests at its idle
   level (low here: the bit is low then high); an I3C bus at rest needs
   SCL high. WORKAROUND: never end the transaction; after a STOP, [drive
   scl high] holds until the next transfer. The host stops = SCL low.
   GAP (T-bit end): ending a read the controller must drive SDA low inside
   the T bit's SCL high (Sr), but a drive after a transfer lands no earlier
   than its release, the next SCL fall. WORKAROUND: the T bit is its own
   1-bit transfer on a line whose clock rests high: SCL stays high after
   it, and the drive of SDA lands then (an Sr); the next byte's transfer
   starts with its low phase so the run after the T read lands the drive in it.
   Rate: SCL period 5 cycles (2 low, 3 high) = 12 MHz (96 % of 12.5 MHz;
   4.8 cycles is not a whole number). Open drain: tLOW_OD 200 ns, tHIGH
   3 cycles (50 ns). GAP (read-back round trip): arbitration reads a bit
   back 3 cycles after our SCL rise, before the next change, so tHIGH_OD
   >= 3 cycles = 50 ns: over the 41 ns a mixed bus (legacy I2C devices
   present) allows; pure I3C buses only. *)
open Protodsl.Proto

type error = Never

let pp_low = match Sys.getenv_opt "PPLOW" with Some s -> int_of_string s | None -> 2
let pp_high = match Sys.getenv_opt "PPHIGH" with Some s -> int_of_string s | None -> 3

let od_high = match Sys.getenv_opt "ODHIGH" with Some s -> int_of_string s | None -> 3

let%pin scl = output
let%pin sda_od = open_drain
let%pin sda_pp = inout

let od = line ~tx:sda_od ~rx:sda_od (Timing.clocked ~sample:Rise scl ~t_low:(ns 200) ~t_high:(cycles od_high) ~t_hold:(cycles 1))
let pp = line ~tx:sda_pp ~rx:sda_pp (Timing.clocked ~sample:Rise scl ~t_low:(cycles pp_low) ~t_high:(cycles pp_high) ~t_hold:(cycles 1))
let pp_t = line ~tx:sda_pp ~rx:sda_pp (Timing.clocked ~sample:Rise ~idle:high scl ~t_low:(cycles pp_low) ~t_high:(cycles pp_high) ~t_hold:(cycles 1))

let t_cas = ns 40 (* START to the first SCL fall, >= 38.4 ns *)
let t_cbp = ns 20 (* SCL rise to STOP, >= 19.2 ns *)
let t_buf = ns 1300 (* bus free, mixed bus *)

(* command: op(2: 0 write, 1 read, 2 ENTDAA) addr(8: target / first DA, bit 7 0) count(8) *)
let%from_host cmds = bits 18
let%from_host wdata = bits 8
let%to_host rdata = bits 8
let%to_host status = bits 16 (* code(3) count/DA(8) ... *)
let%to_host ibis = bits 16 (* address(7) RnW(1) mandatory byte(8) *)
let%to_host daa = bits 64 (* PID(48) BCR(8) DCR(8) per assigned target *)

let%var op = bits 2 and target = bits 8 and count = bits 8 and n = bits 8
let%var addr = bits 7 and rw = bits 1 and won = bits 1 and t = bits 1 and last = bits 1 and nack = bits 1
let%var byte_ = bits 8 and pid = bits 48 and bcr = bits 8 and dcr = bits 8 and da = bits 7

(* status codes *)
let s_ok = 0 and s_nack = 1 and s_ibi_won = 2 and s_ended = 3 and s_daa_done = 4

let report c v = push status (of_int ~width:3 c @: zero 5 @: v)
let odd items = crc ~width:1 ~poly:1 ~xor_out:1 items

let start = seq [ drive sda_od low; hold t_cas; drive scl low ]

(* SCL low, SDA released (ACK / T just ended) -> Sr *)
let repeated_start =
  seq [ hold (cycles 2); drive scl high; hold (cycles 2); drive sda_od low; hold t_cas; drive scl low;
        (* the next bits are push-pull, on sda_pp: let go of sda_od with SCL low *)
        hold (cycles 1); drive sda_od released ]

(* SCL low -> P, then the bus rests: SCL high, SDA released *)
let stop = seq [ drive sda_od low; hold (cycles 2); drive scl high; hold t_cbp; drive sda_od released; hold t_buf ]

(* after an Sr inside a T bit's high phase: SCL high, SDA low -> P *)
let stop_after_abort = seq [ hold t_cbp; drive scl low; hold (cycles 2); drive scl high; hold t_cbp; drive sda_od released; hold t_buf ]

let ack_slot = by_receiver [ field nack ]

type state = Idle | Command | Header | Lost | Private | Write | Read | Read_t | Daa | Daa_next | Ibi | Ibi_t

let controller = function
  | Idle ->
      [ wait (has_data cmds |: falls sda_od);
        branch (is sda_od low) [ goto Ibi ];
        pop cmds ~into:(concat_msb [ op; target; count ]);
        start;
        goto Header ]
  | Header ->
      [ addr := of_int ~width:7 0x7E;
        rw := gnd;
        (* lost: a target's IBI / hot-join address won; the frame reads on,
           and our by_receiver ACK is driven by us *)
        send od [ arbitration ~won [ field addr; field rw ]; by_receiver [ reserved gnd ] ];
        branch (~:won) [ goto Lost ];
        branch (op ==:. 2) [ goto Daa ];
        repeated_start;
        addr := target.:[6, 0];
        rw := lsb op;
        send pp [ field addr; field rw ];
        send od [ ack_slot ];
        branch nack [ stop; report s_nack target; goto Idle ];
        n := count;
        branch rw [ goto Read ];
        goto Write ]
  | Lost (* an IBI won the header: serve it, report, the host retries *) ->
      [ report s_ibi_won (zero 8); goto Ibi_t ]
  | Write ->
      [ pop wdata ~into:byte_;
        (* the run between bytes outlasts SCL's high phase: break the grid
           (SCL stretched low ~7 cycles a byte; engine target only) *)
        hold (cycles 1);
        send pp [ odd [ field byte_ ] ];
        n := n -:. 1;
        branch (n <>:. 0) [ goto Write ];
        stop;
        report s_ok count;
        goto Idle ]
  | Read ->
      [ last := n ==:. 1;
        receive pp [ field byte_ ];
        receive pp_t [ field t ];
        (* in the T bit's high phase: end it (Sr) if we have all we want *)
        branch (t &: last) [ drive sda_od low ];
        push rdata byte_;
        n := n -:. 1;
        branch (~:t) [ drive scl low; hold (cycles 2); stop; report s_ended (count -: n); goto Idle ];
        branch last [ stop_after_abort; report s_ok count; goto Idle ];
        goto Read ]
  | Daa ->
      [ byte_ := of_int ~width:8 0x07;
        send pp [ odd [ field byte_ ] ];
        da := target.:[6, 0];
        n := count;
        goto Daa_next ]
  | Daa_next ->
      [ repeated_start;
        addr := of_int ~width:7 0x7E;
        rw := vdd;
        send pp [ field addr; field rw ];
        send od [ ack_slot ];
        branch (nack |: (n ==:. 0)) [ stop; report s_daa_done (zero 1 @: da); goto Idle ];
        (* every unassigned target drives its PID, BCR, DCR open drain; the
           lowest wins bit by bit, the others drop out: we only read *)
        hold (cycles 1) (* SCL low: a fresh transfer, not the ACK's grid *);
        receive od [ field pid; field bcr; field dcr ];
        hold (cycles 1);
        send od [ odd [ field da ] (* the 8th bit is the parity: odd over DA *); ack_slot ];
        branch nack [ stop; report s_nack (zero 1 @: da); goto Idle ];
        push daa (pid @: bcr @: dcr);
        da := da +:. 1;
        n := n -:. 1;
        goto Daa_next ]
  | Ibi (* START request: SDA low, SCL high *) ->
      [ hold t_cas;
        drive scl low;
        receive od [ field addr; field rw; by_receiver [ reserved gnd ] ];
        goto Ibi_t ]
  | Ibi_t ->
      [ branch (~:rw) [ (* hot-join / controller role request: no payload *) stop; push ibis (addr @: rw @: zero 8); goto Idle ];
        last := vdd;
        receive pp [ field byte_ ];
        receive pp_t [ field t ];
        branch t [ drive sda_od low ];
        push ibis (addr @: rw @: byte_);
        branch t [ stop_after_abort; goto Idle ];
        drive scl low;
        hold (cycles 2);
        stop;
        goto Idle ]
  | Command | Private | Read_t -> [ goto Idle ]

let%transaction serve = [ drive scl high; hold t_buf; machine Idle controller ]

let%process i3c_controller = [ serve ]

(* sda_od and sda_pp are wired together on the board *)
let%program i3c_board = chip [ place i3c_controller [ scl => uo 0; sda_od => uio 0; sda_pp => uio 1 ] ]
let programs = [ ("i3c", i3c_board) ]
