(* Held-out set 3: a 1-Wire master with overdrive (AN126 Table 1; DS2431
   3C / CC) (docs/studies/heldout-3-src/onewire_od.ml, its spec notes)
   in the core. Host names: params writes reads, FIFOs tx_bytes
   rx_bytes, pin dq (open drain), transactions enter_overdrive
   od_command to_standard; fail codes Bus_short 0, No_presence 1.

   As dsl/core/boards/onewire.ml: the slots are port items queued back
   to back (a write slot a low and a released segment, the bit's
   lengths; a read slot overdrive's write-1 low, then a 1-bit read word
   on the port's Rate, read 2 us after the fall, the slot's rest
   released; a 0 read lengthens its slot by 1.5 us, the old language's
   read symbol); the reset's low, the presence read and the bus checks
   timed from a stamp at the low's start. (onewire.ml's slot and reset
   code is local to its master: written again here, set3.md.) *)
open Jscore
open Core
open Lib

let bus_short = 0 and no_presence = 1

type speed = { lo1 : int; rel1 : int; lo0 : int; rel0 : int }

let standard = { lo1 = 360; rel1 = 3840; lo0 = 3600; rel0 = 600 }
let overdrive = { lo1 = 60; rel1 = 450; lo0 = 450; rel0 = 150 }

(* overdrive's read slot: low 1 us, read at 2 us, the rest of 8.5 us *)
let ra = 60 and rb = 390

let onewire_od_master () =
  let dq = pin "dq" in
  proc "onewire_od_master" [ (dq, `Od) ] (fun () ->
      let writes = param "writes" 8 and reads = param "reads" 8 in
      let tx_bytes = chan ~depth:64 ~to_host:false "tx_bytes" and rx_bytes = chan ~depth:64 ~to_host:true "rx_bytes" in
      let t = var "t" 16 and present = var "present" 1 and b = var "b" 8 and sh = var "sh" 8 and k = var "k" 4 and n = var "n" 8 and r = var "r" 1 in
      let seg level len = Put (dq, Seg { level; len = K len }, None) in
      let init = [ Config (dq, Lib_od.od_coder (rate (K ra) (K rb))) ] in
      (* AN126 "Reset": G released, low H, the presence read I after the
         release, J more; the next slot at J's end (a release put At it) *)
      let reset ~g ~h ~i ~j =
        let lows = hold_for dq ~level:`Low h in
        [ If (Pin dq ==: K 0, [ End (Some bus_short) ], []) ]
        @ (if g > 0 then [ seg `Released g ] else [])
        @ [ List.hd lows; Stamp t; Set (t, R t +: K (Window.start_lat + g)) ]
        @ List.tl lows
        @ [ seg `Released 0; Set (t, R t +: K (h + i)); Wait ([], Some (At_t t, None)); Set (present, Pin dq ==: K 0);
            Set (t, R t +: K (j - 200)); Wait ([], Some (At_t t, None)); If (Pin dq ==: K 0, [ End (Some bus_short) ], []);
            If (R present ==: K 0, [ delay 50; End (Some no_presence) ], []);
            Set (t, R t +: K 200); Put (dq, Seg { level = `Released; len = K 0 }, Some t) ]
      in
      (* the old reset's lows: 480 us + 1 cycle, 70 us + 1 cycle *)
      let std_reset = reset ~g:0 ~h:28801 ~i:4200 ~j:24600 and od_reset = reset ~g:150 ~h:4201 ~i:510 ~j:2400 in
      let emit = Lib_async.emit and label = Lib_async.label in
      (* a byte in sh, LSB first *)
      let write_byte c sp =
        let l = Lib_async.gensym "wb" in
        emit c [ Set (k, K 8) ];
        label c l;
        emit c [ If (bit (R sh) 0, [ seg `Low sp.lo1; seg `Released sp.rel1 ], [ seg `Low sp.lo0; seg `Released sp.rel0 ]); Set (sh, R sh >>: 1); Set (k, R k -: K 1); If (R k <>: K 0, [ Goto l ], []) ]
      in
      let read_byte c =
        let l = Lib_async.gensym "rb" in
        emit c [ Set (k, K 8); Set (b, K 0) ];
        label c l;
        emit c
          [ seg `Low overdrive.lo1; Put (dq, rx_word 1, None); Get (dq, r, 1); If (R r ==: K 0, [ seg `Released (overdrive.rel0 + overdrive.lo0 - overdrive.lo1 - overdrive.rel1) ], []);
            Set (b, Op (Or, R b >>: 1, R r <<: 7)); Set (k, R k -: K 1); If (R k <>: K 0, [ Goto l ], []); Push (rx_bytes, R b) ]
      in
      (* [writes] bytes from tx_bytes, [reads] bytes into rx_bytes, at overdrive *)
      let stream c =
        let w = Lib_async.gensym "w" and wd = Lib_async.gensym "wd" and rl = Lib_async.gensym "r" and rd = Lib_async.gensym "rd" in
        emit c [ Set (n, R writes) ];
        label c w;
        emit c [ If (R n ==: K 0, [ Goto wd ], []); Pop (tx_bytes, sh) ];
        write_byte c overdrive;
        emit c [ Set (n, R n -: K 1); Goto w ];
        label c wd;
        emit c [ Set (n, R reads) ];
        label c rl;
        emit c [ If (R n ==: K 0, [ Goto rd ], []) ];
        read_byte c;
        emit c [ Set (n, R n -: K 1); Goto rl ];
        label c rd
      in
      (* the last slot done: two last segments behind it, the second taken *)
      let finish = [ seg `Released 0; seg `Released 0; Wait ([ (Taken dq, None) ], None); delay 50; End None ] in
      let enter =
        let c = Lib_async.code "e" in
        emit c (init @ std_reset @ [ Set (sh, K 0x3C) ]);
        write_byte c standard;
        (* AN126 tREC: 2 us before the first overdrive slot *)
        emit c [ seg `Released 120 ];
        stream c;
        emit c finish;
        Lib_async.blocks c
      in
      let od =
        let c = Lib_async.code "o" in
        emit c (init @ od_reset @ [ Set (sh, K 0xCC) ]);
        write_byte c overdrive;
        stream c;
        emit c finish;
        Lib_async.blocks c
      in
      [ { tr_name = "enter_overdrive"; blocks = enter }; { tr_name = "od_command"; blocks = od };
        { tr_name = "to_standard"; blocks = [ { name = "s"; body = init @ std_reset @ finish } ] } ])

let all = [ ("onewire_od_master", onewire_od_master, []) ]
