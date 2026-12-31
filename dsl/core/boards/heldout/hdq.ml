(* Held-out set 4: the TI HDQ host (docs/studies/heldout-4-src/hdq.ml, the
   direct form: its spec notes and constants) in the core. Host names:
   params reg wdata, results value word, pin dq (open drain), transactions
   read / write / read_word, error No_response (0).

   One port on dq (open drain, released at rest). The host's symbols are
   exact segments (Lib_misc.seg_bits): a 1 low 40 us then released 150, a
   0 low 115 then 75, the break low 190 then 40. The break starts at an
   exact time t (Put At), so the R/W bit's fall is t + 1560 us and the old
   anchored window is the core's own: the device's first bit is read from
   the first fall after rw + 130 us (a repeating 1-bit read word, each
   repeat started at a fall (start_on), read 65 us after it: between
   t(DW1) max 50 and t(DW0) min 80), the fall due by rw + 320 us (an
   exact deadline, At_t), else No_response. The R/W bit's released part
   is cut to 15 us (the window opens at 130: the port is idle then; the
   line is released anyway). *)
open Jscore
open Core
open Lib

let us n = 60 * n
let no_response = 0
let hw1 = [ (`Low, us 40); (`Released, us 150) ]
let hw0 = [ (`Low, us 115); (`Released, us 75) ]
let segs = Lib_misc.segs
let rw_fall = us 1560

let hdq_host () =
  let dq = pin "dq" in
  proc "hdq_host" [ (dq, `Od) ] (fun () ->
      let reg = param "reg" 7 and wdata = param "wdata" 8 in
      let value = result "value" 8 and word = result "word" 16 in
      let h0 = var "h0" 8 and l0 = var "l0" 8 and h1 = var "h1" 8 and l1 = var "l1" 8 in
      let t = var "t" 16 and v = var "v" 8 and cnt = var "cnt" 4 and b = var "b" 1 in
      let fall = falls dq in
      (* each device bit: from its fall, read 65 us later; the word ends 1 us after *)
      let line = Lib_od.od_coder ~start_on:Fall (rate (K (us 65)) (K (us 1))) in
      (* the break at an exact t, then the 7 address bits *)
      let command c addr =
        let p = Lib_async.gensym "cmd" in
        Lib_async.emit c [ Config (dq, line); Set (v, addr); Stamp t; Set (t, R t +: K 16); Put (dq, Seg { level = `Low; len = K (us 190) }, Some t); Put (dq, Seg { level = `Released; len = K (us 40) }, None) ];
        List.iter (fun (bl : block) -> Lib_async.label c bl.name; Lib_async.emit c bl.body) (Lib_misc.seg_bits ~pre:p dq ~v ~cnt 7 ~zero:hw0 ~one:hw1);
        Lib_async.label c (Lib_async.gensym "cmd_end")
      in
      let read_into c addr x =
        command c addr;
        let bits = Lib_async.gensym "bits" in
        (* the R/W bit, 0: low 115 us, then released (cut to 15 us) *)
        Lib_async.emit c
          (segs dq [ (`Low, us 115); (`Released, us 15) ]
          @ [ (* the window opens at rw + 130 us (t + 101400: past 2^15, two steps) *)
              (* t + 101400 is past 2^15, but the thread is here at rw_fall
                 (its last Put enters as the R/W bit starts): 7800 ahead *)
              Set (t, R t +: K ((rw_fall + us 130) land 0xFFFF)); Wait ([], Some (At_t t, None));
              Abort (`Cond fall); Put (dq, rx_word ~rep:true 1, None);
              Set (t, R t +: K (us 190)); Wait ([ (Fired fall, None) ], Some (At_t t, Some "noresp")); Set (cnt, K 8) ]);
        Lib_async.label c bits;
        Lib_async.emit c [ Get (dq, b, 1); Set (x, Op (Or, R x >>: 1, R b <<: 7)); Set (cnt, R cnt -: K 1); If (R cnt <>: K 0, [ Goto bits ], []);
          (* the device's last bit cycle ends (read at 65 us, t(CYCD) max 250) *)
          Abort (`Port dq); delay (us 190) ]
      in
      let tr name f =
        let c = Lib_async.code "go" in
        f c;
        Lib_async.emit c [ End None ];
        Lib_async.label c "noresp";
        Lib_async.emit c [ Abort (`Port dq); End (Some no_response) ];
        { tr_name = name; blocks = Lib_async.blocks c }
      in
      [ tr "read" (fun c -> read_into c (R reg) value);
        tr "write" (fun c ->
            command c (R reg);
            (* R/W 1, then the data byte, LSB first *)
            Lib_async.emit c (segs dq hw1 @ [ Set (v, R wdata) ]);
            List.iter (fun (bl : block) -> Lib_async.label c bl.name; Lib_async.emit c bl.body) (Lib_misc.seg_bits ~pre:"data" dq ~v ~cnt 8 ~zero:hw0 ~one:hw1);
            (* the send ends with its last symbol (a segment behind it taken) *)
            Lib_async.emit c (Lib_misc.sent dq `Released));
        (* SLUA408A "Reading 16-Bit Words": H0 (reg + 1), L0, H1; H1 = H0:
           H0:L0, else L1: H1:L1 *)
        tr "read_word" (fun c ->
            read_into c (Ext (R reg +: K 1, 0, 7)) h0;
            read_into c (R reg) l0;
            read_into c (Ext (R reg +: K 1, 0, 7)) h1;
            let fin = Lib_async.gensym "w" in
            Lib_async.emit c [ If (R h1 ==: R h0, [ Set (word, Op (Or, R h0 <<: 8, R l0)); Goto fin ], []) ];
            read_into c (R reg) l1;
            Lib_async.emit c [ Set (word, Op (Or, R h1 <<: 8, R l1)) ];
            Lib_async.label c fin) ] )

let all = [ ("hdq_host", hdq_host, []) ]
