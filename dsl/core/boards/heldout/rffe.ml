(* Held-out set 2: the MIPI RFFE controller (docs/studies/heldout-2-src/
   rffe.ml, its spec notes) in the core. Host names: params sa cmd n_addr
   n_data is_read, FIFOs wbytes / rbytes, vars b n k pok perr, pins sclk
   sdata, transaction sequence; fail Bad_parity 0.

   One port: SDATA under SCLK (Clock_out, idle low; a bit is SCLK high,
   the change at the rise, then low, the sample at the fall), RFFE_LOW +
   RFFE_HIGH cycles (default 2 + 2: 15 MHz; the core's phases are >= 2
   cycles, as the old). The SSC is three segments (SCLK low), the frames
   words with their odd parity bit (Par), read frames queued one ahead of
   their Get. Our BPC is a driven 0; the read words after it do not drive
   (SDATA released at the next rise, as the old board: the core has no
   release at the sample edge). *)
open Jscore
open Core
open Lib

let env n d = match Sys.getenv_opt n with Some s -> int_of_string s | None -> d
let lo = env "RFFE_LOW" 2 and hi = env "RFFE_HIGH" 2

let rffe_master () =
  let sclk = pin "sclk" and sdata = pin "sdata" in
  proc "rffe_master" [ (sclk, `Out); (sdata, `Io) ] (fun () ->
      let sa = param "sa" 4 and cmd = param "cmd" 8 and n_addr = param "n_addr" 2 and n_data = param "n_data" 5 and is_read = param "is_read" 1 in
      let wbytes = chan ~to_host:false ~depth:18 "wbytes" and rbytes = chan ~to_host:true "rbytes" in
      let b = var "b" 8 and n = var "n" 5 and k = var "k" 2 and perr = var "perr" 1 and w = var "w" 13 in
      let rffe = Lib_clocked.line ~data_idle:Released ~stretch:None ~sample:Fall ~idle:false ~t_low:(K lo) ~t_high:(K hi) sclk in
      let period = lo + hi in
      (* v and its odd parity bit after it *)
      let odd v = Op (Or, Op (Shl, v, K 1), Op (Xor, Par v, K 1)) in
      let tx v nb = Put (sdata, tx_word v nb, None) in
      let rx ?(last = false) nb = Put (sdata, rx_word ~last nb, None) in
      [ { tr_name = "sequence";
          blocks =
            [ { name = "SSC";
                body =
                  [ Config (sdata, rffe); Put (sdata, Seg { level = `Low; len = K period }, None); Put (sdata, Seg { level = `High; len = K period }, None);
                    Put (sdata, Seg { level = `Low; len = K period }, None); tx (odd (Op (Or, Op (Shl, R sa, K 8), R cmd))) 13;
                    Set (k, R n_addr); Set (n, R n_data); Set (perr, K 0) ] };
              { name = "Addr"; body = [ If (Op (Eq, R k, K 0), [ If (R is_read, [ Goto "Park" ], [ Goto "Wdata" ]) ], []); Pop (wbytes, b); tx (odd (R b)) 9; Set (k, Op (Sub, R k, K 1)); Goto "Addr" ] };
              { name = "Wdata";
                body =
                  [ If (Op (Eq, R n, K 0), [ (* BPC *) Put (sdata, Lib_clocked.xfer_word ~last:true (K 0) 1, None); Get (sdata, w, 1); Goto "Done" ], []);
                    Pop (wbytes, b); tx (odd (R b)) 9; Set (n, Op (Sub, R n, K 1)); Goto "Wdata" ] };
              (* our BPC, then the slave's frames (one queued ahead), its BPC last *)
              { name = "Park"; body = [ tx (K 0) 1; If (Op (Eq, R n, K 0), [ rx ~last:true 1; Get (sdata, w, 1); Goto "Done" ], []); rx 9 ] };
              { name = "Rdata";
                body =
                  [ If (Op (Eq, R n, K 1), [ rx ~last:true 1 ], [ rx 9 ]); Get (sdata, w, 9); Push (rbytes, Ext (R w, 1, 8));
                    Set (perr, Op (Or, R perr, Op (Xor, Par (R w), K 1))); Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 0), [ Goto "Rdata" ], []); Get (sdata, w, 1) ] };
              { name = "Done"; body = [ If (R perr, [ End (Some 0) ], []) ] } ] } ])

let all = [ ("rffe_master", rffe_master, []) ]
