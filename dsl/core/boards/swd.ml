(* dsl/examples/swd.ml (ARM Serial Wire Debug host, ADIv5.2 chapter B4)
   in the core. Host names: params ap addr wdata (32 bits: wdata,
   wdata#1), result rdata (rdata, rdata#1), pins swclk swdio,
   transactions read write line_reset; fail codes Wait_timeout 0, Fault 1,
   No_response 2, Parity_error 3.

   One port: SWDIO's, Clock_out on SWCLK (7 low, 8 high: 60 MHz / 15),
   LSB first, idle released (B4.1.1: the line is pulled up); we read the
   target's bits at the rise and change ours at the fall (the old t_hold
   of 1 is not kept). Each bit's word follows the one before on the grid
   (a decision on the ACK is made in its last high phase). The wire
   protocol is defined on SWCLK's edges only, with no minimum clock rate
   (B4.2); our pauses are in SWCLK's low phase: stretch None. *)
open Jscore
open Core
open Lib

let wait_timeout = 0 and fault = 1 and no_response = 2 and parity_error = 3

let host () =
  let swclk = pin "swclk" and swdio = pin "swdio" in
  proc "swd_host" [ (swclk, `Out); (swdio, `Io) ] (fun () ->
      let ap = param "ap" 1 and addr = param "addr" 2 and wdata = param "wdata" 16 and wdata1 = param "wdata#1" 16 in
      let rdata = result "rdata" 16 and rdata1 = result "rdata#1" 16 in
      let ack = var "ack" 3 and tries = var "tries" 4 and data_ok = var "data_ok" 1 and w = var "w" 16 and t = var "t" 16 and rq = var "rq" 8 in
      let line = Lib_clocked.line ~data_idle:Released ~msb:false ~stretch:None ~sample:Rise ~t_low:(K 7) ~t_high:(K 8) swclk in
      let rx n = Word { v = K 0; n = K n; drive = false; read = true; check = `No; rep = false; last = true; raw = false; alt = false } in
      (* the turnaround (B4.2.2): one released bit *)
      let trn = Put (swdio, skip_word ~last:true 1, None) in
      (* a frame's last turnaround, read: the next frame's request queues
         behind it (a retry), or the transaction ends after its high phase
         (and [end_extra]: the old interpreter's end) *)
      let trn_last = [ Put (swdio, rx 1, None); Get (swdio, w, 1) ] in
      let end_extra = 2 in
      let wait_fall = Lib_clocked.wait_change ~t ~b:(K (8 + end_extra)) in
      (* Start APnDP RnW A[2:3] Par Stop Park (LSB first), trn, ACK *)
      (* the request word in steps (an expression has at most 2 temps),
         once a transaction (a retry's Put follows its frame at once) *)
      let build rnw =
          [ Set (rq, Op (Shl, R addr, K 2)); Set (rq, Op (Or, R rq, R ap)); Set (rq, Op (Or, R rq, K (rnw lsl 1))); Set (w, Op (Shl, Par (R rq), K 5));
            Set (rq, Op (Or, Op (Shl, R rq, K 1), K 0b10000001)); Set (rq, Op (Or, R rq, R w)) ]
      in
      let request =
        let req = tx_word (R rq) 8 in
        (* a first try waits 3 cycles first (the old interpreter's start); a
           retry queues behind the frame before *)
        [ If (R tries ==: K 1, [ Lib.delay 3 ], []); Put (swdio, req, None); trn;
          Put (swdio, rx 3, None); Get (swdio, ack, 3) ]
      in
      let ok = R ack ==: K 0b001 in
      (* RDATA and its even parity, then trn *)
      let read_frame =
        request
        @ [ If
              ( ok,
                [ Put (swdio, rx 16, None); Put (swdio, rx 16, None); Get (swdio, rdata, 16); Put (swdio, rx 1, None); Get (swdio, rdata1, 16); Get (swdio, w, 1);
                  Set (t, Op (Xor, R rdata, R rdata1)); Set (data_ok, Op (Eq, Par (R t), R w)) ],
                [] ) ]
        @ trn_last
      in
      (* the test on the ACK comes before the turnaround: trn, WDATA, its
         parity and 8 idle cycles (low) *)
      let write_frame =
        request
        @ [ If
              ( ok,
                [ trn; Set (rq, Par (Op (Xor, R wdata, R wdata1))); Put (swdio, tx_word (R wdata) 16, None); Put (swdio, tx_word (R wdata1) 16, None);
                  Put (swdio, Lib_clocked.xfer_word ~last:true (R rq) 9, None); Get (swdio, w, 9) ],
                trn_last ) ]
      in
      (* repeat the transfer while the target answers WAIT *)
      let with_retries pre rnw frame =
        [ { name = pre ^ "go"; body = [ Config (swdio, line); Set (tries, K 0) ] @ build rnw };
          { name = pre ^ "try";
            body =
              [ If (R tries ==: K 8, [ End (Some wait_timeout) ], []); Set (tries, R tries +: K 1) ]
              @ frame
              @ [ If (R ack ==: K 0b010, [ Goto (pre ^ "try") ], []) ]
              @ wait_fall
              @ [
                  If (R ack ==: K 0b100, [ End (Some fault) ], []);
                  If (R ack <>: K 0b001, [ End (Some no_response) ], []) ] } ]
      in
      [ { tr_name = "read"; blocks = with_retries "r:" 1 read_frame @ [ { name = "r:end"; body = [ If (R data_ok ==: K 0, [ End (Some parity_error) ], []); End None ] } ] };
        { tr_name = "write"; blocks = with_retries "w:" 0 write_frame @ [ { name = "w:end"; body = [ End None ] } ] };
        (* at least 50 ones, then at least 2 idle cycles (B4.3.3) *)
        { tr_name = "line_reset";
          blocks =
            [ { name = "l:go";
                body =
                  [ Config (swdio, line); Put (swdio, tx_word (K 0xFFFF) 16, None); Put (swdio, tx_word (K 0xFFFF) 16, None); Put (swdio, tx_word (K 0xFFFF) 16, None);
                    Put (swdio, Lib_clocked.xfer_word ~last:true (K 0xFF) 10, None); Get (swdio, w, 10) ]
                  @ wait_fall @ [ End None ] } ] } ])
