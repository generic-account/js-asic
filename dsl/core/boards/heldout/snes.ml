(* Held-out set 3: the SNES console reader and controller
   (docs/studies/heldout-3-src/snes.ml, its spec notes) in the core.
   Host names: reader FIFO pads, pins latch clk data, transaction poll;
   pad FIFO pad_state, pins p_latch p_clk p_data, transaction serve.

   Reader: LATCH a 12 us (720) high segment at an exact poll time t, the
   clock's 16 bits At t + 720 (its fall), every 1 000 000 cycles (an
   exact deadline chain from t). CLOCK rests high; a bit is its high
   phase (360) then low (360), DATA read at the fall: Clock_out on the
   clock's own port, reading DATA (read_from), LSB first.
   Pad: DATA clocked by the console's clock (Clock_in, changed at the
   rise, read at the fall); the first bit on the pin at LATCH's fall. *)
open Jscore
open Core
open Lib

let snes_host () =
  let latch = pin "latch" and clk = pin "clk" and data = pin "data" in
  proc "snes_host" [ (latch, `Out); (clk, `Out); (data, `In) ] (fun () ->
      let pads = chan ~to_host:true "pads" in
      let buttons = var "buttons" 16 and t = var "t" 16 and t2 = var "t2" 16 and k = var "k" 6 in
      let rx = coder ~idle:High ~read_from:data (Lib_clocked.clock_out ~stretch:(Some 0) ~sample:Fall ~t_low:(K 360) ~t_high:(K 360) clk) in
      (* the period, 40 steps of 25 000: 39 exact deadlines, then the last
         step less the At margin, waited to, and the margin *)
      let step = 25_000 and steps = 40 and margin = 64 in
      [ { tr_name = "poll";
          blocks =
            [ { name = "init"; body = [ Config (latch, Lib_clocked.seg_pin ~idle:Low ()); Config (clk, rx); Stamp t; Set (t, Op (Add, R t, K 100)) ] };
              { name = "poll";
                body =
                  [ Put (latch, Seg { level = `High; len = K 720 }, Some t); Put (latch, Seg { level = `Low; len = K 0 }, None);
                    Set (t2, Op (Add, R t, K 720)); Put (clk, rx_word ~last:true 16, Some t2); Get (clk, buttons, 16);
                    Push (pads, Op (Xor, R buttons, K 0xFFFF)) ]
                  @ [ Set (k, K (steps - 1)) ] };
              { name = "p_long"; body = [ If (Op (Eq, R k, K 0), [ Goto "p_rest" ], []); Set (t, Op (Add, R t, K step)); Set (k, Op (Sub, R k, K 1)); Wait ([], Some (At_t t, None)); Goto "p_long" ] };
              { name = "p_rest"; body = [ Set (t, Op (Add, R t, K (step - margin))); Wait ([], Some (At_t t, None)); Set (t, Op (Add, R t, K margin)); Goto "poll" ] } ] } ])

let snes_pad () =
  let p_latch = pin "p_latch" and p_clk = pin "p_clk" and p_data = pin "p_data" in
  proc "snes_pad" [ (p_latch, `In); (p_clk, `In); (p_data, `Out) ] (fun () ->
      let pad_state = chan ~to_host:false "pad_state" in
      let cur = var "cur" 16 in
      let l_rise = rises p_latch and l_fall = falls p_latch in
      let tx = coder ~idle:High (Clock_in { clock = p_clk; sample = Fall; hold = 0 }) in
      [ { tr_name = "serve";
          blocks =
            [ { name = "init"; body = [ Config (p_data, tx); delay 8 (* the latch pin read high before its load level is through: a fall at 3 *) ] };
              (* the machine's ~on: a new latch restarts a poll cut short *)
              { name = "Wait_latch";
                body =
                  [ Abort (`Port p_data); Abort (`Cond l_rise); On [ (Fired l_rise, "Wait_latch") ] ]
                  @ wait_edge l_fall
                  @ [ If (Ev (Data pad_state), [ Pop (pad_state, cur) ], []);
                      Put (p_data, tx_word ~last:true (Op (Xor, R cur, K 0xFFFF)) 16, None);
                      Wait ([ (Fired l_rise, Some "Wait_latch") ], None) ] } ] } ])

let all = [ ("snes_host", snes_host, []); ("snes_pad", snes_pad, []) ]
