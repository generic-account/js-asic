(* Held-out set 2: the Commodore IEC serial bus (docs/studies/
   heldout-2-src/cbm_iec.ml, its spec notes) in the core: controller
   (FIFOs tokens / received, vars tok in_atn c_eoi c_byte, pins atn c_clk
   c_data, transaction session; fails Not_present 0, No_ack 1) and device
   (param dev, FIFOs to_send / commands / data_in, vars listening talking
   cmd d_eoi d_byte d_tok, pins atn_in d_clk d_data, transaction serve).

   Open-collector lines (true = low). CLK is a segment port (a talker
   holds it, releases it, drives the bits' Ts 70 us true / Tv 20 us
   false); DATA is a port clocked by the CLK net (Clock_in, read at CLK's
   release, changed 10 us after it is pulled): the talker's word on it,
   the listener's read word and handshake levels (segments). Handshakes
   and timeouts are Waits on the lines' levels with deadlines. The
   device's ATN preemption is an On, armed where ATN is expected high.
   GAP (core, Wiring): the old bench puts the controller and a device on
   one chip's same pins (both drive CLK and DATA); a core chip pin has one
   driver, so the core bench (cbm_iec_test.ml) puts them on two chips. *)
open Jscore
open Core
open Lib

let us n = 60 * n
let lvl p l = Put (p, Seg { level = l; len = K 0 }, None)

(* the talker's byte: CLK released (ready to send), DATA high (ready for
   data), the EOI handshake, the 8 bits (CLK true at once), CLK true and
   DATA released after, the frame handshake, Tbb *)
let talk_byte ~clk ~data ~hi ~lo ~eoi v ~noack =
  [ lvl clk `Released; Wait ([ (Level hi, None) ], None);
    If (R eoi, [ Wait ([ (Level lo, None) ], Some (Within (us 1000), Some noack)); Wait ([ (Level hi, None) ], None) ], []);
    Put (data, tx_word ~last:true v 8, None) ]
  @ List.concat (List.init 8 (fun _ -> [ Put (clk, Seg { level = `Low; len = K (us 70) }, None); Put (clk, Seg { level = `Released; len = K (us 20) }, None) ]))
  @ [ lvl clk `Low; Wait ([ (Taken clk, None) ], None); Wait ([ (Level lo, None) ], Some (Within (us 1000), Some noack)); delay (us 100) ]

(* the listener's byte: DATA released (ready for data), CLK true within
   200 us or the EOI acknowledge, the 8 bits, CLK true after them, DATA true *)
let listen_body ~pre ~data ~ck_lo ~eoi v =
  [ { name = pre; body = [ Set (eoi, K 0); lvl data `Released; Wait ([ (Level ck_lo, Some (pre ^ "_bits")) ], Some (Within (us 200), None)) ] };
    { name = pre ^ "_eoi"; body = [ Set (eoi, K 1); lvl data `Low; delay (us 60); lvl data `Released; Wait ([ (Level ck_lo, None) ], None) ] };
    { name = pre ^ "_bits"; body = [ Put (data, rx_word ~last:true 8, None); Get (data, v, 8); Wait ([ (Level ck_lo, None) ], None); lvl data `Low ] } ]

let data_coder clk = Lib_od.od_coder (Clock_in { clock = clk; sample = Rise; hold = us 10 })

let controller () =
  let atn = pin "atn" and c_clk = pin "c_clk" and c_data = pin "c_data" in
  proc "controller" [ (atn, `Od); (c_clk, `Od); (c_data, `Od) ] (fun () ->
      let tokens = chan ~to_host:false "tokens" and received = chan ~to_host:true "received" in
      let tok = var "tok" 10 and in_atn = var "in_atn" 1 and c_eoi = var "c_eoi" 1 and c_byte = var "c_byte" 8 in
      let ck_hi = is_high c_clk and ck_lo = is_low c_clk and d_hi = is_high c_data and d_lo = is_low c_data in
      let talk = talk_byte ~clk:c_clk ~data:c_data ~hi:d_hi ~lo:d_lo ~eoi:c_eoi (Ext (R tok, 0, 8)) ~noack:"No_ack" in
      [ { tr_name = "session";
          blocks =
            [ { name = "go"; body = [ Config (atn, Lib_od.seg_coder ()); Config (c_clk, Lib_od.seg_coder ()); Config (c_data, data_coder c_clk); Set (in_atn, K 0) ] };
              { name = "Next";
                body =
                  [ delay 1; Pop (tokens, tok); If (Op (Eq, Ext (R tok, 8, 2), K 0), [ Goto "Atn_byte" ], []); If (Op (Ne, Ext (R tok, 8, 2), K 3), [ Goto "Data_byte" ], []);
                    If (Ext (R tok, 0, 1), [ Goto "Finish" ], []); Goto "Turn" ] };
              { name = "Atn_byte";
                body =
                  [ If (R in_atn, [],
                        [ lvl atn `Low; lvl c_clk `Low; lvl c_data `Released; delay (us 20); Wait ([ (Level d_lo, None) ], Some (Within (us 1000), Some "Not_present")); Set (in_atn, K 1) ]);
                    Set (c_eoi, K 0) ] @ talk @ [ Goto "Next" ] };
              { name = "Data_byte"; body = [ If (R in_atn, [ lvl atn `Released; delay (us 20); Set (in_atn, K 0) ], []); Set (c_eoi, Ext (R tok, 9, 1)) ] @ talk @ [ Goto "Next" ] };
              { name = "Turn";
                body = [ lvl c_data `Low; lvl c_clk `Released; lvl atn `Released; Set (in_atn, K 0); delay (us 20); Wait ([ (Level ck_lo, None) ], Some (Within (us 1000), Some "Not_present")) ] };
              { name = "Listen"; body = [ Wait ([ (Level ck_hi, None) ], None) ] } ]
            @ listen_body ~pre:"c_l" ~data:c_data ~ck_lo ~eoi:c_eoi c_byte
            @ [ { name = "c_got"; body = [ Push (received, Op (Or, Op (Shl, R c_eoi, K 8), R c_byte)); If (R c_eoi, [ Goto "Next" ], []); Goto "Listen" ] };
                { name = "Finish"; body = [ If (R in_atn, [ lvl atn `Released ], []); delay (us 100); End None ] };
                { name = "Not_present"; body = [ End (Some 0) ] };
                { name = "No_ack"; body = [ End (Some 1) ] } ] } ])

let device () =
  let atn_in = pin "atn_in" and d_clk = pin "d_clk" and d_data = pin "d_data" in
  proc "device" [ (atn_in, `In); (d_clk, `Od); (d_data, `Od) ] (fun () ->
      let dev = param "dev" 5 in
      let to_send = chan ~to_host:false "to_send" and commands = chan ~to_host:true "commands" and data_in = chan ~to_host:true "data_in" in
      let listening = var "listening" 1 and talking = var "talking" 1 and cmd = var "cmd" 8 and d_eoi = var "d_eoi" 1 and d_byte = var "d_byte" 8 and d_tok = var "d_tok" 9 in
      let a_lo = is_low atn_in and a_hi = is_high atn_in in
      let ck_hi = is_high d_clk and ck_lo = is_low d_clk and d_hi = is_high d_data and d_lo = is_low d_data in
      let group g = Op (Eq, Ext (R cmd, 5, 3), K g) and ours = Op (Eq, Ext (R cmd, 0, 5), R dev) in
      let arm = On [ (Level a_lo, "Attn") ] in
      [ { tr_name = "serve";
          blocks =
            [ { name = "go"; body = [ Config (d_clk, Lib_od.seg_coder ()); Config (d_data, data_coder d_clk); Set (listening, K 0); Set (talking, K 0) ] };
              { name = "Idle"; body = [ lvl d_clk `Released; lvl d_data `Released; Wait ([ (Level a_lo, None) ], None) ] };
              { name = "Attn"; body = [ On []; Abort (`Port d_clk); Abort (`Port d_data); lvl d_clk `Released; lvl d_data `Low ] };
              { name = "Cmd"; body = [ Wait ([ (Level ck_hi, None); (Level a_hi, None) ], None); If (Ev (Level a_hi), [ Goto "After" ], []) ] } ]
            @ listen_body ~pre:"d_c" ~data:d_data ~ck_lo ~eoi:d_eoi cmd
            @ [ { name = "Decode";
                  body =
                    [ If (Op (And, group 1, ours), [ Set (listening, K 1); Set (talking, K 0) ], []); If (Op (Eq, R cmd, K 0x3F), [ Set (listening, K 0) ], []);
                      If (group 2, [ Set (talking, ours) ], []); If (Op (And, group 2, ours), [ Set (listening, K 0) ], []);
                      If (Op (Or, R listening, R talking), [ Push (commands, R cmd) ], []); Goto "Cmd" ] };
                { name = "After"; body = [ If (R listening, [ Goto "Listener" ], []); If (R talking, [ Goto "Turnaround" ], []); arm; Goto "Idle" ] };
                { name = "Listener"; body = [ arm; Wait ([ (Level ck_hi, None) ], None) ] } ]
            @ listen_body ~pre:"d_l" ~data:d_data ~ck_lo ~eoi:d_eoi d_byte
            @ [ { name = "d_got"; body = [ Push (data_in, Op (Or, Op (Shl, R d_eoi, K 8), R d_byte)); Goto "Listener" ] };
                { name = "Turnaround"; body = [ arm; Wait ([ (Level ck_hi, None) ], None); lvl d_clk `Low; lvl d_data `Released; delay (us 80) ] };
                { name = "Talk"; body = [ Pop (to_send, d_tok); Set (d_eoi, Ext (R d_tok, 8, 1)) ] @ talk_byte ~clk:d_clk ~data:d_data ~hi:d_hi ~lo:d_lo ~eoi:d_eoi (Ext (R d_tok, 0, 8)) ~noack:"Idle" @ [ If (R d_eoi, [ Goto "Idle" ], []); Goto "Talk" ] } ] } ])

let all = [ ("controller", controller, []); ("device", device, [ ("d_clk", us 40) ]) ]
