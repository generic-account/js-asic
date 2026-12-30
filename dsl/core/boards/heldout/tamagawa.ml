(* Held-out set 3: a Tamagawa T-format encoder master
   (docs/studies/heldout-3-src/tamagawa.ml, its spec notes) in the core.
   Host names: params id adf_out edf_out, results sf abs abm (24 bits:
   two words, low first) enid almc adf edf, pins tx de rx, transaction
   transfer; fail codes No_response 0, Bad_cf 1, Crc_error 2, Framing 3,
   Request_error 4.

   2.5 Mbit/s, 24 cycles a bit (TAMA_BIT), fields of 10 bits (start 0, 8
   data LSB first, delimiter 1): Lib_async's char_word. The request's
   fields put At a stamp + lead, DE (a segment pin) high 2 cycles before
   them for the fields and 2 cycles more; the response read by one
   repeating 10-bit word from each start fall, put At DE's fall (the
   wire is ours before); the first field within 150 bits of it, each
   next within two fields; the CRC (x^8 + 1) the XOR of the bytes, the
   whole response's 0. Framing fails at the field. *)
open Jscore
open Core
open Lib

let bit = match Sys.getenv_opt "TAMA_BIT" with Some s -> int_of_string s | None -> 24
let lead = 40

let tamagawa_master () =
  let tx = pin "tx" and de = pin "de" and rx = pin "rx" in
  proc "tamagawa_master" [ (tx, `Out); (de, `Out); (rx, `In) ] (fun () ->
      let id = param "id" 4 and adf_out = param "adf_out" 8 and edf_out = param "edf_out" 8 in
      let sf = result "sf" 8 and enid = result "enid" 8 and almc = result "almc" 8 and adf = result "adf" 8 and edf = result "edf" 8 in
      let abs = result "abs" 16 and abs_hi = result (Host.name "abs" 1) 8 and abm = result "abm" 16 and abm_hi = result (Host.name "abm" 1) 8 in
      let cf = var "cf" 8 and x = var "x" 8 and w = var "w" 16 and b = var "b" 8 and t = var "t" 16 and bad = var "bad" 1 in
      let is k = Op (Eq, R id, K k) in
      let send ?at ?(last = false) v = let cw, cn = Lib_async.char_word v in Put (tx, tx_word ~last cw cn, at) in
      (* the request: n fields from t + 2, DE from t *)
      let request fields =
        let n = List.length fields in
        let len = 2 + (n * 10 * bit) + 2 in
        (* the first field before DE's segments: DE's second waits for room *)
        [ Stamp t; Set (t, Op (Add, R t, K lead)); Set (w, Op (Add, R t, K 2)); send ~at:w ~last:(n = 1) (List.hd fields);
          Put (de, Seg { level = `High; len = K len }, Some t); Put (de, Seg { level = `Low; len = K 0 }, None) ]
        (* the last field last: the line idles after it, no underrun *)
        @ List.mapi (fun i v -> send ~last:(i = n - 2) v) (List.tl fields)
        @ [ Set (t, Op (Add, R t, K len)); Put (rx, rx_word ~rep:true 10, Some t) ]
      in
      (* the next field into b (a bad delimiter: Framing), into the CRC *)
      let field ?(within = 2 * 10 * bit) () =
        [ Wait ([ (Result rx, None) ], Some (Within within, Some "Timeout")); Get (rx, w, 10); If (Op (Eq, Lib_async.char_stop w, K 0), [ Abort (`Port rx); End (Some 3) ], []);
          Set (b, Lib_async.char_data w); Set (x, Op (Xor, R x, R b)) ]
      in
      let into r = field () @ [ Set (r, R b) ] in
      let three lo hi = field () @ [ Set (lo, R b) ] @ field () @ [ Set (lo, Op (Or, R lo, Op (Shl, R b, K 8))) ] @ field () @ [ Set (hi, R b) ] in
      let eeprom = Op (Or, is 6, is 0xD) in
      [ { tr_name = "transfer";
          blocks =
            [ { name = "init";
                body =
                  [ Config (tx, coder ~idle:High (rate (K (bit / 2)) (K (bit - (bit / 2))))); Config (de, Lib_clocked.seg_pin ~idle:Low ());
                    Config (rx, coder ~start_on:Fall (rate (K (bit / 2)) (K (bit - (bit / 2))))); Abort (`Port rx);
                    (* CF = CC DI3..DI0 010, CC the even parity of DI *)
                    Set (cf, Op (Or, Op (Or, K 0b010, Op (Shl, R id, K 3)), Op (Shl, Par (R id), K 7)));
                    If (is 6, request [ R cf; R adf_out; R edf_out; Op (Xor, Op (Xor, R cf, R adf_out), R edf_out) ],
                        [ If (is 0xD, request [ R cf; R adf_out; Op (Xor, R cf, R adf_out) ], request [ R cf ]) ]);
                    Set (x, K 0); Set (bad, K 0) ]
                  @ field ~within:(150 * bit) ()
                  @ [ If (Op (Ne, R b, R cf), [ Set (bad, K 1) ], []); If (eeprom, [ Goto "Eeprom" ], []) ]
                  @ into sf
                  @ [ If (is 1, [ Goto "Abm" ], []); If (is 2, [ Goto "Enid" ], []) ]
                  @ three abs abs_hi
                  @ [ If (is 3, [], [ Goto "Crc" ]) ] @ into enid @ three abm abm_hi @ into almc @ [ Goto "Crc" ] };
              { name = "Abm"; body = three abm abm_hi @ [ Goto "Crc" ] };
              { name = "Enid"; body = into enid @ [ Goto "Crc" ] };
              { name = "Eeprom"; body = into adf @ into edf };
              { name = "Crc";
                body =
                  field ()
                  @ [ Abort (`Port rx); If (Op (Ne, R x, K 0), [ End (Some 2) ], []); If (R bad, [ End (Some 1) ], []);
                      If (Op (And, Op (Xor, eeprom, K 1), Op (Ne, Ext (R sf, 6, 2), K 0)), [ End (Some 4) ], []); End None ] };
              { name = "Timeout"; body = [ Abort (`Port rx); End (Some 0) ] } ] } ])

let all = [ ("tamagawa_master", tamagawa_master, []) ]
