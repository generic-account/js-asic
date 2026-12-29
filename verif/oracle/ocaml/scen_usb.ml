(* USB low speed (dsl/fanout/usb_ls.ml) against t_fanout_misc.ml's host
   model, as the board test, with random data: a bus reset, a SETUP with 8
   random bytes (ACKed), an IN on EP0 with 0..8 random bytes queued (DATA1,
   ACKed by the host), then an IN on EP1 with 0..8 bytes queued (DATA0,
   ACKed) or none (NAK). The chip is stepped without a bench: the tap
   records its pins (D+ uio0, D- uio1). The Python side decodes them with
   sigrok's usb_signalling + usb_packet. *)
open Protodsl
open Harness
module I = Interp
module M = T_fanout_misc
module B = Hardcaml.Bits

let in_word bytes =
  let n = List.length bytes in
  let v = List.fold_left (fun (acc, i) b -> (Int64.logor acc (Int64.shift_left (Int64.of_int b) (8 * i)), i + 1)) (0L, 0) bytes |> fst in
  B.concat_msb [ bits 4 n; B.of_int64 ~width:64 v ]

let usb st =
  let c = I.create (Proto.ir Usb_ls.usb_ls_board) in
  let d = "usb_device" in
  let setup = Scen.bytes st 8 in
  let ep0 = Scen.bytes st (Scen.int_in st 0 8) in
  let ep1 = if Random.State.bool st then Some (Scen.bytes st (Scen.int_in st 0 8)) else None in
  ignore (I.push c d "ep0_in" (in_word ep0));
  Option.iter (fun b -> ignore (I.push c d "ep1_in" (in_word b))) ep1;
  I.start c d "serve";
  let rx = M.Rx (400, fun _ -> ()) in
  let reset = List.init 15 (fun _ -> M.usb_se0) in
  let tail =
    match ep1 with
    | Some _ -> [ M.Tx (M.usb_states (M.token 0x9 ~addr:0 ~endp:1)); rx; M.Gap 120; M.Tx (M.usb_states (M.handshake_pkt 0x2)); M.Gap 1000 ]
    | None -> [ M.Tx (M.usb_states (M.token 0x9 ~addr:0 ~endp:1)); rx; M.Gap 1000 ]
  in
  let h =
    {
      M.stages =
        [ M.Gap 100; Tx reset; Gap 400; Tx (M.usb_states (M.token 0xD ~addr:0 ~endp:0)); Gap 160; Tx (M.usb_states (M.data_pkt 0x3 setup)); rx;
          Gap 400; Tx (M.usb_states (M.token 0x9 ~addr:0 ~endp:0)); rx; Gap 120; Tx (M.usb_states (M.handshake_pkt 0x2)); Gap 400 ]
        @ tail;
      since = 0;
      sop = -1;
      states = [];
      se0_at = -1;
      trans = [];
      prev = M.usb_j;
    }
  in
  let conflicts = M.usb_run c h ~cycles:30_000 in
  Tap.notef "conflicts" "%d" conflicts;
  Tap.notef "ep1" "%s" (match ep1 with Some _ -> "data" | None -> "none");
  ignore (drain c d "events");
  ignore (drain c d "out_bytes")

let () = Scen.register "usb_ls" usb
