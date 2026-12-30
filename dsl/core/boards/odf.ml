(* dsl/interp/test/t_paths.ml's od_fall pair (test "od_fall") in the
   core: an open-drain clock we drive, sampled on its fall (PS/2's device
   side), and a reader clocked by it. Host names: param nb, var rr, FIFO
   gotf (to the host), pins oc od / cc dd, transactions odf_send /
   odf_receive. MSB first, t_low 100, t_high 100, t_hold 3 (phases a thread can follow).

   The sender by F11 (docs/arch.md section 4, Lib_od.clocked_send): the
   clock its own port (segments), the data port clocked by the clock's
   net (the change t_hold after the rise), the high phase from the clock
   read high (an inhibit holds it), our fall t_high after that. *)
open Jscore
open Core
open Lib

let odf_sender () =
  let oc = pin "oc" and od = pin "od" in
  proc "odf_sender" [ (oc, `Od); (od, `Od) ] (fun () ->
      let nb = param "nb" 4 in
      let line = Lib_od.od_clock ~clock:oc ~sample:Fall ~low:100 ~high:100 ~hold:3 () in
      [ { tr_name = "odf_send"; blocks = Lib_od.clocked_send line ~data:od ~msb:true ~pre:"s" [ F (nb, 4) ] [] } ])

let odf_receiver () =
  let cc = pin "cc" and dd = pin "dd" in
  proc "odf_receiver" [ (cc, `In); (dd, `In) ] (fun () ->
      let rr = var "rr" 4 in
      let gotf = chan ~to_host:true "gotf" in
      [ { tr_name = "odf_receive";
          blocks =
            [ { name = "r";
                body =
                  [ Config (dd, coder ~msb:true (Clock_in { clock = cc; sample = Fall; hold = 0 })); Put (dd, rx_word ~last:true 4, None); Get (dd, rr, 4);
                    Push (gotf, R rr) ] } ] } ])
