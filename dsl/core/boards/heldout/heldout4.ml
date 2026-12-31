(* Held-out set 4: its protocols' core boards, (old process name, make, min_period) *)
let protocols = [ ("hx711", Hx711.all); ("psx", Psx.all); ("irda", Irda.all); ("hdq", Hdq.all); ("sirc", Sirc.all); ("x10", X10.all); ("hart", Hart.all); ("iso7816", Iso7816.all); ("dpaux", Dpaux.all); ("ltc", Ltc.all); ("pocsag", Pocsag.all); ("loconet", Loconet.all); ("bacnet", Bacnet.all); ("peci", Peci.all); ("cppm", Cppm.all); ("asi", Asi.all) ]
let all = List.concat_map snd protocols
