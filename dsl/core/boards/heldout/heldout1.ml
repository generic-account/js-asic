(* Held-out set 1: its protocols' core boards, (old process name, make, min_period) *)
let protocols = [ ("arinc429", Arinc429.all); ("dcc", Dcc.all); ("flexray", Flexray.all); ("joybus", Joybus.all); ("mil1553", Mil1553.all); ("ps2kbd", Ps2kbd.all); ("qspi_dtr", Qspi_dtr.all); ("spdif", Spdif.all); ("sbus", Sbus.all); ("smbus_s1", Smbus_s1.all); ("updi", Updi.all); ("spacewire_s1", Spacewire_s1.all); ("i3c_s1", I3c_s1.all) ]
let all = List.concat_map snd protocols
