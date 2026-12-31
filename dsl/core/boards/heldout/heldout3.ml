(* Held-out set 3: its protocols' core boards, (old process name, make, min_period) *)
let protocols = [ ("snes", Snes.all); ("apa102", Apa102.all); ("midi", Midi.all); ("uart_flow", Uart_flow.all); ("psi5", Psi5.all); ("tm1637", Tm1637.all); ("i2s_tdm", I2s_tdm.all); ("onewire_od", Onewire_od.all); ("crsf", Crsf.all); ("oregon", Oregon.all); ("sbus2", Sbus2.all); ("tamagawa", Tamagawa.all); ("endat", Endat.all); ("swim", Swim.all); ("usb_pd", Usb_pd.all); ("rdm", Rdm.all) ]
let all = List.concat_map snd protocols
