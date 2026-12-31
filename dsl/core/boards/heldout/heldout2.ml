(* Held-out set 2: its protocols' core boards, (old process name, make, min_period) *)
let protocols = [ ("microwire", Microwire.all); ("dht22", Dht22.all); ("rc5", Rc5.all); ("hd44780", Hd44780.all); ("quad_enc", Quad_enc.all); ("rffe", Rffe.all); ("pdm", Pdm.all); ("cbm_iec", Cbm_iec.all); ("mdb", Mdb.all); ("sdi12", Sdi12.all); ("knx_tp1", Knx_tp1.all); ("pt2262", Pt2262.all); ("profibus", Profibus.all); ("iolink", Iolink.all); ("cjtag", Cjtag.all) ]
let all = List.concat_map snd protocols
