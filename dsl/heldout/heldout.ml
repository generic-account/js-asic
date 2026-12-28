(* The held-out benches, for test_heldout.exe and the copy in e2e/test_ext;
   their programs (each built as its benches build it), for the copy in
   xcheck/ext (which does not run these benches: they take minutes); and
   their processes, for barrel_check.exe. *)
let tests = T_mdb.tests @ T_sdi12.tests @ T_dht22.tests @ T_pt2262.tests @ T_knx.tests

let processes =
  [ ("mdb_vmc", Mdb.mdb_vmc); ("mdb_peripheral", Mdb.mdb_peripheral); ("sdi12 recorder", Sdi12.recorder); ("sdi12 sensor", Sdi12.sensor);
    ("dht22_host", Dht22.dht22_host); ("dht22_sensor", Dht22.dht22_sensor);
    ("encoder_rf_a", Pt2262.E1.proc); ("encoder_rf_b", Pt2262.E2.proc); ("encoder_rf_c", Pt2262.E3.proc); ("pt2262 sym_decoder", Pt2262.sym_decoder); ("pt2262 decoder (v1)", Pt2262.decoder); ("knx_device", Knx.knx_device) ]

let programs = [ T_mdb.pv; T_mdb.pp; T_sdi12.prog; T_dht22.ph; T_dht22.ps; T_pt2262.pe; T_pt2262.ps; T_pt2262.pa; T_knx.prog ]
