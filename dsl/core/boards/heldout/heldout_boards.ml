(* The held-out protocols' core versions (docs/studies/heldout-5.md), by
   the old process's name (registry.ml takes them as its other boards):
   (name, make, min_period), one list a set (heldoutN.ml). Module names
   here share the boards library's namespace: a held-out board whose
   name an existing board has takes a suffix (smbus_pec, ...). *)
let all = Heldout1.all @ Heldout2.all @ Heldout3.all @ Heldout4.all
