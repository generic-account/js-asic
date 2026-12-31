(* FlexRay (flexray.ml) for the core bench (r5, set 1): the same board;
   flexray_core_test.ml expects FlexRay's own FES after the chip-coded
   frame too (the core sends it; the old DSL's chars framing did not, so
   the old interpreter fails those two checks: informative). *)
include Flexray

let programs = [ ("flexray_core", flexray_board) ]
