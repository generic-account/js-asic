// techmap for the combinational IHP cells the RTL instantiates by name
// (the clock-gate and2 next to each dllrq latch). Written from the cell's
// liberty function (X = A & B), applied to the gold side after the FSM pass
// (synthesis sees these instances as blackboxes too).
(* techmap_celltype = "sg13cmos5l_and2_1" *)
module map_and2_1 (input A, B, output X);
  assign X = A & B;
endmodule