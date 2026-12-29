// behavioural models of the three IHP CMOS5L cells bchip instantiates
// (sg13cmos5l_stdcell.v semantics, no timing): for yosys structural checks
module sg13cmos5l_and2_1 (output X, input A, input B); assign X = A & B; endmodule
module sg13cmos5l_dlhrq_1 (output reg Q, input D, input GATE, input RESET_B);
  always @* if (!RESET_B) Q = 1'b0; else if (GATE) Q = D;
endmodule
module sg13cmos5l_dllrq_1 (output reg Q, input D, input GATE_N, input RESET_B);
  always @* if (!RESET_B) Q = 1'b0; else if (!GATE_N) Q = D;
endmodule
