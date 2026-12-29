// Behavioural models of the two latch cells coder.v instantiates (simulation only).
module sg13cmos5l_dlhrq_1 (input D, input GATE, input RESET_B, output reg Q);
  always @* if (!RESET_B) Q = 1'b0; else if (GATE) Q = D;
endmodule
module sg13cmos5l_dllrq_1 (input D, input GATE_N, input RESET_B, output reg Q);
  always @* if (!RESET_B) Q = 1'b0; else if (!GATE_N) Q = D;
endmodule
