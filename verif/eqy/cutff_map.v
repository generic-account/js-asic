// techmap: every single-bit yosys flop -> CUTFF with normalised pins.
// Run after dffunmap (no enables / sync resets left) and simplemap.
(* techmap_celltype = "$_DFF_P_" *)
module map_p (input D, C, output Q);
  CUTFF #(.RV(1'b0)) _TECHMAP_REPLACE_ (.Q(Q), .D(D), .C(C), .R(1'b0));
endmodule
(* techmap_celltype = "$_DFF_N_" *)
module map_n (input D, C, output Q);
  CUTFF #(.RV(1'b0)) _TECHMAP_REPLACE_ (.Q(Q), .D(D), .C(~C), .R(1'b0));
endmodule
(* techmap_celltype = "$_DFF_PP0_" *)
module map_pp0 (input D, C, R, output Q);
  CUTFF #(.RV(1'b0)) _TECHMAP_REPLACE_ (.Q(Q), .D(D), .C(C), .R(R));
endmodule
(* techmap_celltype = "$_DFF_PN0_" *)
module map_pn0 (input D, C, R, output Q);
  CUTFF #(.RV(1'b0)) _TECHMAP_REPLACE_ (.Q(Q), .D(D), .C(C), .R(~R));
endmodule
(* techmap_celltype = "$_DFF_PP1_" *)
module map_pp1 (input D, C, R, output Q);
  CUTFF #(.RV(1'b1)) _TECHMAP_REPLACE_ (.Q(Q), .D(D), .C(C), .R(R));
endmodule
(* techmap_celltype = "$_DFF_PN1_" *)
module map_pn1 (input D, C, R, output Q);
  CUTFF #(.RV(1'b1)) _TECHMAP_REPLACE_ (.Q(Q), .D(D), .C(C), .R(~R));
endmodule
(* techmap_celltype = "$_DFF_NP0_" *)
module map_np0 (input D, C, R, output Q);
  CUTFF #(.RV(1'b0)) _TECHMAP_REPLACE_ (.Q(Q), .D(D), .C(~C), .R(R));
endmodule
(* techmap_celltype = "$_DFF_NN0_" *)
module map_nn0 (input D, C, R, output Q);
  CUTFF #(.RV(1'b0)) _TECHMAP_REPLACE_ (.Q(Q), .D(D), .C(~C), .R(~R));
endmodule
(* techmap_celltype = "$_DFF_NP1_" *)
module map_np1 (input D, C, R, output Q);
  CUTFF #(.RV(1'b1)) _TECHMAP_REPLACE_ (.Q(Q), .D(D), .C(~C), .R(R));
endmodule
(* techmap_celltype = "$_DFF_NN1_" *)
module map_nn1 (input D, C, R, output Q);
  CUTFF #(.RV(1'b1)) _TECHMAP_REPLACE_ (.Q(Q), .D(D), .C(~C), .R(~R));
endmodule