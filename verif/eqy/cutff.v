// Cut-point cells for the equivalence check (blackboxes; never in silicon).
// CUTFF: one flop bit, normalised: rising-edge clock C, active-high async
// reset R, reset value RV. CUTD: a constant-register obligation (D only).
(* blackbox *)
module CUTFF (output Q, input D, input C, input R);
  parameter RV = 1'b0;
endmodule

(* blackbox *)
module CUTD (input D);
  parameter RV = 1'b0;
endmodule