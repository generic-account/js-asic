// Run-time delayed read on our clock (sketch, for area; heldout-3 gap 22,
// EnDat delay compensation, freeze.md F17): per port a 12-bit delay
// register (CFG) and a down counter: E_read comes dly cycles after the
// sample edge instead of at it; reads queue in a 2-bit shift of pending
// sample events when the delay exceeds a bit. P ports.
module rdly #(parameter P = 1, W = 12) (
  input clock, input reset,
  input [P-1:0] cfg_we, input [W-1:0] cfg_d,
  input [P-1:0] edge_read, output [P-1:0] e_read);
  genvar p;
  generate for (p = 0; p < P; p = p + 1) begin : g
    reg [W-1:0] d, c0, c1; reg v0, v1;
    always @(posedge clock)
      if (reset) begin d <= 0; c0 <= 0; c1 <= 0; v0 <= 0; v1 <= 0; end
      else begin
        if (cfg_we[p]) d <= cfg_d;
        if (v0 && c0 == 0) begin v0 <= v1; c0 <= c1; v1 <= 0; end
        else begin if (v0) c0 <= c0 - 1; if (v1) c1 <= c1 - 1; end
        if (edge_read[p]) begin if (!v0 || (v0 && c0 == 0 && !v1)) begin v0 <= 1; c0 <= d; end else begin v1 <= 1; c1 <= d; end end
      end
    assign e_read[p] = (d == 0) ? edge_read[p] : (v0 && c0 == 0);
  end endgenerate
endmodule
