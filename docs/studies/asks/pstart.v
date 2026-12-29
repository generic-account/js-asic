// Port start event + start stamp (sketch, for area; lang-ext ask 6,
// freeze.md F8): per port, the tbase of the current item's first E_change
// (an es / hunt / ck word: the cycle the other side's start was seen), a
// sticky started bit as a WAIT / ~on source, both read by PSTAT / IN on a
// pseudo-port. P ports.
module pstart #(parameter P = 1) (
  input clock, input reset,
  input [15:0] tbase, input [P-1:0] first_change, input [P-1:0] clr,
  output [P-1:0] started, output [P*16-1:0] stamp);
  genvar p;
  generate for (p = 0; p < P; p = p + 1) begin : g
    reg s; reg [15:0] st;
    always @(posedge clock)
      if (reset) begin s <= 0; st <= 0; end
      else begin
        if (first_change[p]) begin s <= 1; st <= tbase; end
        else if (clr[p]) s <= 0;
      end
    assign started[p] = s; assign stamp[p*16 +: 16] = st;
  end endgenerate
endmodule
