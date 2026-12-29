// A result register apart from the item buffer (sketch, for area;
// freeze.md F5): today a keep word's result takes the port's one item
// buffer in its last bit (txr = 0 there, and behind a 1-bit repeating RX
// word for good), so no item can be queued behind it. With its own
// d-bit result register and valid bit the buffer stays free. P ports.
module resbuf #(parameter P = 1, D = 16) (
  input clock, input reset,
  input [P-1:0] dep, input [P*D-1:0] sr, input [P-1:0] rd,
  output [P-1:0] rxv, output [P*D-1:0] q, output [P-1:0] over);
  genvar p;
  generate for (p = 0; p < P; p = p + 1) begin : g
    reg [D-1:0] r; reg v, o;
    always @(posedge clock)
      if (reset) begin r <= 0; v <= 0; o <= 0; end
      else begin
        if (dep[p] && (!v || rd[p])) begin r <= sr[p*D +: D]; v <= 1; end
        else if (rd[p]) v <= 0;
        if (dep[p] && v && !rd[p]) o <= 1;
      end
    assign rxv[p] = v; assign q[p*D +: D] = r; assign over[p] = o;
  end endgenerate
endmodule
