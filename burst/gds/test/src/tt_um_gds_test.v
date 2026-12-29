`default_nettype none
// Flow smoke test for burst/gds: an 8-bit counter on a TT 1x1 tile.
module tt_um_gds_test (
    input  wire [7:0] ui_in, output wire [7:0] uo_out,
    input  wire [7:0] uio_in, output wire [7:0] uio_out, output wire [7:0] uio_oe,
    input  wire ena, input wire clk, input wire rst_n);
  reg [7:0] q;
  always @(posedge clk) if (!rst_n) q <= 8'd0; else q <= q + ui_in;
  assign uo_out = q;
  assign uio_out = q ^ uio_in;
  assign uio_oe = 8'hff;
  wire _unused = &{ena, 1'b0};
endmodule
