// data1p's 1-deep pending host write as built (the baseline for hostq.v).
module hostq_base #(parameter AW = 10, DW = 16) (
  input clock, input reset,
  input h_wr, input h_push, input [AW-1:0] h_waddr, input [DW-1:0] h_wdata,
  input service,
  output pend, output w_push, output [AW-1:0] w_addr, output [DW-1:0] w_data);
  reg [AW+DW:0] e0; reg v0;
  always @(posedge clock)
    if (reset) begin v0 <= 0; e0 <= 0; end
    else begin
      if (h_wr) e0 <= {h_push, h_waddr, h_wdata};
      v0 <= h_wr | (v0 & ~service);
    end
  assign pend = v0;
  assign {w_push, w_addr, w_data} = e0;
endmodule
