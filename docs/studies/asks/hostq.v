// Host write queue, 2 deep (sketch, for area; freeze.md F3): data1p's
// 1-deep pending write (push bit, 10-bit word, 16-bit data) becomes a
// 2-entry FIFO, so a write made while one is pending queues instead of
// replacing it. The added logic: the second entry, the FIFO control and
// the full flag the host can read.
module hostq #(parameter AW = 10, DW = 16) (
  input clock, input reset,
  input h_wr, input h_push, input [AW-1:0] h_waddr, input [DW-1:0] h_wdata,
  input service,
  output pend, output full, output w_push, output [AW-1:0] w_addr, output [DW-1:0] w_data);
  reg [AW+DW:0] e0, e1; reg v0, v1;
  always @(posedge clock)
    if (reset) begin v0 <= 0; v1 <= 0; e0 <= 0; e1 <= 0; end
    else begin
      if (service) begin
        if (v1) begin e0 <= e1; v1 <= h_wr; if (h_wr) e1 <= {h_push, h_waddr, h_wdata}; end
        else if (h_wr) e0 <= {h_push, h_waddr, h_wdata}; else v0 <= 0;
      end else if (h_wr) begin
        if (!v0) begin e0 <= {h_push, h_waddr, h_wdata}; v0 <= 1; end
        else if (!v1) begin e1 <= {h_push, h_waddr, h_wdata}; v1 <= 1; end
      end
    end
  assign pend = v0; assign full = v1;
  assign {w_push, w_addr, w_data} = e0;
endmodule
