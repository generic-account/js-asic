// Trivial properties so the formal pipeline exists.
module props (
    input wire [7:0] ui_in,
    input wire [7:0] uio_in,
    input wire       ena,
    input wire       clk,
    input wire       rst_n
);
  wire [7:0] uo_out, uio_out, uio_oe;
  tt_um_generic_account_js_asic dut (.*);

  reg past_valid = 0;
  always @(posedge clk) begin
    past_valid <= 1;
    assert (uio_oe == 0 && uio_out == 0);
    if (past_valid && !$past(rst_n)) assert (uo_out == 0);
  end
endmodule
