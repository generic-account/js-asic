module harness_host_spi(input wire clock, clear, sclk, cs_n, mosi,
                        input wire [7:0] bus_rdata);
  wire ok;
  host_spi_props dut (.*);
  reg started = 0;
  always @(posedge clock) begin
    started <= 1;
    if (!started) assume(clear);
    else assert(ok);
  end
endmodule
