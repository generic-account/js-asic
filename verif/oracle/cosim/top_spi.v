// Named wires for cocotbext-spi's SpiMaster; cosim.py's Bridge connects
// them to the interpreter's pins each 60 MHz cycle. No logic.
`timescale 1ns / 1ps
module top_spi;
  reg sclk = 1'b0;  // SpiMaster -> our target's sck (ui0)
  reg mosi = 1'b1;  // -> ui1
  reg cs = 1'b1;    // -> cs_n (ui2)
  reg miso = 1'b1;  // our target's miso (uio0, released = pulled up) -> SpiMaster
endmodule
