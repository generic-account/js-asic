// Named wires for the cocotbext-i2c models; cosim.py's Bridge resolves the
// open-drain bus (model's *_o AND the chip's drive, pull-up) each cycle
// and writes it to sda/scl. No logic.
`timescale 1ns / 1ps
module top_i2c;
  reg sda = 1'b1, scl = 1'b1;      // the bus, as the models see it
  reg sda_o = 1'b1, scl_o = 1'b1;  // the models' drive (0 pulls low)
endmodule
