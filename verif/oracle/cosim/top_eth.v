// A named wire for the 10BASE-T stimulus; cosim.py's Bridge connects it to
// our receiver's rd (ui0) each 60 MHz cycle. No logic.
`timescale 1ns / 1ps
module top_eth;
  reg eth_rd = 1'b1;  // idle high, as A's td on the board
endmodule
