// Named wires for the cocotbext-uart models; cosim.py's Bridge connects
// them to the interpreter's pins each 60 MHz cycle. No logic.
`timescale 1ns / 1ps
module top_uart;
  reg uart_rx = 1'b1;  // UartSource -> our receiver (ui0)
  reg uart_tx = 1'b1;  // our transmitter (uo0) -> UartSink
endmodule
