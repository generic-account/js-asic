// FIFO-room threshold (sketch, for area; docs/studies/freeze.md F7): per
// channel a host-written threshold and a flag room >= thr, a condition-unit
// / WAIT source beside has_room (UART RTS hysteresis: has_room ~words:4).
// L = 1: the threshold is 2^k (k 4 bits: 1..2^15), the flag compares
// against a decoded power of two; L = 0: an 11-bit threshold register and
// a full comparator; L = 2: the flag is count < thr, an 11-bit register
// and a comparator on bchan's count (no subtractor: the compiler writes
// thr = size - words + 1, so the flag is "room >= words"). count and size
// are bchan's (count derived there). C channels carry it.
module thresh #(parameter C = 8, W = 11, L = 1) (
  input clock, input reset,
  input we, input [2:0] wch, input [10:0] wdata,
  input [C*W-1:0] count, input [C*W-1:0] size,
  output [C-1:0] room_thr);
  genvar c;
  generate for (c = 0; c < C; c = c + 1) begin : g
    wire [W-1:0] room = size[c*W +: W] - count[c*W +: W];
    if (L == 2) begin
      reg [W-1:0] t;
      always @(posedge clock) if (reset) t <= 0; else if (we && wch == c) t <= wdata[W-1:0];
      assign room_thr[c] = count[c*W +: W] < t;
    end else if (L == 1) begin
      reg [3:0] k;
      always @(posedge clock) if (reset) k <= 0; else if (we && wch == c) k <= wdata[3:0];
      assign room_thr[c] = (room >> k) != 0;
    end else begin
      reg [W-1:0] t;
      always @(posedge clock) if (reset) t <= 1; else if (we && wch == c) t <= wdata[W-1:0];
      assign room_thr[c] = room >= t;
    end
  end endgenerate
endmodule
