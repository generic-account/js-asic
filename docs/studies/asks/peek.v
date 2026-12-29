// POP peek (sketch, for area; lang-ext ask 2, freeze.md F9): a thread POP
// with the peek flag reads base + (head + i mod size) without moving head;
// has_data for it is count > i. One adder, a wrap compare and the count
// compare, shared by all channels (the selected channel's fields come
// muxed from bchan, as t_addr's do today).
module peek #(parameter W = 11) (
  input peek, input [W-1:0] i, input [W-1:0] head, input [W-1:0] size, input [W-1:0] count,
  input [9:0] base,
  output [9:0] addr, output ok);
  wire [W:0] s = head + i;
  wire [W:0] r = (s >= size) ? s - size : s;
  assign addr = base + (peek ? r[9:0] : head[9:0]);
  assign ok = peek ? (count > i) : (count != 0);
endmodule
