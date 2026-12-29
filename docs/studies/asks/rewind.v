// Channel take / rewind (sketch, for area): per channel a take cursor rd
// beside bchan's head. A thread POP in take mode reads base + rd and moves
// rd; the thread's has_data is tail != rd (or full and rd == head);
// MARK: take := 1, rd := head; COMMIT: head := rd, take := 0; REWIND:
// rd := head, take := 0. Room stays from head (taken words still hold
// their place). C = 8 channels, 11-bit pointers (sizes to 2047).
module rewind #(parameter C = 8, W = 11) (
  input clock, input reset,
  input op_v, input [1:0] op, input [2:0] ch,   // 0 MARK, 1 COMMIT, 2 REWIND
  input t_pop, input [2:0] t_ch,
  input [C*W-1:0] head, input [C*W-1:0] tail, input [C*W-1:0] size, input [C-1:0] full,
  output [C*W-1:0] head_new, output [C-1:0] head_we,
  output [C-1:0] has_data_t, output [W-1:0] t_off);
  reg [W-1:0] rd [0:C-1];
  reg [C-1:0] take;
  integer k;
  always @(posedge clock)
    if (reset) begin take <= 0; for (k = 0; k < C; k = k + 1) rd[k] <= 0; end
    else for (k = 0; k < C; k = k + 1) begin
      if (op_v && ch == k && op == 0) begin take[k] <= 1; rd[k] <= head[k*W +: W]; end
      else if (op_v && ch == k && (op == 1 || op == 2)) begin take[k] <= 0; if (op == 2) rd[k] <= head[k*W +: W]; end
      else if (t_pop && t_ch == k && take[k]) rd[k] <= (rd[k] + 1 == size[k*W +: W]) ? 0 : rd[k] + 1;
    end
  genvar c;
  generate for (c = 0; c < C; c = c + 1) begin : g
    assign has_data_t[c] = take[c] ? (rd[c] != tail[c*W +: W] || (full[c] && rd[c] == head[c*W +: W])) : (head[c*W +: W] != tail[c*W +: W] || full[c]);
    assign head_new[c*W +: W] = rd[c];
    assign head_we[c] = op_v && ch == c && op == 1;
  end endgenerate
  assign t_off = take[t_ch] ? rd[t_ch] : head[t_ch*W +: W];
endmodule
