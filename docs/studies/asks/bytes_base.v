// bytes.v's baseline: today's word pointers (W bits, wrap at size), no lanes
module bytes_base #(parameter C = 8, W = 11) (
  input clock, input reset,
  input t_push, input t_pop, input [2:0] t_ch, input h_push, input h_pop, input [2:0] h_ch,
  input [C*W-1:0] size,
  output [W-1:0] t_word, output [W-1:0] h_word);
  reg [W-1:0] hd [0:C-1];
  reg [W-1:0] tl [0:C-1];
  integer k;
  always @(posedge clock)
    if (reset) begin for (k = 0; k < C; k = k + 1) begin hd[k] <= 0; tl[k] <= 0; end end
    else for (k = 0; k < C; k = k + 1) begin
        if ((t_pop && t_ch == k) || (h_pop && h_ch == k)) hd[k] <= (hd[k] + 1 == size[k*W +: W]) ? 0 : hd[k] + 1;
        if ((t_push && t_ch == k) || (h_push && h_ch == k)) tl[k] <= (tl[k] + 1 == size[k*W +: W]) ? 0 : tl[k] + 1;
      end
  assign t_word = t_push ? tl[t_ch] : hd[t_ch];
  assign h_word = h_push ? tl[h_ch] : hd[h_ch];
endmodule
