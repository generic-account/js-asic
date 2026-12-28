// Byte rings (sketch, for area): per channel a bytes bit; its head and
// tail count bytes (one more bit each, 12), the SRAM word is base +
// ptr >> 1 and the byte lane ptr[0]: read data byte-selected (thread and
// host sides), writes through the macro's bit mask (2P 1024x16 _bm_). The
// added logic only: per channel the extra pointer bits and their
// increment/wrap against 2 * size, the lane muxes and the masks.
module bytes #(parameter C = 8, W = 11) (
  input clock, input reset,
  input cfg_we, input [2:0] cfg_ch, input cfg_bytes,
  input t_push, input t_pop, input [2:0] t_ch, input h_push, input h_pop, input [2:0] h_ch,
  input [C*W-1:0] size,
  input [15:0] t_rdata, input [15:0] h_rdata, input [7:0] t_wbyte, input [7:0] h_wbyte,
  output [7:0] t_byte, output [7:0] h_byte,
  output [15:0] t_wdata, output [15:0] t_mask, output [15:0] h_wdata, output [15:0] h_mask,
  output [W-1:0] t_word, output [W-1:0] h_word);
  reg [C-1:0] bm;
  reg [W:0] hd [0:C-1];
  reg [W:0] tl [0:C-1];
  integer k;
  always @(posedge clock)
    if (reset) begin bm <= 0; for (k = 0; k < C; k = k + 1) begin hd[k] <= 0; tl[k] <= 0; end end
    else begin
      if (cfg_we) bm[cfg_ch] <= cfg_bytes;
      for (k = 0; k < C; k = k + 1) begin
        if ((t_pop && t_ch == k) || (h_pop && h_ch == k)) hd[k] <= (hd[k] + 1 == {size[k*W +: W], 1'b0}) ? 0 : hd[k] + 1;
        if ((t_push && t_ch == k) || (h_push && h_ch == k)) tl[k] <= (tl[k] + 1 == {size[k*W +: W], 1'b0}) ? 0 : tl[k] + 1;
      end
    end
  wire [W:0] tp = t_push ? tl[t_ch] : hd[t_ch];
  wire [W:0] hp = h_push ? tl[h_ch] : hd[h_ch];
  assign t_word = bm[t_ch] ? tp[W:1] : tp[W-1:0];
  assign h_word = bm[h_ch] ? hp[W:1] : hp[W-1:0];
  assign t_byte = (bm[t_ch] && tp[0]) ? t_rdata[15:8] : t_rdata[7:0];
  assign h_byte = (bm[h_ch] && hp[0]) ? h_rdata[15:8] : h_rdata[7:0];
  assign t_wdata = {t_wbyte, t_wbyte};
  assign h_wdata = {h_wbyte, h_wbyte};
  assign t_mask = !bm[t_ch] ? 16'hffff : (tp[0] ? 16'hff00 : 16'h00ff);
  assign h_mask = !bm[h_ch] ? 16'hffff : (hp[0] ? 16'hff00 : 16'h00ff);
endmodule
