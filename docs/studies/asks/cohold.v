// Clock-out t_hold and stretching (sketch, for area; freeze.md F12): in co
// mode, (a) the data change comes h cycles after the clock's change edge
// (PS/2 device: data changes t_hold after the clock rises), an 8-bit h on
// the tick (x1 bits); (b) with cod, the clock's released phase counts only
// from the cycle its net reads high (I2C / SMBus target stretching). The
// added logic: the hold counter, the delayed change pulse, the stretch
// gate on the timer's enable. P ports.
module cohold #(parameter P = 1) (
  input clock, input reset,
  input [P-1:0] cfg_we, input [8:0] cfg,
  input [P-1:0] e_change, input [P-1:0] ck_rel, input [P-1:0] ck_net, input [P-1:0] tk,
  output [P-1:0] d_change, output [P-1:0] tmr_en);
  genvar p;
  generate for (p = 0; p < P; p = p + 1) begin : g
    reg [7:0] h, c; reg v, st;
    always @(posedge clock)
      if (reset) begin h <= 0; c <= 0; v <= 0; st <= 0; end
      else begin
        if (cfg_we[p]) begin h <= cfg[7:0]; st <= cfg[8]; end
        if (e_change[p] && h != 0) begin v <= 1; c <= h; end
        else if (v && tk[p]) begin if (c == 1) v <= 0; c <= c - 1; end
      end
    assign d_change[p] = (h == 0) ? e_change[p] : (v && tk[p] && c == 1);
    assign tmr_en[p] = ~(st && ck_rel[p] && !ck_net[p]);
  end endgenerate
endmodule
