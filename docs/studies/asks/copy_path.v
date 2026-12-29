// The copy path's added logic (sketch, for area): E entries, each
// {en, inv, dst[4:0], src[4:0]} set by the host (reg bus write of 2 bytes),
// over the 20 port pins. Source: the port pins' synchronised inputs (or a
// port's drive), one more register (the 3-cycle latency of the DSL's copy).
// Output per port pin: the port's drive if it drives (oe), else the copy
// entry's value if one names it, else as today.
module copy_path #(parameter E = 2, P = 20) (
  input clock, input reset,
  input we, input [3:0] waddr, input [7:0] wdata,
  input [P-1:0] in_sync, input [P-1:0] port_val, input [P-1:0] port_oe, input [P-1:0] drv_sel,
  output [P-1:0] pin_val, output [P-1:0] pin_oe);
  reg [11:0] ent [0:E-1];
  reg [E-1:0] q;
  integer k;
  always @(posedge clock) begin
    if (reset) for (k = 0; k < E; k = k + 1) ent[k] <= 0;
    else if (we && waddr[3:1] < E) begin
      if (waddr[0]) ent[waddr[3:1]][11:8] <= wdata[3:0]; else ent[waddr[3:1]][7:0] <= wdata;
    end
    for (k = 0; k < E; k = k + 1) begin
      // source: the pin's input, or the port's drive when it drives
      q[k] <= ((drv_sel[ent[k][4:0]] ? port_val[ent[k][4:0]] : in_sync[ent[k][4:0]]) ^ ent[k][10]);
    end
  end
  genvar p;
  generate for (p = 0; p < P; p = p + 1) begin : g
    reg hit; reg v;
    integer j;
    always @* begin hit = 0; v = 0;
      for (j = 0; j < E; j = j + 1) if (ent[j][11] && ent[j][9:5] == p) begin hit = 1; v = q[j]; end
    end
    assign pin_val[p] = port_oe[p] ? port_val[p] : v;
    assign pin_oe[p] = port_oe[p] | hit;
  end endgenerate
endmodule
