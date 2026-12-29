// Condition-unit counter cascade (sketch, for area; freeze.md F10): the
// tick select's spare code ts = 3 (today 256, as ts = 2) makes counter
// entry e count the wraps of entry e-1 (its counter at all ones on its own
// tick), so two entries hold 2^24 ticks (4.8 min at u = 256 over two
// 12-bit counters). Both restart as their own f's run breaks (the compiler
// puts one LUT on both), as today. The added logic only: per entry the
// wrap detect, the select on the tick and the carry pulse out.
module cascade #(parameter E = 4, CB = 12) (
  input [E*CB-1:0] cnt, input [E-1:0] tk_own, input [E*2-1:0] ts, input [E-1:0] run,
  output [E-1:0] tk, output [E-1:0] wrap);
  genvar e;
  generate for (e = 0; e < E; e = e + 1) begin : g
    assign wrap[e] = run[e] && tk[e] && &cnt[e*CB +: CB];
    if (e == 0) assign tk[e] = tk_own[e];
    else assign tk[e] = (ts[e*2 +: 2] == 2'd3) ? wrap[e-1] : tk_own[e];
  end endgenerate
endmodule
