// coder.v against the reference (coder.ml's vectors, one file a code):
// iverilog -o tb tb.v coder.v cells_sim.v && vvp tb +vec=FILE
`timescale 1ns/1ps
module tb;
  reg clock = 0, reset = 1;
  reg cfg_we = 0; reg [4:0] cfg_x = 0; reg [15:0] wd = 0, wd_q = 0;
  reg e_change = 0, e_read = 0, fresh = 0, level = 0, match = 0, tx = 0, raw = 0, d = 0, c = 0;
  wire lvl, aux, aux_on, take, bit_o, mis, need, stop;
  coder #(.S(8), .Z(1), .CAR(1)) dut (.clock(clock), .reset(reset), .cfg_we(cfg_we), .cfg_x(cfg_x), .wd_q(wd_q),
    .e_change(e_change), .e_read(e_read), .fresh(fresh), .level(level), .match(match), .tx(tx), .raw(raw), .d(d), .c(c),
    .nets(4'b0), .lvl(lvl), .aux(aux), .aux_on(aux_on), .take(take), .bit_o(bit_o), .mis(mis), .need(need), .stop(stop));
  always #5 clock = ~clock;
  always @(posedge clock) wd_q <= wd; // the bus one cycle late (tport's wd_q)
  integer f, r, a, b, x, y, z, w, errs, cells, phase;
  reg [8*200:1] vec; reg [8*4:1] tag;
  task step; begin @(posedge clock); #1; end endtask
  initial begin
    errs = 0; cells = 0; phase = 0;
    if (!$value$plusargs("vec=%s", vec)) $finish;
    f = $fopen(vec, "r");
    step; step; reset = 0; step;
    while (!$feof(f)) begin
      r = $fscanf(f, "%s", tag);
      if (r == 1) begin
        if (tag == "C") begin
          r = $fscanf(f, "%d %h\n", a, b);
          cfg_x = a; wd = b; cfg_we = 1; step; cfg_we = 0; step; step;
        end else if (tag == "F") begin
          phase = phase + 1; tx = (phase == 1);
          fresh = 1; level = 0; step; fresh = 0;
        end else if (tag == "T") begin
          r = $fscanf(f, "%d %d %d %d\n", a, x, y, z);
          d = a; #1;
          if (lvl !== x || take !== z) begin errs = errs + 1; $display("TX cell %0d: lvl %b take %b, want %0d %0d", cells, lvl, take, x, z); end
          e_change = 1; step; e_change = 0;
          if (aux_on && aux !== y) begin errs = errs + 1; $display("TX cell %0d: aux %b want %0d", cells, aux, y); end
          e_read = 1; step; e_read = 0; cells = cells + 1;
        end else if (tag == "R") begin
          r = $fscanf(f, "%d %d %d %d\n", a, x, y, w);
          c = a; #1;
          if (take !== x || (x && bit_o !== y)) begin errs = errs + 1; $display("RX cell %0d: emit %b bit %b, want %0d %0d", cells, take, bit_o, x, y); end
          e_read = 1; #1;
          if (mis !== w) begin errs = errs + 1; $display("RX cell %0d: mis %b want %0d", cells, mis, w); end
          step; e_read = 0; cells = cells + 1;
        end
      end
    end
    $display("%0s: %0d cells, %0d errors", vec, cells, errs);
    $finish;
  end
endmodule
