// tb_replay.v: replay an e2e stimulus (vcd2stim.py) into the silicon build
// of bchip (gen --top barrel: IHP latch / clock-gate cells, SRAM macros)
// and compare its pads with the Cyclesim (sim build) pads, cycle by cycle.
// +stim=FILE  +n=CYCLES  [+rand: every SRAM word random at time 0]
// Pads: an X anywhere on uo/uio_out/uio_oe is reported (X init: Icarus
// starts every reg, latch and SRAM word at X; only reset may clear them).
`timescale 1ns/1ps
module tb;
  reg [7:0] ui_in, uio_in; reg rst_n, clk, ena;
  wire [7:0] uo_out, uio_out, uio_oe;
  tt_um_generic_account_js_asic dut (.ui_in(ui_in), .uio_in(uio_in), .ena(ena), .clk(clk), .rst_n(rst_n),
    .uo_out(uo_out), .uio_out(uio_out), .uio_oe(uio_oe));
  integer fd, n, ncyc, r, mism [0:2], xs, first [0:2], seed, k;
  reg [7:0] a, b, c, d, e, f;
  reg [23:0] ref_ [0:2000000];
  reg [23:0] got [0:2000000];
  reg [8*256-1:0] stim, outf; integer fo;
  initial begin
    if (!$value$plusargs("stim=%s", stim)) $finish;
    if (!$value$plusargs("n=%d", ncyc)) ncyc = 1000000;
    seed = 1;
    ena = 1; clk = 0; rst_n = 1'bx; ui_in = 8'hxx; uio_in = 8'hxx;
    fd = $fopen(stim, "r");
    n = 0;
    while (!$feof(fd) && n < ncyc) begin
      r = $fscanf(fd, "%h %h %h %h %h %h\n", a, b, c, d, e, f);
      ref_[n] = {d, e, f};
      n = n + 1;
    end
    ncyc = n;
    #1;
`ifndef SIMBUILD
    if ($test$plusargs("rand")) begin
      for (k = 0; k < 1024; k = k + 1) begin
`ifdef ONE_PORT
        dut.data_sram.i_SRAM_1P_behavioral_bm_bist.memory[k] = $random(seed);
`else
        dut.data_sram.i_SRAM_2P_behavioral_bm_bist.mem_arr[k] = $random(seed);
`endif
        dut.prog_sram.i_SRAM_1P_behavioral_bm_bist.memory[k] = $random(seed);
      end
    end
`endif
    $fclose(fd);
    fd = $fopen(stim, "r");
    // +vcd=FILE: the whole chip (to look for X left inside after reset)
    if ($value$plusargs("vcd=%s", outf)) begin $dumpfile(outf); $dumpvars(0, dut); end
    xs = 0; mism[0] = 0; mism[1] = 0; mism[2] = 0; first[0] = -1; first[1] = -1; first[2] = -1;
    for (n = 0; n < ncyc; n = n + 1) begin
      r = $fscanf(fd, "%h %h %h %h %h %h\n", a, b, c, d, e, f);
      ui_in = a; uio_in = b; rst_n = c[0];
      #2 clk = 1;
      #3 got[n] = {uo_out, uio_out, uio_oe};
      if (n < 8 && $test$plusargs("changes")) $display("cycle %0d rst_n %b reset %b slot_ctr %h", n, rst_n, dut.reset, dut.slot_ctr);
      if (^got[n] === 1'bx) begin
        if (xs < 10) $display("X on pads at cycle %0d: uo %b uio_out %b uio_oe %b", n, uo_out, uio_out, uio_oe);
        xs = xs + 1;
      end
      #2 clk = 0;
      #3;
    end
    // alignment k: got[n] against ref_[n + k - 1]
    for (k = 0; k < 3; k = k + 1)
      for (n = 1; n < ncyc - 1; n = n + 1)
        if (got[n] !== ref_[n + k - 1]) begin
          if (first[k] < 0) first[k] = n;
          mism[k] = mism[k] + 1;
        end
    $display("cycles %0d  X-cycles %0d  mismatches at shift -1/0/+1: %0d %0d %0d (first %0d %0d %0d)",
      ncyc, xs, mism[0], mism[1], mism[2], first[0], first[1], first[2]);
    // +out=FILE: this run's pads, one line per cycle (to diff two builds)
    if ($value$plusargs("out=%s", outf)) begin
      fo = $fopen(outf, "w");
      for (n = 0; n < ncyc; n = n + 1) $fdisplay(fo, "%h", got[n]);
      $fclose(fo);
    end
    // the pad changes of both, for the report (+changes)
    if ($test$plusargs("changes"))
      for (n = 1; n < ncyc; n = n + 1) begin
        if (got[n] !== got[n-1]) $display("si  %0d uo %h uio %h oe %h", n, got[n][23:16], got[n][15:8], got[n][7:0]);
        if (ref_[n] !== ref_[n-1]) $display("ref %0d uo %h uio %h oe %h", n, ref_[n][23:16], ref_[n][15:8], ref_[n][7:0]);
      end
    $finish;
  end
endmodule
