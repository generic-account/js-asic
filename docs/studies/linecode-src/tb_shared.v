// shared.v's sb_top (one bank, six ports at once) against the reference
// (coder.ml's shared_*.svec: the image's codes packed into the bank, each
// port its code and base, every port's events interleaved at random gaps,
// back to back included; RX cells flipped at random).
// iverilog -g2012 -DR=8 -o tb tb_shared.v shared.v coder.v cells_sim.v && vvp tb +vec=FILE
`timescale 1ns/1ps
`ifndef R
`define R 8
`endif
`ifndef TOP
`define TOP sb_top
`endif
module tb_shared;
  localparam N = 6;
  reg clock = 0, reset = 1;
  reg [N-1:0] cfg_we = 0; reg [5:0] cfg_x = 0; reg [15:0] wd = 0, wd_q = 0;
  reg [N-1:0] e_read = 0, fresh = 0, level = 0, tx = 0, raw = 0, d = 0, c = 0;
  wire [N-1:0] lvl, aux, take, bit_o, mis, need, stop;
  `TOP #(.N(N), .R(`R)) dut (.clock(clock), .reset(reset), .cfg_we(cfg_we), .cfg_x(cfg_x), .wd_q(wd_q),
    .e_read(e_read), .fresh(fresh), .level(level), .tx(tx), .raw(raw), .d(d), .c(c), .nets(4'b0),
    .lvl(lvl), .aux(aux), .take(take), .bit_o(bit_o), .mis(mis), .need(need), .stop(stop));
  always #5 clock = ~clock;
  always @(posedge clock) wd_q <= wd;
  integer f, r, t, p, a, b, i, now, errs, evs, rows, n_ev;
  integer ev_t [0:99999], ev_p [0:99999], ev_k [0:99999], ev_a [0:99999], ev_x [0:99999], ev_y [0:99999], ev_z [0:99999], ev_u [0:99999], ev_v [0:99999];
  reg [8*200:1] vec; reg [8*4:1] tag, kind;
  reg [N-1:0] chk_tx, chk_rx; reg [N-1:0] w_l, w_a, w_t, w_n, w_s, w_e, w_b, w_m;
  task step; begin @(posedge clock); #1; end endtask
  task check; integer q; begin
    for (q = 0; q < N; q = q + 1) begin
      if (chk_tx[q] && (lvl[q] !== w_l[q] || aux[q] !== w_a[q] || take[q] !== w_t[q] || need[q] !== w_n[q] || stop[q] !== w_s[q])) begin
        errs = errs + 1;
        if (errs < 10) $display("t %0d port %0d TX: lvl aux take need stop %b%b%b%b%b want %b%b%b%b%b", now, q,
          lvl[q], aux[q], take[q], need[q], stop[q], w_l[q], w_a[q], w_t[q], w_n[q], w_s[q]);
      end
      if (chk_rx[q] && (take[q] !== w_e[q] || (w_e[q] && bit_o[q] !== w_b[q]) || mis[q] !== w_m[q])) begin
        errs = errs + 1;
        if (errs < 10) $display("t %0d port %0d RX: emit bit mis %b%b%b want %b%b%b", now, q, take[q], bit_o[q], mis[q], w_e[q], w_b[q], w_m[q]);
      end
    end
  end endtask
  initial begin
    errs = 0; evs = 0; now = 0;
    if (!$value$plusargs("vec=%s", vec)) $finish;
    f = $fopen(vec, "r");
    step; step; reset = 0; step;
    r = $fscanf(f, "%s %d\n", tag, rows);
    // the bank and the ports' config (CFG writes: x16 + r from port 0, x15 per port), then the events
    n_ev = 0;
    while ($fscanf(f, "%s", tag) == 1) begin
      if (tag == "B" || tag == "P") begin
        r = $fscanf(f, "%d %h\n", a, b);
        if (tag == "B") begin cfg_we = 1; cfg_x = 16 + a; end else begin cfg_we = 1 << a; cfg_x = 15; end
        wd = b; step; cfg_we = 0; step; step;
      end else begin
        r = $fscanf(f, "%d %d %s", ev_t[n_ev], ev_p[n_ev], kind);
        ev_k[n_ev] = kind == "F" ? 0 : kind == "T" ? 1 : 2;
        if (kind == "F") r = $fscanf(f, "%d\n", ev_a[n_ev]);
        else if (kind == "T") r = $fscanf(f, "%d %d %d %d %d %d\n", ev_a[n_ev], ev_x[n_ev], ev_y[n_ev], ev_z[n_ev], ev_u[n_ev], ev_v[n_ev]);
        else r = $fscanf(f, "%d %d %d %d\n", ev_a[n_ev], ev_x[n_ev], ev_y[n_ev], ev_z[n_ev]);
        n_ev = n_ev + 1;
      end
    end
    // the events, cycle by cycle; all of a cycle applied together
    i = 0; now = 0;
    while (i < n_ev) begin
      while (i < n_ev && ev_t[i] == now) begin
        p = ev_p[i]; evs = evs + 1;
        if (ev_k[i] == 0) begin fresh[p] = 1; level[p] = ev_a[i]; end
        else if (ev_k[i] == 1) begin e_read[p] = 1; tx[p] = 1; d[p] = ev_a[i]; chk_tx[p] = 1;
          w_l[p] = ev_x[i]; w_a[p] = ev_y[i]; w_t[p] = ev_z[i]; w_n[p] = ev_u[i]; w_s[p] = ev_v[i]; end
        else begin e_read[p] = 1; tx[p] = 0; c[p] = ev_a[i]; chk_rx[p] = 1; w_e[p] = ev_x[i]; w_b[p] = ev_y[i]; w_m[p] = ev_z[i]; end
        i = i + 1;
      end
      #1 check;
      step; now = now + 1;
      e_read = 0; fresh = 0; chk_tx = 0; chk_rx = 0;
    end
    #1 check;
    $display("%0s: %0d events, %0d errors", vec, evs, errs);
    $finish;
  end
endmodule
