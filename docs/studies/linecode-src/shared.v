// Shared line coders (docs/studies/linecode-2.md): prototypes of
// the designs compared there, for area and path (sharea.sh: yosys + abc,
// CMOS5L typ, the hw/barrel_area.sh method) and simulation (tb_eth.v,
// tb_shared.v against coder.ml's vectors).
//
// One coder semantics (coder.ml's tx_cell / rx_cell, linecode.md section
// 1), here as one combinational step, cstep, used by every design:
//   row = {end, e1, e0}, entry e = {n, t, z, y}; a port's config: din,
//   dout, inv, base (its code's first row in the bank), car / its net.
//   TX: x = kt ? y0 : d ^ (din & pl), kt = (y0 == y1) & (z0 == z1);
//   RX: c' = c ^ inv ^ (dout & pl), x = kr ? c' : (y1 == c'), kr = y0 == y1;
//   level = e_x.y ^ (dout & pl) ^ inv, aux = e_x.z ^ (dout & pl) ^ inv;
//   take (TX consume, RX emit) = e_x.t, bit = x ^ (din & pl),
//   mis = RX & kr & (c' != y0), next = e_x.n; need = ~kt, stop = need | end.
//   raw (or off): the cell is the data bit (din, dout, inv apply), aux its
//   complement, next = base.
// The designs differ only in who evaluates cstep and where the row comes
// from:
//   pp   one coder per port with its own table (linecode.md: coder.v)
//   sb   one shared bank of R rows; each port reads its row through its
//        own R:1 mux and steps itself (design a)
//   rr   shared bank; each port holds its current row in a row register;
//        D fetch datapaths refresh it, port p every N/D cycles (design a
//        with a barrel-style fetch: the per-port mux replaced by a register)
//   ce   shared bank and D coder engines (fetch + cstep), port p served
//        every N/D cycles; a port holds only its state and the next cell
//        (design b, the barrel insight taken whole)

// the row of state s: an R:1 mux (an array read)
module rowmux #(parameter R = 8, parameter SB = 3) (input [R*(2*(SB+3)+1)-1:0] rows, input [SB-1:0] s, output [2*(SB+3):0] row);
  localparam W = 2*(SB+3) + 1;
  wire [W-1:0] a [0:R-1];
  genvar r;
  generate for (r = 0; r < R; r = r + 1) begin : g assign a[r] = rows[r*W +: W]; end endgenerate
  assign row = (s < R) ? a[s] : {W{1'b0}};
endmodule

module cstep #(parameter SB = 3) (
  input [2*(SB+3):0] row, input tx, input bypass, input d, input c, input pl,
  input din, input dout, input inv, input [SB-1:0] base,
  output lvl, output aux, output take, output bit_o, output mis,
  output [SB-1:0] nxt, output need, output stop, output pl_n);
  localparam EW = SB + 3;
  wire [EW-1:0] e0 = row[EW-1:0], e1 = row[2*EW-1:EW];
  wire en = row[2*EW];
  wire y0 = e0[0], y1 = e1[0], z0 = e0[1], z1 = e1[1];
  wire kr = (y0 == y1), kt = kr & (z0 == z1);
  wire dp = d ^ (din & pl), op = dout & pl;
  wire cr = c ^ inv ^ op;
  wire xrx = cr ^ (~kr & ~y1), xtx = kt ? y0 : dp;
  wire x = tx ? xtx : xrx;
  wire [EW-1:0] e = x ? e1 : e0;
  wire lv = (bypass ? dp : e[0]) ^ op;
  assign lvl = lv ^ inv;
  assign aux = bypass ? ~(lv ^ inv) : (e[1] ^ op ^ inv);
  assign take = bypass | e[2];
  assign bit_o = (bypass ? cr : xrx) ^ (din & pl);
  assign mis = ~bypass & ~tx & kr & (y0 != cr);
  assign nxt = bypass ? base : e[EW-1:3];
  assign need = bypass | ~kt;
  assign stop = need | (~bypass & en);
  assign pl_n = tx ? lv : c ^ inv;
endmodule

// the bank: R rows of W bits, latches, a clock gate a row (tport's config
// scheme: they load the bus one cycle late, wd_q); written by CFG x16 + r
// from any port while every coded port is idle (the image's codes, packed)
// Z = 0: no aux bits (z reads 0); E = 0: no end bit (reads 0)
module bank #(parameter R = 8, parameter SB = 3, parameter Z = 1, parameter E = 1) (
  input clock, input reset, input cfg_we, input [5:0] cfg_x, input [15:0] wd_q,
  output [R*(2*(SB+3)+1)-1:0] rows);
  localparam W = 2*(SB+3) + 1, EW = SB + 3;
  wire rb = ~reset;
  genvar r, k;
  generate for (r = 0; r < R; r = r + 1) begin : rw
    wire en = cfg_we & (cfg_x == 16 + r);
    wire en_l; sg13cmos5l_dllrq_1 ge (.D(en), .GATE_N(clock), .RESET_B(rb), .Q(en_l));
    wire g = en_l & clock;
    for (k = 0; k < W; k = k + 1) begin : b
      if ((!Z && (k == 1 || k == EW + 1)) || (!E && k == W - 1)) begin : z assign rows[r*W + k] = 1'b0; end
      else begin : l sg13cmos5l_dlhrq_1 l (.D(wd_q[k]), .GATE(g), .RESET_B(rb), .Q(rows[r*W + k])); end
    end
  end endgenerate
endmodule

// a port's coder config (x15): 0 on, 1 din, 2 dout, 3 inv, 4 car, 6:5 its
// net, 8+: base
module ccfg #(parameter SB = 3, parameter CAR = 1) (
  input clock, input reset, input cfg_we, input [5:0] cfg_x, input [15:0] wd_q,
  output on, output din, output dout, output inv, output car, output [1:0] cnet, output [SB-1:0] base);
  wire rb = ~reset;
  wire en = cfg_we & (cfg_x == 15);
  wire en_l; sg13cmos5l_dllrq_1 ge (.D(en), .GATE_N(clock), .RESET_B(rb), .Q(en_l));
  wire g = en_l & clock;
  localparam NB = 8 + SB;
  wire [NB-1:0] q;
  genvar k;
  generate for (k = 0; k < NB; k = k + 1) begin : b
    if (k == 7 || (!CAR && (k >= 4 && k <= 6))) begin : z assign q[k] = 1'b0; end
    else begin : l sg13cmos5l_dlhrq_1 l (.D(wd_q[k]), .GATE(g), .RESET_B(rb), .Q(q[k])); end
  end endgenerate
  assign {on, din, dout, inv, car} = {q[0], q[1], q[2], q[3], q[4]};
  assign cnet = q[6:5];
  assign base = q[8 +: SB];
endmodule

// the port side every design has: the events, the word's head bit, the
// sampled cell (as coder.v's interface)
// design sb: a shared bank, a mux and a stepper a port
module sb_top #(parameter N = 6, parameter R = 8, parameter CAR = 1, parameter Z = 1, parameter E = 1) (
  input clock, input reset,
  input [N-1:0] cfg_we, input [5:0] cfg_x, input [15:0] wd_q,
  input [N-1:0] e_read, input [N-1:0] fresh, input [N-1:0] level, input [N-1:0] tx, input [N-1:0] raw,
  input [N-1:0] d, input [N-1:0] c, input [3:0] nets,
  output [N-1:0] lvl, output [N-1:0] aux, output [N-1:0] take, output [N-1:0] bit_o, output [N-1:0] mis,
  output [N-1:0] need, output [N-1:0] stop);
  localparam SB = (R > 8) ? 4 : (R > 4) ? 3 : 2;
  localparam W = 2*(SB+3) + 1;
  wire [R*W-1:0] rows;
  bank #(.R(R), .SB(SB), .Z(Z), .E(E)) bk (.clock(clock), .reset(reset), .cfg_we(|cfg_we), .cfg_x(cfg_x), .wd_q(wd_q), .rows(rows));
  genvar p;
  generate for (p = 0; p < N; p = p + 1) begin : pt
    wire on, din, dout, inv, car; wire [1:0] cnet; wire [SB-1:0] base;
    ccfg #(.SB(SB), .CAR(CAR)) cf (.clock(clock), .reset(reset), .cfg_we(cfg_we[p]), .cfg_x(cfg_x), .wd_q(wd_q),
      .on(on), .din(din), .dout(dout), .inv(inv), .car(car), .cnet(cnet), .base(base));
    reg [SB-1:0] s; reg pl;
    wire [W-1:0] row; rowmux #(.R(R), .SB(SB)) rm (.rows(rows), .s(s), .row(row));
    wire lv, pn; wire [SB-1:0] nx;
    cstep #(.SB(SB)) st (.row(row), .tx(tx[p]), .bypass(raw[p] | ~on), .d(d[p]), .c(c[p]), .pl(pl),
      .din(din), .dout(dout), .inv(inv), .base(base),
      .lvl(lv), .aux(aux[p]), .take(take[p]), .bit_o(bit_o[p]), .mis(mis[p]), .nxt(nx), .need(need[p]), .stop(stop[p]), .pl_n(pn));
    assign lvl[p] = lv & (~car | nets[cnet]);
    always @(posedge clock or posedge reset)
      if (reset) begin s <= 0; pl <= 0; end
      else if (fresh[p]) begin s <= base; pl <= level[p]; end
      else if (e_read[p]) begin s <= nx; pl <= pn; end
  end endgenerate
endmodule

// design rr: a shared bank, a row register and a stepper a port, D fetch
// datapaths; port p is fetched for at cycles t = p / D (mod N / D) on
// datapath p mod D. A step at E_read (or fresh) asks for its next row; the
// fetch in that cycle (the address combinational) or at the port's next
// slot (registered, the row bypassed to the port that cycle) refreshes it.
// With N / D = 2 a port is fetched for every 2 cycles, so the row is there
// for the next event (an E_change >= 1 cycle and an E_read >= 2 cycles after
// an E_read).
module rr_top #(parameter N = 6, parameter R = 8, parameter D = 3, parameter CAR = 1, parameter Z = 1, parameter E = 1) (
  input clock, input reset,
  input [N-1:0] cfg_we, input [5:0] cfg_x, input [15:0] wd_q,
  input [N-1:0] e_read, input [N-1:0] fresh, input [N-1:0] level, input [N-1:0] tx, input [N-1:0] raw,
  input [N-1:0] d, input [N-1:0] c, input [3:0] nets,
  output [N-1:0] lvl, output [N-1:0] aux, output [N-1:0] take, output [N-1:0] bit_o, output [N-1:0] mis,
  output [N-1:0] need, output [N-1:0] stop, output [N-1:0] miss);
  localparam SB = (R > 8) ? 4 : (R > 4) ? 3 : 2;
  localparam W = 2*(SB+3) + 1;
  localparam G = N / D;
  wire [R*W-1:0] rows;
  bank #(.R(R), .SB(SB), .Z(Z), .E(E)) bk (.clock(clock), .reset(reset), .cfg_we(|cfg_we), .cfg_x(cfg_x), .wd_q(wd_q), .rows(rows));
  localparam PB = (G > 4) ? 3 : (G > 2) ? 2 : 1;
  reg [PB-1:0] ph;
  always @(posedge clock or posedge reset) if (reset) ph <= 0; else if (ph == G - 1) ph <= 0; else ph <= ph + 1;
  wire [N*SB-1:0] addr; wire [N-1:0] slot;
  wire [D*W-1:0] frow;
  genvar p, j;
  generate for (j = 0; j < D; j = j + 1) begin : dp
    wire [SB-1:0] a;
    if (G == 1) begin : g1 assign a = addr[j*SB +: SB]; end
    else begin : gn
      wire [SB-1:0] am [0:G-1]; genvar q;
      for (q = 0; q < G; q = q + 1) begin : m assign am[q] = addr[(q*D + j)*SB +: SB]; end
      assign a = am[ph];
    end
    rowmux #(.R(R), .SB(SB)) rm (.rows(rows), .s(a), .row(frow[j*W +: W]));
  end endgenerate
  generate for (p = 0; p < N; p = p + 1) begin : pt
    assign slot[p] = (G == 1) | (ph == p / D);
    wire on, din, dout, inv, car; wire [1:0] cnet; wire [SB-1:0] base;
    ccfg #(.SB(SB), .CAR(CAR)) cf (.clock(clock), .reset(reset), .cfg_we(cfg_we[p]), .cfg_x(cfg_x), .wd_q(wd_q),
      .on(on), .din(din), .dout(dout), .inv(inv), .car(car), .cnet(cnet), .base(base));
    reg [W-1:0] rr; reg rv; reg [SB-1:0] an; reg pl;
    wire [W-1:0] fr = frow[(p % D)*W +: W];
    wire stale = ~rv;                        // a step asked for a row not yet fetched
    wire [W-1:0] row = stale ? fr : rr;      // the bypass: fetched this cycle
    wire lv, pn; wire [SB-1:0] nx;
    cstep #(.SB(SB)) st (.row(row), .tx(tx[p]), .bypass(raw[p] | ~on), .d(d[p]), .c(c[p]), .pl(pl),
      .din(din), .dout(dout), .inv(inv), .base(base),
      .lvl(lv), .aux(aux[p]), .take(take[p]), .bit_o(bit_o[p]), .mis(mis[p]), .nxt(nx), .need(need[p]), .stop(stop[p]), .pl_n(pn));
    assign lvl[p] = lv & (~car | nets[cnet]);
    // the address: the state the last step went to (registered: a fetch
    // in the step's own cycle would close a loop through the stepper), or
    // the base while fresh
    wire stepq = fresh[p] | e_read[p];
    assign addr[p*SB +: SB] = fresh[p] ? base : an;
    assign miss[p] = stale & ~slot[p] & (e_read[p] | tx[p]); // the row not there at an event (the schedule's to exclude)
    always @(posedge clock or posedge reset)
      if (reset) begin rv <= 0; an <= 0; pl <= 0; rr <= 0; end
      else begin
        if (fresh[p]) begin pl <= level[p]; an <= base; end
        else if (e_read[p]) begin pl <= pn; an <= nx; end
        if (slot[p] & ~stepq) begin rr <= fr; rv <= 1'b1; end
        else if (stepq) rv <= 1'b0;
      end
  end endgenerate
endmodule

// design ce: a shared bank and D coder engines; port p is served every
// G = N / D cycles. A port holds its coder state (s, pl) and the cell its
// engine last computed (TX: the next cell's level, aux, take, need, stop,
// next state; RX: the cell read's bit, emit, mis, next state). The engine
// recomputes the TX cell at every slot from the port's state then (an
// E_read in that cycle forwarded), so the cell is current at the next
// E_change (G = 2: a slot in every 2 cycles, bypassed to the port in its
// cycle). RX: the cell read at E_read is decided at the port's first slot
// at or after it (the read's cycle forwarded); its bit reaches the word a
// fixed cycle after the read.
module ce_top #(parameter N = 6, parameter R = 8, parameter D = 3, parameter CAR = 1, parameter Z = 1, parameter E = 1) (
  input clock, input reset,
  input [N-1:0] cfg_we, input [5:0] cfg_x, input [15:0] wd_q,
  input [N-1:0] e_read, input [N-1:0] fresh, input [N-1:0] level, input [N-1:0] tx, input [N-1:0] raw,
  input [N-1:0] d, input [N-1:0] c, input [3:0] nets,
  output [N-1:0] lvl, output [N-1:0] aux, output [N-1:0] take, output [N-1:0] bit_o, output [N-1:0] mis,
  output [N-1:0] need, output [N-1:0] stop, output [N-1:0] emit);
  localparam SB = (R > 8) ? 4 : (R > 4) ? 3 : 2;
  localparam W = 2*(SB+3) + 1;
  localparam G = N / D;
  localparam IW = SB + 1 + 1 + 1 + 1 + 1 + 3 + SB + 1;   // s, pl, d, c, tx, bypass, din dout inv, base, rx pending
  wire [R*W-1:0] rows;
  bank #(.R(R), .SB(SB), .Z(Z), .E(E)) bk (.clock(clock), .reset(reset), .cfg_we(|cfg_we), .cfg_x(cfg_x), .wd_q(wd_q), .rows(rows));
  localparam PB = (G > 4) ? 3 : (G > 2) ? 2 : 1;
  reg [PB-1:0] ph;
  always @(posedge clock or posedge reset) if (reset) ph <= 0; else if (ph == G - 1) ph <= 0; else ph <= ph + 1;
  wire [N*IW-1:0] pin; wire [D*10-1:0] pout_w; wire [D*SB-1:0] pnx;
  genvar p, j;
  generate for (j = 0; j < D; j = j + 1) begin : eng
    wire [IW-1:0] in;
    if (G == 1) begin : g1 assign in = pin[j*IW +: IW]; end
    else begin : gn
      wire [IW-1:0] im [0:G-1]; genvar q;
      for (q = 0; q < G; q = q + 1) begin : m assign im[q] = pin[(q*D + j)*IW +: IW]; end
      assign in = im[ph];
    end
    wire [SB-1:0] s = in[SB-1:0];
    wire pl = in[SB], dd = in[SB+1], cc = in[SB+2], tx_ = in[SB+3], byp = in[SB+4];
    wire din = in[SB+5], dout = in[SB+6], inv = in[SB+7];
    wire [SB-1:0] base = in[SB+8 +: SB];
    wire [W-1:0] row; rowmux #(.R(R), .SB(SB)) rm (.rows(rows), .s(s), .row(row));
    wire lv, ax, tk, bo, ms, nd, sp, pn; wire [SB-1:0] nx;
    cstep #(.SB(SB)) st (.row(row), .tx(tx_), .bypass(byp), .d(dd), .c(cc), .pl(pl),
      .din(din), .dout(dout), .inv(inv), .base(base),
      .lvl(lv), .aux(ax), .take(tk), .bit_o(bo), .mis(ms), .nxt(nx), .need(nd), .stop(sp), .pl_n(pn));
    assign pout_w[j*10 +: 10] = {pn, sp, nd, ms, bo, tk, ax, lv, 2'b00};
    assign pnx[j*SB +: SB] = nx;
  end endgenerate
  generate for (p = 0; p < N; p = p + 1) begin : pt
    wire sl = (G == 1) | (ph == p / D);
    wire on, din, dout, inv, car; wire [1:0] cnet; wire [SB-1:0] base;
    ccfg #(.SB(SB), .CAR(CAR)) cf (.clock(clock), .reset(reset), .cfg_we(cfg_we[p]), .cfg_x(cfg_x), .wd_q(wd_q),
      .on(on), .din(din), .dout(dout), .inv(inv), .car(car), .cnet(cnet), .base(base));
    reg [SB-1:0] s; reg pl;
    reg [7:0] nc; reg [SB-1:0] nn; reg cq, pend;
    // forwarded: an E_read this cycle steps with the cell computed (TX) or this read (RX)
    wire [SB-1:0] s_f = fresh[p] ? base : (e_read[p] & tx[p]) ? nn : s;
    wire pl_f = fresh[p] ? level[p] : (e_read[p] & tx[p]) ? nc[7] : pl;
    wire c_f = e_read[p] ? c[p] : cq;
    assign pin[p*IW +: IW] = {pend | (e_read[p] & ~tx[p]), base, inv, dout, din, raw[p] | ~on, tx[p], c_f, d[p], pl_f, s_f};
    wire [9:0] o = pout_w[(p % D)*10 +: 10];
    wire [SB-1:0] onx = pnx[(p % D)*SB +: SB];
    // TX: the cell for the next E_change (the engine's output in a slot cycle)
    wire [7:0] ncv = sl ? o[9:2] : nc;
    assign lvl[p] = ncv[0] & (~car | nets[cnet]);
    assign aux[p] = ncv[1];
    assign take[p] = nc[2];              // at E_read: the cell's own (a slot then computes the next)
    assign need[p] = ncv[5];
    assign stop[p] = ncv[6];
    // RX: the read decided in its slot, its bit out one cycle after the read
    reg eb, ee, em;
    assign bit_o[p] = eb; assign emit[p] = ee; assign mis[p] = em;
    wire rx_now = sl & (pend | (e_read[p] & ~tx[p]));
    always @(posedge clock or posedge reset)
      if (reset) begin s <= 0; pl <= 0; nc <= 0; nn <= 0; cq <= 0; pend <= 0; eb <= 0; ee <= 0; em <= 0; end
      else begin
        if (sl) begin nc <= o[9:2]; nn <= onx; end
        if (fresh[p]) begin s <= base; pl <= level[p]; end
        else if (e_read[p] & tx[p]) begin s <= nn; pl <= nc[7]; end
        else if (rx_now) begin s <= onx; pl <= o[9]; end
        if (e_read[p] & ~tx[p]) cq <= c[p];
        pend <= ~rx_now & (pend | (e_read[p] & ~tx[p]));
        ee <= rx_now & o[4]; eb <= o[5]; em <= rx_now & o[6];
      end
  end endgenerate
endmodule

// design pp, for reference: the per-port coder of linecode.md, N times
// (its own table and config: coder.v)
module pp_top #(parameter N = 6) (
  input clock, input reset,
  input [N-1:0] cfg_we, input [4:0] cfg_x, input [15:0] wd_q,
  input [N-1:0] e_change, input [N-1:0] e_read, input [N-1:0] fresh, input [N-1:0] level, input [N-1:0] tx, input [N-1:0] raw,
  input [N-1:0] d, input [N-1:0] c, input [3:0] nets,
  output [N-1:0] lvl, output [N-1:0] aux, output [N-1:0] take, output [N-1:0] bit_o, output [N-1:0] mis,
  output [N-1:0] need, output [N-1:0] stop);
  genvar p;
  generate for (p = 0; p < N; p = p + 1) begin : pt
    wire ao;
    coder #(.S(8), .Z(1), .CAR(1)) cd (.clock(clock), .reset(reset), .cfg_we(cfg_we[p]), .cfg_x(cfg_x), .wd_q(wd_q),
      .e_change(e_change[p]), .e_read(e_read[p]), .fresh(fresh[p]), .level(level[p]), .match(1'b0), .tx(tx[p]), .raw(raw[p]),
      .d(d[p]), .c(c[p]), .nets(nets), .lvl(lvl[p]), .aux(aux[p]), .aux_on(ao), .take(take[p]), .bit_o(bit_o[p]), .mis(mis[p]),
      .need(need[p]), .stop(stop[p]));
  end endgenerate
endmodule
