// The per-port line coder (docs/studies/linecode.md): prototype of the
// logic a tport with feature coder adds, for area and path (yosys + abc,
// CMOS5L typ: area.sh, the method of docs/studies/asks/area.sh and
// hw/barrel_area.sh), and checked against the reference (coder.ml) by
// tb.v. The table and its config are sg13cmos5l_dlhrq_1 latches behind
// one clock gate a register, as tport's config is (tport.ml section 6).
// Not integrated in tport.ml: the word logic it plugs into (the bit
// counter counts takes; a word ends at the next data cell, or at state
// ends after a frame's last bit) takes the place of the stuff feature's
// own gating there.
//
// Line = din -> table -> dout -> inv -> pin (and aux).
// Table: S states x 2; entry {n, t, z, y}: y the cell's level (TX; RX:
// the level a sender of x drives), z the aux level (Z = 1), t take (TX:
// consume the bit at the head; RX: emit one), n the next state. A row is
// a data row (its two cells differ) or a constant row. With din and dout,
// pl is the previous cell's level (before inv).
// TX at E_change: x = constant ? y0 : d ^ (din & pl);
//   level = row[s][x].y ^ (dout & pl) ^ inv; aux = ~level or row[s][x].z.
// RX at E_read: c' = c ^ inv ^ (dout & pl); x = constant ? c' : (y1 == c');
//   violation (flag mis) = constant & (c' != y0): row[s][~y0] is the
//   recovery entry; emit row[s][x].t, the bit x ^ (din & pl).
// Both at E_read: s := row[s][x].n, pl := the cell's level; fresh (an
// item from idle, after a segment or a raw word): s := 0, pl := the line's
// level; a hunt's match: s := m.
// raw (an item flag; OUT aux 3): the table bypassed, the cell the data bit
// (din, dout and inv still apply).
module coder #(parameter S = 8, parameter Z = 1, parameter CAR = 1) (
  input clock, input reset,
  input cfg_we, input [4:0] cfg_x, input [15:0] wd_q,   // CFG of x15 (config), x16.. (rows)
  input e_change, input e_read,                         // a cell's events
  input fresh, input level, input match,                // fresh start (and the line's level then); the hunt's match
  input tx, input raw, input d, input c,                // direction, raw word, the bit at the head, the sampled line
  input [3:0] nets,
  output lvl, output aux, output aux_on,
  output take, output bit_o, output mis,
  output need,                                          // a data cell: the word needs a bit
  output stop);                                         // a frame's last bit sent: the frame ends before this cell
  localparam SB = (S > 8) ? 4 : (S > 4) ? 3 : (S > 2) ? 2 : 1;
  localparam EW = 1 + Z + 1 + SB;
  wire rb = ~reset;
  genvar r, k;
  // ---- storage: latches, a clock gate a register (a 16-bit CFG register a row) ----
  wire [2*EW-1:0] row_q [0:S-1];
  generate for (r = 0; r < S; r = r + 1) begin : rows
    wire en = cfg_we & (cfg_x == 16 + r);
    wire en_l; sg13cmos5l_dllrq_1 ge (.D(en), .GATE_N(clock), .RESET_B(rb), .Q(en_l));
    wire g = en_l & clock;
    for (k = 0; k < 2*EW; k = k + 1) begin : b
      sg13cmos5l_dlhrq_1 l (.D(wd_q[k]), .GATE(g), .RESET_B(rb), .Q(row_q[r][k]));
    end
  end endgenerate
  // x15: 0 on, 1 din, 2 dout, 4:3 aux (0 off, 1 ~level, 2 z), 5 car, 7:6 its net,
  // 10:8 m, 13:11 ends, 14 ends on, 15 inv
  wire [15:0] cf;
  wire enc = cfg_we & (cfg_x == 15);
  wire enc_l; sg13cmos5l_dllrq_1 gc (.D(enc), .GATE_N(clock), .RESET_B(rb), .Q(enc_l));
  wire gcf = enc_l & clock;
  generate for (k = 0; k < 16; k = k + 1) begin : cfb
    if ((k != 5 && k != 6 && k != 7) || CAR) begin : l
      sg13cmos5l_dlhrq_1 l (.D(wd_q[k]), .GATE(gcf), .RESET_B(rb), .Q(cf[k]));
    end else begin : n
      assign cf[k] = 1'b0;
    end
  end endgenerate
  wire on = cf[0], din = cf[1], dout = cf[2], inv = cf[15];
  wire [1:0] am = cf[4:3];
  wire [SB-1:0] m = cf[8 +: SB], ends = cf[11 +: SB];
  // ---- state ----
  reg [SB-1:0] s; reg pl, ar;
  wire [2*EW-1:0] row = row_q[s];
  wire [EW-1:0] e0 = row[EW-1:0], e1 = row[2*EW-1:EW];
  wire y0 = e0[0], y1 = e1[0];
  wire kr = (y0 == y1);                                         // the reader's constant row
  wire kt = kr & ((am != 2'd2) | (Z ? (e0[1] == e1[1]) : 1'b1));  // the sender's (the aux too)
  wire cr = c ^ inv ^ (dout & pl);
  wire xrx = cr ^ (~kr & ~y1);
  wire xtx = kt ? y0 : d ^ (din & pl);
  wire x = tx ? xtx : xrx;
  wire [EW-1:0] e = x ? e1 : e0;
  wire bypass = raw | ~on;
  wire yc = bypass ? (d ^ (din & pl)) : e[0];
  wire lv = yc ^ (dout & pl);                                   // before inv
  wire car_ok = ~(CAR & cf[5]) | nets[cf[7:6]];
  assign lvl = (lv ^ inv) & car_ok;
  assign take = bypass | e[1 + Z];
  assign bit_o = (bypass ? cr : xrx) ^ (din & pl);
  assign mis = ~bypass & ~tx & e_read & kr & (y0 != cr);
  assign need = bypass | ~kt;
  assign stop = need | (cf[14] & (s == ends));
  assign aux = (am == 2'd1) ? ~lvl : (am == 2'd2) ? (ar ^ inv) : 1'b0;
  assign aux_on = |am;
  always @(posedge clock or posedge reset)
    if (reset) begin s <= 0; pl <= 0; ar <= 0; end
    else if (fresh) begin s <= 0; pl <= level; end
    else begin
      if (e_change & tx) ar <= Z ? e[1] : 1'b0;
      if (e_read) begin
        s <= match ? m : bypass ? {SB{1'b0}} : e[EW-1:2 + Z];
        pl <= tx ? lv : c ^ inv;
      end
    end
endmodule
