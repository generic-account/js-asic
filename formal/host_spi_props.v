module host_spi_props (
    mosi,
    sclk,
    clear,
    clock,
    cs_n,
    bus_rdata,
    ok
);

    input mosi;
    input sclk;
    input clear;
    input clock;
    input cs_n;
    input [7:0] bus_rdata;
    output ok;

    wire _144;
    reg _127;
    reg _130;
    reg _133;
    reg _136;
    reg _139;
    reg _142;
    reg _145;
    wire [7:0] _146;
    wire _147;
    wire [2:0] _120;
    wire _121;
    wire _122;
    wire _119;
    wire _123;
    wire [2:0] _75;
    wire _39;
    wire _40;
    wire _74;
    wire [2:0] _81;
    wire [2:0] _82;
    wire _78;
    wire _79;
    wire _80;
    wire [2:0] _83;
    wire [2:0] _1;
    reg [2:0] _76;
    wire _116;
    wire _117;
    wire _113;
    wire _114;
    wire _110;
    wire _109;
    wire _111;
    wire _104;
    wire _102;
    wire _103;
    wire _105;
    wire _106;
    wire _72;
    wire _70;
    wire [2:0] _49;
    wire _96;
    wire _97;
    wire [2:0] _91;
    wire _66;
    wire _67;
    wire [1:0] _64;
    wire [6:0] _53;
    wire _3;
    reg _57;
    reg _60;
    wire [5:0] _84;
    wire [6:0] _85;
    wire [6:0] _4;
    reg [6:0] _54;
    wire [7:0] _61;
    wire [1:0] _62;
    reg [1:0] _68;
    wire _69;
    wire _88;
    wire [2:0] _86;
    wire _87;
    wire _89;
    wire [2:0] _93;
    reg [2:0] _98;
    wire [2:0] _5;
    wire _50;
    wire _42;
    wire _43;
    wire [2:0] _100;
    wire [2:0] _6;
    reg [2:0] _45;
    wire _47;
    wire _36;
    reg _33;
    wire _34;
    wire _8;
    reg _26;
    reg _29;
    wire _30;
    wire _35;
    wire _37;
    wire _48;
    wire _51;
    wire _71;
    wire _73;
    wire _101;
    wire _107;
    wire vdd;
    wire _10;
    wire _12;
    wire _14;
    wire _16;
    reg _20;
    reg _23;
    wire _108;
    wire _112;
    wire _115;
    wire _118;
    wire _124;
    wire _148;
    assign _144 = 1'b0;
    always @(posedge _12) begin
        if (_10)
            _127 <= _144;
        else
            if (_37)
                _127 <= _60;
    end
    always @(posedge _12) begin
        if (_10)
            _130 <= _144;
        else
            if (_37)
                _130 <= _127;
    end
    always @(posedge _12) begin
        if (_10)
            _133 <= _144;
        else
            if (_37)
                _133 <= _130;
    end
    always @(posedge _12) begin
        if (_10)
            _136 <= _144;
        else
            if (_37)
                _136 <= _133;
    end
    always @(posedge _12) begin
        if (_10)
            _139 <= _144;
        else
            if (_37)
                _139 <= _136;
    end
    always @(posedge _12) begin
        if (_10)
            _142 <= _144;
        else
            if (_37)
                _142 <= _139;
    end
    always @(posedge _12) begin
        if (_10)
            _145 <= _144;
        else
            if (_37)
                _145 <= _142;
    end
    assign _146 = { _145,
                    _142,
                    _139,
                    _136,
                    _133,
                    _130,
                    _127,
                    _60 };
    assign _147 = _61 == _146;
    assign _120 = 3'b111;
    assign _121 = _76 == _120;
    assign _122 = _37 & _121;
    assign _119 = ~ _73;
    assign _123 = _119 | _122;
    assign _75 = 3'b000;
    assign _39 = ~ _23;
    assign _40 = _10 | _39;
    assign _74 = _40 | _73;
    assign _81 = 3'b001;
    assign _82 = _76 + _81;
    assign _78 = _76 == _120;
    assign _79 = ~ _78;
    assign _80 = _37 & _79;
    assign _83 = _80 ? _82 : _76;
    assign _1 = _83;
    always @(posedge _12) begin
        if (_74)
            _76 <= _75;
        else
            _76 <= _1;
    end
    assign _116 = _76 < _45;
    assign _117 = ~ _116;
    assign _113 = _72 & _71;
    assign _114 = ~ _113;
    assign _110 = ~ _105;
    assign _109 = ~ _14;
    assign _111 = _109 | _110;
    assign _104 = ~ _10;
    assign _102 = ~ _14;
    assign _103 = _23 & _102;
    assign _105 = _103 & _104;
    assign _106 = ~ _105;
    assign _72 = _51 & _69;
    assign _70 = ~ _69;
    assign _49 = 3'b100;
    assign _96 = ~ _50;
    assign _97 = _48 & _96;
    assign _91 = _5 + _81;
    assign _66 = _5 == _75;
    assign _67 = _48 & _66;
    assign _64 = 2'b00;
    assign _53 = 7'b0000000;
    assign _3 = mosi;
    always @(posedge _12) begin
        if (_10)
            _57 <= _144;
        else
            _57 <= _3;
    end
    always @(posedge _12) begin
        if (_10)
            _60 <= _144;
        else
            _60 <= _57;
    end
    assign _84 = _54[5:0];
    assign _85 = { _84,
                   _60 };
    assign _4 = _85;
    always @(posedge _12) begin
        if (_10)
            _54 <= _53;
        else
            if (_37)
                _54 <= _4;
    end
    assign _61 = { _54,
                   _60 };
    assign _62 = _61[7:6];
    always @(posedge _12) begin
        if (_10)
            _68 <= _64;
        else
            if (_67)
                _68 <= _62;
    end
    assign _69 = _68[1:1];
    assign _88 = ~ _69;
    assign _86 = 3'b010;
    assign _87 = _5 == _86;
    assign _89 = _87 & _88;
    assign _93 = _89 ? _49 : _91;
    always @(posedge _12) begin
        if (_43)
            _98 <= _75;
        else
            if (_97)
                _98 <= _93;
    end
    assign _5 = _98;
    assign _50 = _5 == _49;
    assign _42 = ~ _23;
    assign _43 = _10 | _42;
    assign _100 = _45 + _81;
    assign _6 = _100;
    always @(posedge _12) begin
        if (_43)
            _45 <= _75;
        else
            if (_37)
                _45 <= _6;
    end
    assign _47 = _45 == _120;
    assign _36 = ~ _10;
    always @(posedge _12) begin
        if (_10)
            _33 <= _144;
        else
            _33 <= _29;
    end
    assign _34 = ~ _33;
    assign _8 = sclk;
    always @(posedge _12) begin
        if (_10)
            _26 <= _144;
        else
            _26 <= _8;
    end
    always @(posedge _12) begin
        if (_10)
            _29 <= _144;
        else
            _29 <= _26;
    end
    assign _30 = _23 & _29;
    assign _35 = _30 & _34;
    assign _37 = _35 & _36;
    assign _48 = _37 & _47;
    assign _51 = _48 & _50;
    assign _71 = _51 & _70;
    assign _73 = _71 | _72;
    assign _101 = ~ _73;
    assign _107 = _101 & _106;
    assign vdd = 1'b1;
    assign _10 = clear;
    assign _12 = clock;
    assign _14 = cs_n;
    assign _16 = ~ _14;
    always @(posedge _12) begin
        if (_10)
            _20 <= _144;
        else
            _20 <= _16;
    end
    always @(posedge _12) begin
        if (_10)
            _23 <= _144;
        else
            _23 <= _20;
    end
    assign _108 = _23 | _107;
    assign _112 = _108 & _111;
    assign _115 = _112 & _114;
    assign _118 = _115 & _117;
    assign _124 = _118 & _123;
    assign _148 = _124 & _147;
    assign ok = _148;

endmodule
