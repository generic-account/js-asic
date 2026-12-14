module tt_um_generic_account_js_asic (
    ena,
    rst_n,
    clk,
    uio_in,
    ui_in,
    uo_out,
    uio_out,
    uio_oe
);

    input ena;
    input rst_n;
    input clk;
    input [7:0] uio_in;
    input [7:0] ui_in;
    output [7:0] uo_out;
    output [7:0] uio_out;
    output [7:0] uio_oe;

    wire [7:0] _14;
    wire _4;
    wire _6;
    wire _18;
    wire _8;
    wire [7:0] _10;
    wire [7:0] _12;
    wire [7:0] _16;
    reg [7:0] _20;
    assign _14 = 8'b00000000;
    assign _4 = ena;
    assign _6 = rst_n;
    assign _18 = ~ _6;
    assign _8 = clk;
    assign _10 = uio_in;
    assign _12 = ui_in;
    assign _16 = _12 + _10;
    always @(posedge _8) begin
        if (_18)
            _20 <= _14;
        else
            if (_4)
                _20 <= _16;
    end
    assign uo_out = _20;
    assign uio_out = _14;
    assign uio_oe = _14;

endmodule
