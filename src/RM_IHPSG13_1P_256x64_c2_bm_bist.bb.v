// Blackbox of the IHP SRAM macro (ports as in the PDK's
// libs.ref/sg13cmos5l_sram/verilog/RM_IHPSG13_1P_256x64_c2_bm_bist.v).
// LibreLane's MACROS "vh" view: synthesis and lint read this instead of the
// PDK model, whose specify block Yosys cannot parse. Not a source file of
// the design (info.yaml); simulations use the PDK model (test/Makefile).
(* blackbox *)
module RM_IHPSG13_1P_256x64_c2_bm_bist (
    // power pins (LEF: VDD!, VDDARRAY!, VSS!) are left out: PDN_MACRO_CONNECTIONS
    input A_CLK,
    input A_MEN,
    input A_WEN,
    input A_REN,
    input [7:0] A_ADDR,
    input [63:0] A_DIN,
    input A_DLY,
    output [63:0] A_DOUT,
    input [63:0] A_BM,
    input A_BIST_CLK,
    input A_BIST_EN,
    input A_BIST_MEN,
    input A_BIST_WEN,
    input A_BIST_REN,
    input [7:0] A_BIST_ADDR,
    input [63:0] A_BIST_DIN,
    input [63:0] A_BIST_BM
);
endmodule
