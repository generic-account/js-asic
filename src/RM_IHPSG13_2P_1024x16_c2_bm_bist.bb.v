// Blackbox of the IHP SRAM macro (ports as in the PDK's
// libs.ref/sg13cmos5l_sram/verilog/RM_IHPSG13_2P_1024x16_c2_bm_bist.v).
// LibreLane's MACROS "vh" view for the barrel chip (src/config_barrel.json):
// synthesis and lint read this instead of the PDK model, whose specify
// block Yosys cannot parse.
(* blackbox *)
module RM_IHPSG13_2P_1024x16_c2_bm_bist (
    // power pins (LEF: VDD!, VDDARRAY!, VSS!) are left out: PDN_MACRO_CONNECTIONS
    input A_CLK,
    input A_MEN,
    input A_WEN,
    input A_REN,
    input [9:0] A_ADDR,
    input [15:0] A_DIN,
    input A_DLY,
    output [15:0] A_DOUT,
    input [15:0] A_BM,
    input A_BIST_CLK,
    input A_BIST_EN,
    input A_BIST_MEN,
    input A_BIST_WEN,
    input A_BIST_REN,
    input [9:0] A_BIST_ADDR,
    input [15:0] A_BIST_DIN,
    input [15:0] A_BIST_BM,
    input B_CLK,
    input B_MEN,
    input B_WEN,
    input B_REN,
    input [9:0] B_ADDR,
    input [15:0] B_DIN,
    input B_DLY,
    output [15:0] B_DOUT,
    input [15:0] B_BM,
    input B_BIST_CLK,
    input B_BIST_EN,
    input B_BIST_MEN,
    input B_BIST_WEN,
    input B_BIST_REN,
    input [9:0] B_BIST_ADDR,
    input [15:0] B_BIST_DIN,
    input [15:0] B_BIST_BM
);
endmodule
