# Makefile
# See https://docs.cocotb.org/en/stable/quickstart.html for more info

# defaults
SIM ?= icarus
FST ?= -fst # Use more efficient FST format
TOPLEVEL_LANG ?= verilog
SRC_DIR = $(PWD)/../src
PROJECT_SOURCES = tt_um_generic_account_js_asic.v

# The PDK's functional models of the SRAM macros (every package's: the
# program 1P_1024x32, the data 2P_1024x16 or 1P_1024x16), and its standard
# cells: RTL and gate level both instantiate the macros, and the RTL the RF and
# context latches (sg13cmos5l_dlhrq_1, dllrq_1, and2_1). Needs PDK_ROOT.
PDK ?= ihp-sg13cmos5l
PDK_CELL_PREFIX = $(patsubst ihp-%,%,$(PDK))
PDK_LIBS_REF = $(PDK_ROOT)/$(PDK)/libs.ref
SRAM_MODELS = $(PDK_LIBS_REF)/$(PDK_CELL_PREFIX)_sram/verilog
VERILOG_SOURCES += $(SRAM_MODELS)/RM_IHPSG13_1P_1024x32_c2_bm_bist.v
VERILOG_SOURCES += $(SRAM_MODELS)/RM_IHPSG13_1P_1024x16_c2_bm_bist.v
VERILOG_SOURCES += $(SRAM_MODELS)/RM_IHPSG13_1P_core_behavioral_bm_bist.v
VERILOG_SOURCES += $(SRAM_MODELS)/RM_IHPSG13_2P_1024x16_c2_bm_bist.v
VERILOG_SOURCES += $(SRAM_MODELS)/RM_IHPSG13_2P_core_behavioral_bm_bist_ideal.v
COMPILE_ARGS += -DFUNCTIONAL
# Newer PDK versions ship the UDP (user-defined primitive) models in a separate file
VERILOG_SOURCES += $(wildcard $(PDK_LIBS_REF)/$(PDK_CELL_PREFIX)_stdcell/verilog/$(PDK_CELL_PREFIX)_udp.v)
VERILOG_SOURCES += $(PDK_LIBS_REF)/$(PDK_CELL_PREFIX)_stdcell/verilog/$(PDK_CELL_PREFIX)_stdcell.v

ifneq ($(GATES),yes)

# RTL simulation:
SIM_BUILD				= sim_build/rtl
VERILOG_SOURCES += $(addprefix $(SRC_DIR)/,$(PROJECT_SOURCES))

else

# Gate level simulation:
SIM_BUILD				= sim_build/gl
COMPILE_ARGS    += -DGL_TEST
COMPILE_ARGS    += -DSIM
# the PDK's IO cells (the standard cells are above)
VERILOG_SOURCES += $(PDK_LIBS_REF)/$(PDK_CELL_PREFIX)_io/verilog/$(PDK_CELL_PREFIX)_io.v

# this gets copied in by the GDS action workflow
VERILOG_SOURCES += $(PWD)/gate_level_netlist.v

endif

# Allow sharing configuration between design and testbench via `include`:
COMPILE_ARGS 		+= -I$(SRC_DIR)

# Include the testbench sources:
VERILOG_SOURCES += $(PWD)/tb.v
TOPLEVEL = tb

# List test modules to run, separated by commas and without the .py suffix:
COCOTB_TEST_MODULES = test

# include cocotb's make rules to take care of the simulator setup
include $(shell cocotb-config --makefiles)/Makefile.sim
