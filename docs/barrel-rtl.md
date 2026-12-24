# Barrel engine RTL (hw/src/barrel.ml, bchip.ml)

The product version of docs/studies/barrel-study.md, grown from
proto/barrel/. Build the chip with `make gen-barrel` (the default
`make gen` still emits the std engine). Its LibreLane config is
`src/config_barrel.json`.

## Files

| file | what |
|---|---|
| hw/src/barrel.ml | slot table + interlock (`Sched`), 4-stage pipeline, latch RF and contexts, ALU, CRC (X/W split), waits, ~on vectors, timers, host control registers |
| hw/src/bdecode.ml | the study's 32-bit ISA: `decode` → `Ctl` (all the pipeline sees), `Asm` for tests |
| hw/src/bchan.ml | 8 FIFO channels: pointers for ring buffers in the data SRAM, thread side + host side |
| hw/src/bchip.ml | the TT top: barrel + program SRAM + 2P data SRAM + channels + 20 ports + host SPI + pins |
| hw/src/tport_stub.ml | the port interface (see below) with a small UART-capable body |
| hw/src/barrel_props.ml, bchan_props.ml | SBY properties (formal/barrel.sby, formal/bchan.sby) |
| hw/test/test_barrel.ml | chip tests over the SPI pins |
| hw/bin/barrel_blocks.ml, hw/barrel_area.sh | area / timing measurement |
| src/config_barrel.json, src/*.bb.v, src/synth_exclude_cmos5l.cells, src/pdn_cfg.tcl | LibreLane inputs |

## Slots and hazards

A thread issues in one of its slots only if none of its instructions is in
D, X or W (three tid compares in F). So any slot table is correct and no
forwarding exists. The cost is a cap of one issue per 4 cycles per thread.

The rate is fixed by the table: a thread issues at slot s if its last issue
was ≥ 4 cycles before. Some examples:
- 1 slot: 8 cycles per instruction;
- {0, 4} or all 8 slots: 4;
- {0, 1}: 8;
- {0, 3, 5}: 69 cycles per 13 instructions.

A blocked or waiting instruction still issues and retires in its slot, so
no thread's timing depends on another's. Formal proof: barrel.sby. Test:
"issue timing follows the slot rule".

The table is staged by the host and committed, then applied whole at the
next slot-0 cycle (barrel.sby).

## Memories

| instance | macro | µm² | use |
|---|---|---|---|
| prog_sram | RM_IHPSG13_1P_1024x32 | 140k | 1024 instructions shared by all threads |
| data_sram | RM_IHPSG13_2P_1024x16 | 155k | port A: thread LD/ST/PUSH/POP; port B: host data and channel windows. Holds pages, rings and a 1514-byte frame (757 words) |

Host program writes take a cycle with no issue.

Placement (config_barrel.json): prog_sram is at (297.6, 359.1) and
data_sram at (1308.48, 309.96), both N. data_sram's halo reaches the
right core edge. In the OpenROAD floorplan check, core utilisation is
63.6% (cells + macros), pdngen with src/pdn_cfg.tcl runs clean, and
VPWR/VGND are fully connected.

## Area and timing

Measured with yosys (abc area script) and OpenSTA, CMOS5L typ corner,
ideal clocks, 60 MHz, clk path group. Run: hw/barrel_area.sh.

| block | cells | µm² | flops | latches | ns |
|---|---|---|---|---|---|
| sched | 539 | 8,854 | 112 | 0 | 1.67 |
| bchan | 3,787 | 47,528 | 360 | 0 | 4.78 |
| tport_stub (1 port) | 982 | 12,604 | 107 | 0 | 2.73 |
| barrel (latch RF/contexts) | 14,891 | 205,676 | 848 | 2,240 + 176 gates | 6.55 |
| barrel_rf_flops (for comparison) | 20,707 | 290,750 | 2,834 | 0 | 6.83 |
| bchip without ports | 19,289 | 265,700 | 1,371 | 2,240 + 176 | 7.43 |
| bchip, 20 stub ports | 34,209 | 472,692 | 3,382 | 2,240 + 176 | 6.64 |

On top of the cells come the macros: 140k + 155k µm². All flop and latch
resets come from the reset synchroniser; the only tie cells are on SRAM
pins.

For the chip to fit, the real tport must stay at or below about
10–15k µm² per port. At the study's 22.5k per port, 20 ports do not fit.

Switching to 2048 instructions means setting `Barrel.prog_abits = 11` (1P
2048x32, +121k µm²) and moving prog_sram in the config. Do it only if the
real ports leave the room (see the area table).

## Ports

The interface is in tport_stub.ml (I/O, Op, Start, Cfg, Flag).

Changes from the study's port:
- one port per pin (one `pin_in` and `pin_out`/`pin_oe`, plus one host-selected `aux_in` pin);
- the timed drive (DRV) is a port command;
- commands arrive registered, one cycle each, in the barrel's W stage;
- `cmd_t` carries the thread's T for "at T".

`Bchip.ports_blackbox` instantiates a module `tport` with these ports in
place of the stub, which is how tport.ml joins the chip.

## ISA

See bdecode.ml. Changes from the study's table:
- 5-bit port field;
- n stored as n-1;
- 7-bit event sources;
- a separate ON format.

A new ISA (bisa.ml) needs only a new `decode` producing `Ctl`. A 64-bit
two-op word would also need a second ALU/Ctl path in X: a pipeline change.
