# The TT test of the barrel chip

[test.py](test.py) ([cocotb](https://docs.cocotb.org/en/stable/)) runs the
script [tt.txt](tt.txt): the host loads a demo image over the host SPI
(`hw/src/bhost.ml`: the chip ID check, the load, the boot, the starts, go),
then benches on the pins check a UART transmitter and receiver and an SPI
target. `tt.txt` is generated (`e2e/tt/tt_script.ml`; `make gen` for the
default package, `make tt PKG=X` for package X): do not edit it. The SRAM
and cell models come from the IHP PDK: set `PDK_ROOT`.

## How to run

To run the RTL simulation:

```sh
make -B
```

To run gatelevel simulation, first harden your project and copy `../runs/wokwi/results/final/verilog/gl/{your_module_name}.v` to `gate_level_netlist.v` (or `make tt-gl` at the top: a yosys netlist).

Then run:

```sh
make -B GATES=yes
```

If you wish to save the waveform in VCD format instead of FST format, edit tb.v to use `$dumpfile("tb.vcd");` and then run:

```sh
make -B FST=
```

This will generate `tb.vcd` instead of `tb.fst`.

## How to view the waveform file

Using GTKWave

```sh
gtkwave tb.fst tb.gtkw
```

Using Surfer

```sh
surfer tb.fst
```
