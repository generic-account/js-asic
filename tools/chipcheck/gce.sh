# gce.sh: tools/chipcheck/xsim.sh for the default chip and package C on a
# burst worker (burst run --backend gce -- bash tools/chipcheck/gce.sh);
# PDK models from tools/chipcheck/pdk (copied from the IHP PDK, not in git).
. burst/env.sh
export BARREL_VARIANT=C PDK=$PWD/tools/chipcheck/pdk E2E_MAX_CYCLES=${E2E_MAX_CYCLES:-60000}
O=${BURST_OUT:-/tmp/xsim}
bash tools/chipcheck/xsim.sh $O/default default dmx512 cec dali ps2 uart_duplex spi_pair i2c_pair mdio jtag hdlc ssi biss i2s_master uart spi_write spi_read i2c can onewire nrzi hunt monitored stuffing push_pull frame_buffer timers manchester lanes od_fall usb_ls ws2812 sent_plain wiegand_good qspi sd modbus can_fd dshot_bidir ethernet
bash tools/chipcheck/xsim.sh $O/C C uart spi_write i2c onewire hunt monitored stuffing push_pull timers manchester od_fall ws2812 sent_plain qspi modbus dshot_bidir
find $O -name '*.si' -o -name '*.sir' -o -name '*.sim' | xargs gzip -q || true
