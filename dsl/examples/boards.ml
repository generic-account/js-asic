(* Programs: what gets loaded onto the chip. Each [place] is one engine. *)
open Protodsl.Proto

(* Two SPI targets on one bus: shared SCK and MOSI inputs, their own chip
   selects, and one MISO that whoever is selected drives. *)
let%program spi_pair =
  chip ~share:[ (uio 0, tri_state) ]
    [ Spi.(place spi_target [ sck => ui 0; mosi => ui 1; cs_n => ui 2; miso => uio 0 ]);
      Spi.(place spi_target [ sck => ui 0; mosi => ui 1; cs_n => ui 3; miso => uio 0 ]) ]

(* Two I2C devices on one bus: open drain, so they share it as the wire does. *)
let%program i2c_pair =
  chip
    [ I2c.(place i2c_node [ sda => uio 0; scl => uio 1 ]);
      I2c.(place i2c_node [ sda => uio 0; scl => uio 1 ]) ]

(* A UART man-in-the-middle: the line from device A (ui 0) passes through
   to device B (uo 0), the host sees every byte, and a glitch can be XORed in. *)
let sniffer = Uart.(place receiver [ rx => ui 0 ])
let glitch = Glitch.(place glitcher [ pulse_out => uo 0 ])

let%program uart_proxy =
  chip
    ~share:[ (uo 0, custom (fun d -> { value = pin_in (ui 0) ^: (d glitch).value; enable = vdd; conflict = gnd })) ]
    [ sniffer; glitch ]

(* A debug probe and a CAN node side by side. *)
let%program probe_and_can =
  chip
    [ Swd.(place swd_host [ swclk => uo 0; swdio => uio 0 ]);
      Can.(place can_node [ can_tx => uo 1; can_rx => ui 0 ]) ]

(* 10BASE-T: transmit and receive on their own engines. *)
let%program ethernet =
  chip
    [ Eth10.(place eth_tx [ td => uo 0; td_en => uo 1 ]);
      Eth10.(place eth_rx [ rd => ui 0 ]) ]

(* A full-duplex UART. *)
let%program uart =
  chip [ Uart.(place transmitter [ tx => uo 0 ]); Uart.(place receiver [ rx => ui 0 ]) ]
