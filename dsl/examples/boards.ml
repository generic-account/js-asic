(* Programs: what gets loaded onto the chip. Each [place] is one engine. *)
open Protodsl.Proto

(* Two SPI targets on one bus: a shared SCK input (a clock net: no port
   of it), their own chip selects, and MOSI and MISO on pins of their own
   (a chip pin is one port, one driver: Core.Wiring), tied on the board:
   MOSI ui 1 and ui 4, MISO uio 0 and uio 1 (whoever is selected drives
   it). *)
let%program spi_pair =
  chip
    [ Spi.(place spi_target [ sck => ui 0; mosi => ui 1; cs_n => ui 2; miso => uio 0 ]);
      Spi.(place spi_target [ sck => ui 0; mosi => ui 4; cs_n => ui 3; miso => uio 1 ]) ]

(* Two I2C devices on one bus: open drain, each on pins of its own (a
   chip pin has one driver), the pins tied on the board (uio 0 to uio 2,
   uio 1 to uio 3: the wired AND outside the chip). *)
let%program i2c_pair =
  chip
    [ I2c.(place i2c_node [ sda => uio 0; scl => uio 1 ]);
      I2c.(place i2c_node [ sda => uio 2; scl => uio 3 ]) ]

(* A UART man-in-the-middle: the line from device A (ui 0) passes through
   to device B (uo 0), the host sees every byte, and a glitch can force it low. *)
let%program uart_proxy =
  chip ~copies:[ copy (uo 0) ~from:(ui 0) ]
    [ Uart.(place receiver [ rx => ui 0 ]); Glitch.(place glitcher [ pulse_out => uo 0 ]) ]

(* A debug probe and a CAN node side by side. *)
let%program probe_and_can =
  chip
    [ Swd.(place swd_host [ swclk => uo 0; swdio => uio 0 ]);
      Can.(place can_node [ can_tx => uo 1; can_rx => ui 0 ]) ]

(* 10BASE-T: transmit and receive on their own engines; transmit holds a
   whole frame. *)
let%program ethernet =
  chip
    [ Eth10.(place eth_tx [ td => uo 0; td_en => uo 1; rd => ui 0 ]);
      Eth10.(place eth_rx [ rd => ui 0 ]) ]

(* A full-duplex UART. *)
let%program uart =
  chip [ Uart.(place transmitter [ tx => uo 0 ]); Uart.(place receiver [ rx => ui 0 ]) ]
