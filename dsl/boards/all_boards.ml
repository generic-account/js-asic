(* Every board of dsl/examples and dsl/fanout, by name: the one list
   (jsc, check.exe, the tests, xcheck, verif). *)
let examples =
  Boards.
    [
      ("spi_pair", spi_pair);
      ("i2c_pair", i2c_pair);
      ("uart_proxy", uart_proxy);
      ("probe_and_can", probe_and_can);
      ("ethernet", ethernet);
      ("uart", uart);
    ]

let fanout =
  [
    ("biss", Biss.encoder_board);
    ("can_fd", Can_fd.can_fd_board);
    ("cec", Cec.cec_board);
    ("dali", Dali.dali_board);
    ("dmx512", Dmx512.dmx512_board);
    ("dshot", Dshot.quad);
    ("dshot_bidir", Dshot.quad_bidir);
    ("hdlc", Hdlc.hdlc_board);
    ("i2s_slave", I2s.i2s_slave_board);
    ("i2s_master", I2s.i2s_master_board);
    ("ir_nec", Ir_nec.ir_nec_board);
    ("jtag", Jtag.jtag_board);
    ("lin", Lin.lin_board);
    ("mdio", Mdio.mdio_board);
    ("modbus", Modbus.modbus_board);
    ("onewire", Onewire.onewire_board);
    ("ps2", Ps2.ps2_board);
    ("qspi", Qspi.qspi_board);
    ("sd", Sd.sd_board);
    ("sent", Sent.sent_board);
    ("usb_ls", Usb_ls.usb_ls_board);
    ("wiegand", Wiegand.wiegand_board);
    ("ws2812", Ws2812.ws2812_board);
  ]

let all = examples @ fanout

(* r4-usbfs: by name only, not in [all]: its line features are package
   tokens (+stuff +nrzi +lend +pair on the mux packages' port 1;
   docs/studies/usb-fs.md) *)
let by_name = all @ [ ("usb_fs", Usb_fs.usb_fs_board) ]
