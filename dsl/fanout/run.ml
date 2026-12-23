(* Every program here, built (so all checks run) and summarised. *)
let programs = [
  Biss.encoder_board;
  Can_fd.can_fd_board;
  Cec.cec_board;
  Dali.dali_board;
  Dmx512.dmx512_board;
  Dshot.quad;
  Dshot.quad_bidir;
  Hdlc.hdlc_board;
  I2s.i2s_slave_board;
  I2s.i2s_master_board;
  Ir_nec.ir_nec_board;
  Jtag.jtag_board;
  Lin.lin_board;
  Mdio.mdio_board;
  Modbus.modbus_board;
  Onewire.onewire_board;
  Ps2.ps2_board;
  Qspi.qspi_board;
  Sd.sd_board;
  Sent.sent_board;
  Usb_ls.usb_ls_board;
  Wiegand.wiegand_board;
  Ws2812.ws2812_board;
]

let () = List.iter (fun p -> print_string (Protodsl.Proto.summary p)) programs
