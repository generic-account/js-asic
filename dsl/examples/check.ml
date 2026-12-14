(* Building the programs runs every check; print what each one uses. *)
let () =
  List.iter
    (fun p -> print_string (Protodsl.Proto.summary p))
    Boards.[ spi_pair; i2c_pair; uart_proxy; probe_and_can; ethernet; uart ]
