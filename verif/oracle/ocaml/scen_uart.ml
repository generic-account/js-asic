(* UART (dsl/examples/uart.ml, 8E1): the transmitter sends random bytes at
   a random divisor; the Python side decodes the wire with sigrok's uart
   decoder and compares with the bytes the host pushed. *)
open Harness
module I = Interp

let uart_tx st =
  let div = Scen.int_in st 16 2000 in
  let n = Scen.int_in st 1 24 in
  let data = Scen.bytes st n in
  Tap.notef "baud_divisor" "%d" div;
  let bn = bench [ solo "uart.transmitter" ] [ ("tx", [ (0, uo 0) ]) ] in
  let c = chip bn 0 in
  I.write c "transmitter" "baud_divisor" (bits 16 div);
  (* gaps: some bytes pushed late, so the line idles between characters *)
  let late = List.filteri (fun i _ -> i > 0 && Random.State.int st 4 = 0) data |> List.length in
  let first = List.filteri (fun i _ -> i < n - late) data and rest = List.filteri (fun i _ -> i >= n - late) data in
  List.iter (fun v -> ignore (I.push c "transmitter" "tx_data" (bits 8 v))) first;
  I.start c "transmitter" "send_bytes";
  run bn (Scen.int_in st 1 (12 * div));
  List.iter
    (fun v ->
      run_until bn (fun () -> I.level c "transmitter" "tx_data" = 0);
      run bn (Scen.int_in st 0 (30 * div));
      ignore (I.push c "transmitter" "tx_data" (bits 8 v)))
    rest;
  run_until bn (fun () -> I.level c "transmitter" "tx_data" = 0);
  (* the FIFO empty, up to three characters still to go: the one on the
     wire and the port's two queued items (core.ml: a port holds 2) *)
  run bn (3 * 13 * div)

let () = Scen.register "uart_tx" uart_tx
