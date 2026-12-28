(* The cosim server: one chip running a program, driven line by line over
   stdin/stdout by the Python side (verif/oracle/cosim.py), so an
   independent bus model (cocotbext, in a cocotb simulation) can talk to
   our receiver or transmitter cycle by cycle.

   Requests (one per line) and replies:
     s N EXT          step N cycles; EXT: 24 chars, the outside drive per pin
                      (ui0..7 uo0..7 uio0..7) '0' '1' or 'z'. A pin's wire is
                      resolve [chip; outside] (low wins, else high, else pull-up).
                      -> "o OUTS WIRES": the chip's drive for the next cycle
                      (0/1/z, 24 chars) and the wire levels of the last cycle stepped
     outs             -> "o OUTS"
     write INST NAME HEX       -> "ok"   (a param; width from the param)
     push INST FIFO W HEX      -> "ok" | "full"
     pop INST FIFO             -> "v HEX" | "none"
     read INST NAME            -> "v HEX"
     level INST FIFO           -> "v N"
     start INST TR | stop INST -> "ok"
     status INST               -> "idle" | "busy" | "done" | "failed K" | "stopped"
     cycle                     -> "v N"
     final INST FIFO           -> "v HEX HEX ..." every word the chip's own
                               receiver has delivered (on the RTL: the
                               RTL's pops, then the rest; Interp.final_pops)
     mode                      -> "v interp" | "v rtl"
     status_now INST           -> as status (on the RTL: the RTL's, as its
                               host last read it; polls)
     final_read INST NAME      -> "v HEX" (on the RTL: read from the RTL now)
     onrtl                     -> "v 1" | "v 0 WHY" (on the RTL target: is
                               the chip the RTL's, or why not)
   Errors reply "err MESSAGE". *)
open Protodsl
module I = Interp

let programs : (string * Ir.program Lazy.t) list ref = ref []
let register name p = programs := !programs @ [ (name, p) ]
let reg name p = register name (lazy (Proto.ir p))

let () =
  reg "uart" Boards.uart;
  reg "uart_proxy" Boards.uart_proxy;
  reg "spi_pair" Boards.spi_pair;
  reg "i2c_pair" Boards.i2c_pair;
  reg "probe_and_can" Boards.probe_and_can;
  reg "ethernet" Boards.ethernet;
  reg "can_fd_board" Can_fd.can_fd_board;
  reg "dali_board" Dali.dali_board;
  reg "dmx512_board" Dmx512.dmx512_board;
  reg "cec_board" Cec.cec_board;
  reg "dshot_quad" Dshot.quad;
  reg "dshot_quad_bidir" Dshot.quad_bidir;
  reg "mdio_board" Mdio.mdio_board;
  reg "lin_board" Lin.lin_board;
  reg "hdlc_board" Hdlc.hdlc_board;
  reg "encoder_board" Biss.encoder_board;
  reg "modbus_board" Modbus.modbus_board;
  reg "sent_board" Sent.sent_board;
  reg "onewire_board" Onewire.onewire_board;
  reg "jtag_board" Jtag.jtag_board;
  reg "i2s_slave_board" I2s.i2s_slave_board;
  reg "i2s_master_board" I2s.i2s_master_board;
  reg "wiegand_board" Wiegand.wiegand_board;
  reg "usb_ls_board" Usb_ls.usb_ls_board;
  reg "ws2812_board" Ws2812.ws2812_board;
  reg "ir_nec_board" Ir_nec.ir_nec_board;
  reg "qspi_board" Qspi.qspi_board;
  reg "sd_board" Sd.sd_board;
  reg "ps2_board" Ps2.ps2_board

let hex b = "0x" ^ Hardcaml.Constant.to_hex_string ~signedness:Unsigned (Hardcaml.Bits.to_constant b)

let of_hex w s =
  let s = if String.length s > 2 && (String.sub s 0 2 = "0x" || String.sub s 0 2 = "0X") then String.sub s 2 (String.length s - 2) else s in
  Hardcaml.Bits.of_hex ~signedness:Unsigned ~width:w s

let outs_str (o : I.out array) = String.init I.pins (fun i -> if not o.(i).enable then 'z' else if o.(i).value then '1' else '0')
let wires_str w = String.init I.pins (fun i -> if w.(i) then '1' else '0')

let main prog =
  let p =
    match List.assoc_opt prog !programs with
    | Some p -> Lazy.force p
    | None -> prerr_endline ("no program " ^ prog); exit 2
  in
  let t = I.create p in
  let last_wire = ref (Array.make I.pins true) in
  let reply s = print_string s; print_char '\n'; flush stdout in
  let rec loop () =
    match In_channel.input_line stdin with
    | None -> ()
    | Some line ->
        (try
           match String.split_on_char ' ' (String.trim line) with
           | [ "s"; n; ext ] ->
               for _ = 1 to int_of_string n do
                 let o = I.outputs t in
                 let w =
                   Array.init I.pins (fun i ->
                       let e = match ext.[i] with '0' -> [ { I.value = false; enable = true } ] | '1' -> [ { I.value = true; enable = true } ] | _ -> [] in
                       I.resolve (o.(i) :: e))
                 in
                 ignore (I.step t w);
                 last_wire := w
               done;
               reply ("o " ^ outs_str (I.outputs t) ^ " " ^ wires_str !last_wire)
           | [ "outs" ] -> reply ("o " ^ outs_str (I.outputs t))
           | [ "write"; inst; name; v ] ->
               let w = Hardcaml.Bits.width (I.read t inst name) in
               I.write t inst name (of_hex w v);
               reply "ok"
           | [ "push"; inst; ch; w; v ] -> reply (if I.push t inst ch (of_hex (int_of_string w) v) then "ok" else "full")
           | [ "pop"; inst; ch ] -> reply (match I.pop t inst ch with Some v -> "v " ^ hex v | None -> "none")
           | [ "read"; inst; name ] -> reply ("v " ^ hex (I.read t inst name))
           | [ "level"; inst; ch ] -> reply ("v " ^ string_of_int (I.level t inst ch))
           | [ "start"; inst; tr ] -> I.start t inst tr; reply "ok"
           | [ "stop"; inst ] -> I.stop t inst; reply "ok"
           | [ "status"; inst ] ->
               reply
                 (match I.status t inst with
                 | Idle -> "idle"
                 | Busy -> "busy"
                 | Done -> "done"
                 | Failed k -> "failed " ^ string_of_int k
                 | Stopped -> "stopped")
           | [ "cycle" ] -> reply ("v " ^ string_of_int (I.cycle t))
           | [ "final"; inst; ch ] -> reply (String.concat " " ("v" :: List.map hex (I.final_pops t inst ch)))
           | [ "mode" ] -> reply ("v " ^ I.mode)
           | [ "status_now"; inst ] -> reply (I.status_now t inst)
           | [ "final_read"; inst; name ] -> reply ("v " ^ hex (I.final_read t inst name))
           | [ "onrtl" ] -> reply (match I.rtl_note t with "" -> "v 1" | why -> "v 0 " ^ String.map (function '\n' -> ' ' | c -> c) why)
           | _ -> reply ("err bad request: " ^ line)
         with ex -> reply ("err " ^ String.map (function '\n' -> ' ' | c -> c) (Printexc.to_string ex)));
        loop ()
  in
  loop ()
