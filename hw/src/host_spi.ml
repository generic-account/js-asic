(* Mode 0, MSB first. clock is 60 MHz, clear synchronous active high.
   With sclk idle low, assert cs_n at least two samples before the first
   rise. Each high and low lasts >=2 clock samples (15 MHz max, no timeout).
   Change mosi on falls, sample miso on rises. Leave cs_n high >=2 samples
   between frames. Hold cs_n low through the third sample counting the
   final rise as sample one to commit a complete byte. All inputs use two
   flops; only miso_oe also follows raw cs_n, so it lets go at once.

   Command [read, fixed, 000000], address high then low, then write bytes
   or one dummy byte and read bytes. Reserved bits ignored. Combinational
   bus strobes commit on the eighth synchronized rise of each data byte.
   Abort drops incomplete bytes without popping. Address wraps at 16 bits.

   A trailing falling edge cannot distinguish stop from another byte.
   Thus slaves must also preview rdata one cycle after presenting addr,
   stable until read (FIFO head), without popping. A read-only-on-strobe
   slave needs an adapter or a wire protocol with advance length.
   Combinational miso uses the preview for bit 7 and a snapshot thereafter.
   It changes after the synchronized fall (one cycle of setup at minimum
   low time, before pad delays), even for long high phases. *)
open! Base
open Hardcaml
open Signal

module I = struct
  type 'a t =
    { clock : 'a
    ; clear : 'a
    ; sclk : 'a
    ; cs_n : 'a
    ; mosi : 'a
    ; slave : 'a Reg_bus.Slave.t [@rtlprefix "bus_"]
    }
  [@@deriving hardcaml]
end

module O = struct
  type 'a t =
    { miso : 'a
    ; miso_oe : 'a
    ; bus : 'a Reg_bus.Master.t [@rtlprefix "bus_"]
    }
  [@@deriving hardcaml]
end

(* [reset]: an asynchronous reset for every flop as well (the barrel chip
   drives it from its reset net, so no flop's reset pin is tied off). *)
let create_with_monitor ?reset (i : _ I.t) =
  let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear ?reset () in
  let sync x = reg spec (reg spec x) in
  let selected = sync ~:(i.cs_n) in
  let sclk = sync i.sclk in
  let mosi = sync i.mosi in
  let previous = reg spec sclk in
  let rise = selected &: sclk &: ~:previous &: ~:(i.clear) in
  let frame = Reg_spec.create ~clock:i.clock ~clear:(i.clear |: ~:selected) ?reset () in
  let count = reg_fb frame ~enable:rise ~width:3 ~f:(fun x -> x +:. 1) in
  let last = rise &: (count ==:. 7) in
  let rx = reg_fb spec ~enable:rise ~width:7 ~f:(fun x -> concat_msb [ sel_bottom x 6; mosi ]) in
  let byte = concat_msb [ rx; mosi ] in
  (* 0 command, 1 address high, 2 address low, 3 dummy, 4 data *)
  let phase = wire 3 in
  let command = reg spec ~enable:(last &: (phase ==:. 0)) (sel_top byte 2) in
  let reading = msb command in
  let fixed = lsb command in
  let data = phase ==:. 4 in
  let skip_dummy = (phase ==:. 2) &: ~:reading in
  phase <== reg frame ~enable:(last &: ~:data)
              (mux2 skip_dummy (of_int ~width:3 4) (phase +:. 1));
  let addr =
    reg_fb spec ~width:16 ~enable:last ~f:(fun a ->
      mux2 ((phase ==:. 1) |: (phase ==:. 2))
        (concat_msb [ sel_bottom a 8; byte ])
        (mux2 (data &: ~:fixed) (a +:. 1) a))
  in
  let tx = reg_fb spec ~enable:rise ~width:7 ~f:(fun x ->
    mux2 (count ==:. 0) (sel_bottom i.slave.rdata 7)
      (concat_msb [ sel_bottom x 6; gnd ])) in
  let bit = data &: reading &: mux2 (count ==:. 0) (msb i.slave.rdata) (msb tx) in
  let held = reg spec ~enable:rise bit in
  let commit = last &: data in
  let bus : _ Reg_bus.Master.t =
    { addr; wdata = byte; write = commit &: ~:reading; read = commit &: reading }
  in
  let output : _ O.t =
    { bus
    ; miso = mux2 (previous &: sclk) held bit
    ; miso_oe = selected &: ~:(i.cs_n) &: ~:(i.clear)
    }
  in
  output, (selected, rise, mosi, count)
;;

let create ?reset i = fst (create_with_monitor ?reset i)
