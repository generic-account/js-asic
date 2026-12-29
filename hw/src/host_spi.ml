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
   low time, before pad delays), even for long high phases.

   Byte snapshot ([?snap], chip token "hsnap", rev-chip #5): [snap] is the
   high byte of the 16-bit value at an even address, aligned with rdata
   (valid: the address holds one). A read byte's sample is its first rise
   (the low 7 bits go to the shift register; bit 7 was previewed). At the
   sample of an even address in an incrementing read frame with [snap]
   valid, its value is kept (8 flops); the next byte of the frame (the odd
   address) shows the kept byte instead of rdata, bit 7 included, so the
   two bytes of a 16-bit value come from the same cycle (a counter or a
   level read untorn). Any sample, or the end of the frame, drops it.
   Without [snap] none of this is built. *)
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
type snapmon =
  { sample : Signal.t (* a read data byte's first rise: its value taken *)
  ; eff : Signal.t (* the byte shown: rdata, or the kept byte *)
  ; kept : Signal.t (* the odd byte shows the kept one *)
  ; in_read : Signal.t (* the frame is in its read data bytes *)
  ; fixed : Signal.t
  }

let create_with_monitor ?reset ?snap (i : _ I.t) =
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
  let sample = rise &: (count ==:. 0) &: data &: reading in
  let rdata, kept =
    match snap with
    | None -> i.slave.rdata, gnd
    | Some (hi : _ With_valid.t) ->
      let even = ~:(lsb addr) in
      let byte = reg spec ~enable:(sample &: even) hi.value in
      let kept = reg frame ~enable:sample (even &: ~:fixed &: hi.valid) in
      mux2 kept byte i.slave.rdata, kept
  in
  let tx = reg_fb spec ~enable:rise ~width:7 ~f:(fun x ->
    mux2 (count ==:. 0) (sel_bottom rdata 7)
      (concat_msb [ sel_bottom x 6; gnd ])) in
  let bit = data &: reading &: mux2 (count ==:. 0) (msb rdata) (msb tx) in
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
  output, (selected, rise, mosi, count), { sample; eff = rdata; kept; in_read = data &: reading; fixed }
;;

let create ?reset ?snap i =
  let o, _, _ = create_with_monitor ?reset ?snap i in
  o
