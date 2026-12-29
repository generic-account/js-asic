(* SPI mode 0 (CPOL 0, CPHA 0), MSB first, at the pins: an adversarial
   controller for the chip's target, written from the standard (and
   verif/spec/frames.ml Spi.target), not from the port.

   The controller's freedom, cycle by cycle (by construction, no
   assumptions): CS_n falls when it has been high [csgap] cycles (it has been high long at cycle 0); SCK
   toggles only while selected, each level held at least [hmin] cycles
   (and the first rise at least [csetup] after the CS fall); CS_n rises with
   SCK low, [hmin] after its last change, at any bit (mid-byte too); MOSI is
   free (junk) except from [setup] cycles before each SCK rise to [hold]
   cycles after it. Each pad shows each change of its wire in its cycle or
   one cycle late, free per change (the synchroniser's first flop).

   Returns the wires as the controller sees them and the events it
   decodes: [rise] (an SCK rise while selected: [mosi] is the bit sent,
   the bit received is the MISO wire then), [cs_fall], [cs_rise]. *)
open! Base
open Hardcaml
open Signal
open Env

type t =
  { sck : Signal.t
  ; mosi : Signal.t
  ; cs_n : Signal.t
  ; pad_sck : Signal.t
  ; pad_mosi : Signal.t
  ; pad_cs_n : Signal.t
  ; rise : Signal.t
  ; cs_fall : Signal.t
  ; cs_rise : Signal.t
  }

let late ?(idle = gnd) ctx ~name w =
  let s = espec ctx in
  let m = free ctx (name ^ "_late") 1 in
  (* the wire's level the cycle before (cleared to its idle level) *)
  let wprev = reg s (w ^: idle) ^: idle in
  mux2 ((w ^: wprev) &: m) wprev w
;;

let controller ?(force_one = gnd) ctx ~name ~hmin ~csetup ~setup ~hold ~csgap =
  let s = espec ctx in
  let t_cs = free ctx (name ^ "_cs") 1
  and t_sck = free ctx (name ^ "_sck") 1
  and v_mosi = free ctx (name ^ "_mosi") 1 in
  let cw = 8 in
  let sat x = mux2 (x ==:. 255) x (x +:. 1) in
  (* cs_n is stored inverted (sel = ~cs_n) so that the cleared state is idle *)
  let sel = wire 1
  and sck = wire 1
  and mosi = wire 1
  and cs_left = wire cw
  and since_sck = wire cw
  and since_mosi = wire cw in
  (* cycles since CS last changed, saturating at 255, stored as 255 minus
     it so that the cleared (boot) value says CS has been high long: the
     host was idle through the setup, so CS may fall at cycle 0 *)
  let since_cs = ~:cs_left in
  let cs_fall = ~:sel &: t_cs &: ~:sck &: (since_cs >=:. csgap) in
  let cs_rise = sel &: t_cs &: ~:sck &: (since_cs >=:. hmin) &: (since_sck >=:. hmin) in
  let can_rise = ~:sck &: (since_mosi >=:. setup) in
  let tog = sel &: t_sck &: ~:cs_rise &: (since_sck >=:. hmin) &: (since_cs >=:. csetup) &: (sck |: can_rise) in
  let rise = tog &: ~:sck in
  (* MOSI may change unless within [setup] before or [hold] after a rise *)
  let mosi_ok = (~:sel |: ~:sck |: (since_sck >=:. hold)) &: ~:rise in
  let mosi' = mux2 mosi_ok (v_mosi |: force_one) mosi in
  let mchg = mosi' ^: mosi in
  let sel' = mux2 cs_fall vdd (mux2 cs_rise gnd sel) in
  sel <== reg s sel';
  sck <== reg s (mux2 tog ~:sck sck);
  mosi <== reg s mosi';
  cs_left <== reg s (mux2 (cs_fall |: cs_rise) (ones cw) (mux2 (cs_left ==:. 0) cs_left (cs_left -:. 1)));
  since_sck <== reg s (mux2 tog (zero cw) (sat since_sck));
  (* a MOSI change in the same cycle as a rise is refused by can_rise's
     use of the old count; one after it restarts the count *)
  since_mosi <== reg s (mux2 mchg (zero cw) (sat since_mosi));
  (* the wires in the next cycle (the decisions above take effect at the
     edge): events are reported in the cycle the wire changes *)
  let cs_n = ~:sel in
  let rise_w = sel &: sck &: ~:(reg s sck) in
  let fall_cs = sel &: ~:(reg s sel) in
  let rise_cs = ~:sel &: reg s sel in
  { sck
  ; mosi
  ; cs_n
  ; pad_sck = late ctx ~name:(name ^ "_sck") sck
  ; pad_mosi = late ctx ~name:(name ^ "_mosi") mosi
  ; pad_cs_n = late ~idle:vdd ctx ~name:(name ^ "_csn") cs_n
  ; rise = rise_w
  ; cs_fall = fall_cs
  ; cs_rise = rise_cs
  }
;;
