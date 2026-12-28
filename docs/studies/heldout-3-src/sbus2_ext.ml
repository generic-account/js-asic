(* lang-ext variant of sbus2.ml (same sensor, same numbers; see there for
   the S.BUS2 sources): [line ~inverted:true] with [chars ~parity:`Even
   ~stop:2] replaces the raw NRZ characters (G-INV), [line ~de:sb_oe]
   the oe drives, and the slot is placed by an anchor on the frame's
   first start bit ([receive ~mark], [send ~from ~at:(exactly t)]), not
   by a hold after runs of unknown cost (G-ANCHOR). *)
open Protodsl.Proto

let%pin sb_rx = input
let%pin sb_tx = output and sb_oe = output

let sb = line ~tx:sb_tx ~rx:sb_rx ~inverted:true ~de:sb_oe ~bit_order:Lsb_first (Timing.period (us 10))

let%param my_slot = bits 5
let%from_host tele = bits 16
let%to_host events = bits 8
let%var endb = bits 8 and pok = bits 1 and value = bits 16 and id = bits 8
let%anchor fs = anchor (* the frame's first start bit *)

type ev = Frame | Answered | Bad_end | Lost

let report e = push events (code e ~width:8)
let slot_id = concat_msb [ my_slot.:[0, 0]; my_slot.:[1, 1]; my_slot.:[2, 2]; my_slot.:[3, 3]; my_slot.:[4, 4]; of_int ~width:3 3 ]

type st = Sync | Frame_rx

(* a frame is 25 x 12 bits = 3000 us from its first start bit to its end;
   slot k starts 2000 + 660 k us after the end *)
let slot_at k = us (3000 + 2000 + (660 * k))

let sensor = function
  | Sync -> [ wait (stable (is sb_rx low) ~for_:(us 1000)); goto Frame_rx ]
  | Frame_rx ->
      [ receive ~mark:fs sb
          [ chars ~parity:`Even ~ok:pok ~stop:1 ~else_:[ goto Sync ]
              ([ expect (of_int ~width:8 0x0F) ~else_:[ goto Sync ] ] @ List.init 23 (fun _ -> reserved (zero 8)) @ [ field endb ]) ];
        branch ((endb &:. 0xCF) <>:. 0x04) [ report Bad_end; goto Sync ];
        report Frame;
        branch (endb.:[5, 4] <>: my_slot.:[4, 3]) [ goto Sync ];
        branch (has_data tele) [ pop tele ~into:value ];
        id := slot_id;
        (* a timed step, so the answer starts a fresh grid: ~at is for fresh
           transfers only (else it would continue the frame's grid) *)
        hold (cycles 1);
        (* ~at takes a constant: one send per slot of the group, as an
           if-else chain (separate branches would be paths with two sends) *)
        (let answer k = send ~from:fs ~at:(exactly (slot_at k)) sb [ chars ~parity:`Even ~stop:2 [ field id; field value.:[15, 8]; field value.:[7, 0] ] ] in
         let rec chain k = if k = 7 then answer 7 else branch (my_slot.:[2, 0] ==:. k) [ answer k ] ~else_:[ chain (k + 1) ] in
         chain 0);
        report Answered;
        goto Sync ]

let%transaction serve = [ machine Sync sensor ]
let%process sbus2_sensor = [ serve ]

let%program sbus2_board =
  chip [ place sbus2_sensor [ sb_rx => ui 0; sb_tx => uo 0; sb_oe => uo 1 ]; place sbus2_sensor [ sb_rx => ui 1; sb_tx => uo 2; sb_oe => uo 3 ] ]

let programs = [ ("sbus2_ext_board", sbus2_board) ]
