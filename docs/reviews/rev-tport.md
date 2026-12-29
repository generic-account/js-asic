# rev-tport

Static RTL and proof review, issue C. No simulations or proof runs.

1. **Bug · high confidence** — `hw/src/tport.ml:1232–1243,1278–1280`. TX+rep+keep, n=16, wd=0xffff, rnet held low returns 0xffff instead of 0. Rotation feeds transmitted bits into the result. Even without keep, n=1, wd=1 sends 1 then fifteen zeros instead of constant 1. Both violate `hw/src/bisa.ml:75–81`. Rotate only the active n bits and accumulate keep samples separately. `tport_props.ml:306–307,390` copies the rotation into its expected result.

2. **Bug · high confidence** — `hw/src/tport.ml:1417–1420`, `hw/src/bchip.ml:621`. Lead port, lanes+od, TX 0xf000. IO0 releases but IO1–3 actively drive high, contending with any low peer. Shared lane OE cannot express mixed open-drain levels. Reject lanes+od at configuration or provide per-lane OE. `tport_props.ml:80` disables lanes.

3. **Bug · high confidence** — `hw/src/tport.ml:1096–1098,1224,1312–1314`. Arm two nonrepeating falling-edge ES RX words before the first start. After one start and a complete character, hold high. The queued word starts after b without a second fall and returns idle ones. Re-arm on promotion of an ES RX successor too. `tport_props.ml:278–280,319` likewise gates only idle starts and repeats.

4. **Bug · high confidence** — `hw/src/tport.ml:1072–1077,1227,1410`. Switch from a low pin to stamp+rising on an already-high net. The first enabled cycle compares different sources and deposits a phantom timestamp. Seed eprev from the incoming source on mode CFG. `tport_props.ml:199–201` repeats this comparison.

5. **Bug · high confidence** — `hw/src/tport.ml:1180,1220,1272`, `hw/src/barrel.ml:883–891`. Idle AT at w with T=w+4 passes the late guard. At w+1 full blocks the only on-time successor slot. Earliest acceptance w+2, promotion w+3 coincides with segment expiry, pin changes w+5 at earliest. Mark delay 1 late and raise the documented minimum to 5, or bypass the buffer. `tport_props.ml:393–394` checks only the supplied late bit.

6. **Risk · high confidence** — `hw/src/tport.ml:1098–1101,1309–1313`. Clocked RX, a=2, rising samples at 0 and 4, falling change at 2. At 4 the hold expires in ph_ch, so the second sample is silently skipped. Require scaled hold strictly shorter than the change-to-sample interval or capture coincident reads. `tport_props.ml:274–281` also ignores sample edges outside ph_rw in clocked mode.

7. **Weakness · high confidence** — `hw/src/data1p.ml:84–94`, `hw/src/bchip.ml:496`. With t_req continuously high, host write B replaces pending A and a read miss returns old q regardless of hit. This requires violating the free-slot or host timing contract. `data1p_props.ml:95–100,110–122` assumes only legal thread enables, mirrors replacement and checks coherence on hits. Add integration assertions for no overwrite and hit at SPI sampling under the reserved slot and host gap. `formal/data1p.sby:4–5` uses prove with depth 8, not an eight-cycle service guarantee. Both SBY jobs use induction on reduced instances. Tport also substitutes flops for silicon latches (`tport_props.ml:71–81`).
