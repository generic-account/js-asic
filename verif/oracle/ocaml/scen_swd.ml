(* SWD (dsl/examples/swd.ml on the probe_and_can board): the host against
   t_examples.ml's target model, with a random sequence of DP/AP reads and
   writes (random A[3:2], data), each answered by 0..3 WAITs (sometimes 8:
   the host's Wait_timeout) then OK, or a read with a bad data parity, and
   line resets. The notes give each transaction's script; the Python side
   decodes SWCLK/SWDIO with sigrok's swd decoder. *)
open Harness
module I = Interp
module E = E2e_peers.Peers

let swd st =
  let p = multi "probe_and_can" in
  let bn = bench [ p ] [ ("swclk", [ (0, at p "swd_host" "swclk") ]); ("swdio", [ (0, at p "swd_host" "swdio") ]) ] in
  let c = chip bn 0 and h = "swd_host" in
  (* the model's SWDIO drive: ours (a world whose pin is [out]), gated *)
  let out = ref None in
  let m, model = E.swd_target [] { (bench_world bn 0) with pin = (fun _ -> out) } in
  (* the model takes any 1 at a rise as a start bit and does not check a
     request's stop, park and parity bits, so it would answer a line
     reset's ones: it is detached for line_reset, then resynchronised *)
  let attached = ref true in
  drive bn "swdio" (fun _ -> if !attached then (model (); Option.map (fun v -> { I.value = v; enable = true }) !out) else None);
  let n = Scen.int_in st 1 8 in
  for i = 1 to n do
    let kind = Scen.pick st [ "read"; "read"; "write"; "write"; "line_reset" ] in
    let waits = if Random.State.int st 10 = 0 then 8 else Scen.pick st [ 0; 0; 0; 1; 2; 3 ] in
    let ap = Random.State.int st 2 and addr = Random.State.int st 4 in
    let d = Random.State.bits st lor (Random.State.int st 4 lsl 30) in
    (* a DP CTRL/STAT write with bit 0 sets ORUNDETECT, which swd.ml does
       not support (no data phase after WAIT): keep it to 1 case in 10 *)
    let d = if kind = "write" && ap = 0 && addr = 1 && Random.State.int st 10 > 0 then d land lnot 1 else d in
    let bad = kind = "read" && Random.State.int st 6 = 0 in
    let final = if waits >= 8 then [] else [ (match kind with "read" -> if bad then E.Bad_parity d else E.Ok_read d | _ -> E.Ok_write) ] in
    if kind <> "line_reset" then m.resp <- List.init (min waits 8) (fun _ -> E.Wait) @ final;
    Tap.notef (Printf.sprintf "tx%d" i) "%s %d %d %d %#x %b" kind ap addr waits d bad;
    I.write c h "ap" (bits 1 ap);
    I.write c h "addr" (bits 2 addr);
    if kind = "write" then I.write c h "wdata" (bits 32 d);
    attached := kind <> "line_reset";
    I.start c h kind;
    run_until ~limit:200_000 bn (fun () -> I.status c h <> I.Busy && I.status c h <> I.Idle);
    if kind = "line_reset" then (
      m.n <- 0;
      m.out <- None;
      m.sent <- [];
      m.prev_clk <- (I.outputs c).(at p "swd_host" "swclk").value;
      attached := true);
    if kind = "read" then ignore (I.read c h "rdata");
    run bn (Scen.int_in st 0 60)
  done;
  run bn 40

let () = Scen.register "swd" swd
