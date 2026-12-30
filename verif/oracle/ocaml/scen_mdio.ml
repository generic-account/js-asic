(* MDIO clause 22 (dsl/fanout/mdio.ml): the controller against
   t_fanout_sync.ml's PHY model at a random address with random registers;
   random writes, reads (sometimes of an absent PHY), polls, and now and
   then a suppressed preamble. Each transaction's expected frames go in
   the notes; the Python side decodes MDC/MDIO with sigrok's mdio decoder. *)
open Protodsl
open Harness
module I = Interp
module S = T_fanout_sync

(* faults: reads of absent PHYs and suppressed preambles, after which the
   decoder loses framing for a while (checks/mdio.py); kept apart so the
   clean scenario checks every frame. *)
let mdio ~faults st =
  let bn = bench [ Proto.ir Mdio.mdio_board ] [ ("mdc", [ (0, Proto.uo 0) ]); ("mdio", [ (0, Proto.uio 0) ]) ] in
  let c = chip bn 0 and m = "mdio_controller" in
  let addr = Random.State.int st 32 in
  let regs = Array.init 32 (fun _ -> Random.State.int st 0x10000) in
  let phy = S.mdio_phy ~addr { S.regs; bmsr_reads = 0; ready_on = 0 } (bench_world bn 0) in
  Tap.notef "phy" "%d" addr;
  for i = 1 to Scen.int_in st 1 6 do
    let kind = Scen.pick st [ "read"; "read"; "write"; "write"; "poll" ] in
    let p = if faults && Random.State.int st 3 = 0 then (addr + 1 + Random.State.int st 31) land 31 else addr in
    let r = Random.State.int st 32 and d = Random.State.int st 0x10000 in
    let nopre = if faults && Random.State.int st 4 = 0 then 1 else 0 in
    let params = [ ("phy", 5, p); ("register", 5, r); ("no_preamble", 1, nopre) ] in
    let params, frames =
      match kind with
      | "write" -> (params @ [ ("wdata", 16, d) ], 1)
      | "read" -> (params, 1)
      | _ ->
          (* match at once, or never: tries + 1 reads *)
          let tries = Random.State.int st 3 in
          let mask = Random.State.int st 0x10000 in
          let want = if p = addr && Random.State.bool st then regs.(r) else regs.(r) lxor (mask land -mask) in
          let matches = regs.(r) land mask = want land mask in
          (params @ [ ("mask", 16, mask); ("want", 16, want); ("interval", 24, Scen.int_in st 0 300); ("tries", 8, tries) ],
           if p <> addr || matches then 1 else tries + 1)
    in
    (* an absent PHY: the read's TA bit 2 stays high and the controller stops there *)
    Tap.notef (Printf.sprintf "tx%d" i) "%s %d %d %#x %d %d" kind p r d nopre frames;
    List.iter (fun (n, w, v) -> I.write c m n (bits w v)) params;
    I.start c m kind;
    step bn;
    sim bn ~until:(fun () -> not (S.busy c m)) phy;
    if kind <> "write" then ignore (I.read c m "value");
    sim_for bn (Scen.int_in st 0 50) phy
  done;
  sim_for bn 30 phy

let () =
  Scen.register "mdio" (mdio ~faults:false);
  Scen.register "mdio_faults" (mdio ~faults:true)
