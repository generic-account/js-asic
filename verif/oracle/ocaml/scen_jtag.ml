(* JTAG (dsl/fanout/jtag.ml): the host against a TAP model with a random
   IR length (capture ..01), one data register of random length (BYPASS,
   all-ones IR, is 1 bit), random half periods; a random sequence of
   reset / scan_ir / scan_dr / run_test with random lengths and bits.
   The Python side decodes TCK/TMS/TDI/TDO with sigrok's jtag decoder and
   compares the shifts with what the host pushed and popped. *)
open Protodsl
open Harness
module I = Interp
module S = T_fanout_sync

let jtag st =
  let hp = Scen.int_in st 0 20 in
  let ir_len = Scen.int_in st 2 12 and dr_len = Scen.int_in st 1 80 in
  Tap.notef "half_period" "%d" hp;
  Tap.notef "ir_len" "%d" ir_len;
  Tap.notef "dr_len" "%d" dr_len;
  let bn =
    bench [ Proto.ir Jtag.jtag_board ]
      [ ("tck", [ (0, Proto.uo 0) ]); ("tms", [ (0, Proto.uo 1) ]); ("tdi", [ (0, Proto.uo 2) ]); ("tdo", [ (0, Proto.ui 0) ]);
        ("trst", [ (0, Proto.uio 0) ]) ]
  in
  let c = chip bn 0 and h = "jtag_host" in
  (* the TAP model: shift registers as bool arrays, bit 0 nearest TDO *)
  let state = ref S.Tlr and ir = ref 0 in
  let ir_sr = ref [||] and dr_sr = ref [||] in
  let dr_val = ref (Array.init dr_len (fun _ -> Random.State.bool st)) in
  let ir_all_ones v = v = (1 lsl ir_len) - 1 in
  let tdo = pin bn "tdo" and tck = watch (bench_world bn 0) "tck" in
  let shift sr tdi = let n = Array.length sr in if n = 0 then sr else Array.init n (fun i -> if i = n - 1 then tdi else sr.(i + 1)) in
  let tick () =
    let _, rose, fell = tck () in
    if not (lvl bn "trst") then state := S.Tlr;
    if rose then (
      let tdi = lvl bn "tdi" in
      (match !state with
      | S.Cap_ir -> ir_sr := Array.init ir_len (fun i -> i = 0 || (i >= 2 && Random.State.bool st))
      | S.Cap_dr -> dr_sr := if ir_all_ones !ir then [| false |] else Array.copy !dr_val
      | S.Sh_ir -> ir_sr := shift !ir_sr tdi
      | S.Sh_dr -> dr_sr := shift !dr_sr tdi
      | _ -> ());
      state := S.tap_next !state (lvl bn "tms");
      if !state = S.Tlr then ir := 0);
    if fell then (
      (match !state with
      | S.Upd_ir -> ir := Array.fold_right (fun b a -> (a lsl 1) lor if b then 1 else 0) !ir_sr 0
      | S.Upd_dr -> if not (ir_all_ones !ir) then dr_val := Array.copy !dr_sr
      | _ -> ());
      tdo :=
        Some
          (match !state with
          | S.Sh_ir -> Array.length !ir_sr > 0 && !ir_sr.(0)
          | S.Sh_dr -> Array.length !dr_sr > 0 && !dr_sr.(0)
          | _ -> Random.State.bool st (* undefined outside Shift: noise *)))
  in
  I.write c h "half_period" (bits 8 hp);
  let transact name params pushes =
    List.iter (fun (n, w, v) -> I.write c h n (bits w v)) params;
    List.iter (fun v -> ignore (I.push c h "tdi_bytes" (bits 8 v))) pushes;
    I.start c h name;
    step bn;
    sim bn ~until:(fun () -> not (S.busy c h)) tick;
    ignore (drain c h "tdo_bytes");
    sim_for bn (Scen.int_in st 0 40) tick
  in
  transact "reset" [] [];
  for _ = 1 to Scen.int_in st 1 8 do
    match Random.State.int st 5 with
    | 0 | 1 ->
        let len = if Random.State.int st 4 = 0 then Scen.int_in st 2 40 else ir_len in
        transact "scan_ir" [ ("length", 16, len) ] (Scen.bytes st ((len + 7) / 8))
    | 2 | 3 ->
        let len = if Random.State.int st 3 = 0 then Scen.int_in st 1 120 else dr_len in
        transact "scan_dr" [ ("length", 16, len) ] (Scen.bytes st ((len + 7) / 8))
    | _ -> if Random.State.int st 6 = 0 then transact "reset" [] [] else transact "run_test" [ ("run_clocks", 16, Scen.int_in st 0 40) ] []
  done

let () = Scen.register "jtag" jtag
