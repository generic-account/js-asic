(* The chip's figures that dsl/ must repeat (protodsl cannot depend on
   hw/src) checked equal to hw/src's, every one, over its whole domain:
   so each copy is pinned to the one definition at build-test time
   (docs/single-source.md, D5). A copy that cannot be imported goes here. *)
module R = Protodsl.Barrel_model
module P = Protodsl.Proto.Barrel
module CN = Protodsl.Cond_net
module J = Js_asic
module Pkg = Chip_pkg.Pkg

let fails = ref 0
let check name ok = if not ok then (incr fails; Printf.printf "FAIL %s\n" name)

let () =
  check "threads" (P.threads = J.Barrel.threads);
  check "ports" (P.ports = J.Barrel.ports);
  check "pins" (J.Bisa.ports = Pkg.pins && J.Cond.chip.pins = Pkg.pins && J.Bchip.ports = J.Barrel.ports);
  check "~on entries" (P.ons = J.Barrel.on_entries);
  check "cond entries" (P.watches = J.Cond.chip.entries && CN.entries = J.Cond.chip.entries && J.Bisa.cond_entries = J.Cond.chip.entries);
  check "cond low entries" (CN.low_entries = J.Cond.chip.cnt_entries);
  check "cond counter" (CN.max_thr = (1 lsl J.Cond.chip.cnt_bits) - 1);
  check "soft flags" (P.flags = J.Cond.chip.flags);
  check "cond ticks" (List.for_all (fun (ts, u) -> J.Cond.tick_unit ~tick:J.Cond.chip.tick ts = u) CN.ticks && List.length CN.ticks = 3);
  (* tport's tick select (x8) at the chip's tick, and its phase counter *)
  let t = J.Tport.default.feat.tick in
  (* tport.ml's x8: 1, every 2^(t/2)-th, every 2^t-th cycle, the rule Cond.tick_unit states *)
  check "tport ticks" (List.for_all (fun (x8, u) -> J.Cond.tick_unit ~tick:t x8 = u) R.ticks && List.length R.ticks = 3);
  check "tport phase_max" (R.phase_max = (1 lsl J.Tport.default.w) - 1)

(* The chip package (hw/pkg/pkg.ml, CHIP_PKG): the one record; every
   reader's figure is its (compile/test/dune runs this under every
   package) *)
let () =
  let pkg = Pkg.current in
  check (Printf.sprintf "package %s: threads" pkg.name) (P.threads = pkg.threads && J.Barrel.threads = pkg.threads);
  check (Printf.sprintf "package %s: ports" pkg.name) (P.ports = pkg.ports && J.Barrel.ports = pkg.ports);
  check (Printf.sprintf "package %s: ~on entries" pkg.name) (P.ons = pkg.on_entries && J.Barrel.on_entries = pkg.on_entries);
  check (Printf.sprintf "package %s: slot entries" pkg.name)
    (P.slots = Pkg.slot_entries pkg && Jscompile.Barrel_image.max_slots = Pkg.slot_entries pkg);
  let cp = J.Bchip.cond_params () in
  check (Printf.sprintf "package %s: cond stamps / filters" pkg.name) (cp.stamp_entries = pkg.cond_stamps && cp.filt_entries = pkg.cond_filters);
  check (Printf.sprintf "package %s: host gap" pkg.name) (J.Bhost.host_gap = J.Host_spi_model.host_gap)

(* The checker charges each op [worst_separation] (docs/single-source.md
   C): it must bound [separation] for every pair of ops. Every field the
   rule can read is enumerated: all 16 flag combinations of each op, the
   register masks it compares (the earlier op's writes, the later op's
   reads) over all 256 x 256, the other two masks at 0 and 0xFF. *)
let () =
  let w = R.worst_separation in
  let ok = ref true in
  let bools k = (k land 1 <> 0, k land 2 <> 0, k land 4 <> 0, k land 8 <> 0) in
  for fj = 0 to 15 do
    for fi = 0 to 15 do
      let late, port_op, port_user, control = bools fj and late', port_op', port_user', control' = bools fi in
      for writes = 0 to 255 do
        for reads = 0 to 255 do
          for other = 0 to 3 do
            let j : R.facts = { reads = (if other land 1 = 0 then 0 else 0xFF); writes; late; port_op; port_user; control }
            and i : R.facts = { reads; writes = (if other land 2 = 0 then 0 else 0xFF); late = late'; port_op = port_op'; port_user = port_user'; control = control' } in
            if R.separation j i > w then ok := false
          done
        done
      done
    done
  done;
  check "worst_separation bounds separation (exhaustive)" !ok

(* docs/flow.md's interface table states each version: it must be the code's *)
let () =
  let doc = In_channel.with_open_text "../../docs/flow.md" In_channel.input_all in
  List.iter
    (fun (m, v) ->
      let key = Printf.sprintf "`%s.version` %d" m v in
      let found = ref false in
      String.split_on_char '\n' doc
      |> List.iter (fun l ->
             let rec scan i = i + String.length key <= String.length l && (String.sub l i (String.length key) = key || scan (i + 1)) in
             if scan 0 then found := true);
      check (Printf.sprintf "docs/flow.md states %s" key) !found)
    [ ("Ir", Protodsl.Ir.version); ("Bisa", J.Bisa.version); ("Tport", J.Tport.version); ("Cond", J.Cond.version);
      ("Bhost", J.Bhost.version); ("Trace", Protodsl.Trace.version) ]

let () = if !fails = 0 then print_endline "test_single: ok" else (Printf.printf "test_single: %d failures\n" !fails; exit 1)
