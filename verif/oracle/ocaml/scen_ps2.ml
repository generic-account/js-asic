(* PS/2 (dsl/fanout/ps2.ml, the keyboard side) against the board tests'
   PC model (T_fanout_pulse.ps2_bench): random keys pushed at reset, and
   0..3 random PC commands at random times, each with a good or a bad
   parity bit; sometimes an outside inhibit (CLK held low 100..200 us) at
   a random time. Notes: "plan" (cycle:byte:good), "inhibit". The Python
   side decodes CLK/DATA with sigrok's ps2 (checks/ps2.py). *)
open Protodsl
open Harness
module I = Interp
module P = T_fanout_pulse

let ps2_rand st =
  let keys = Scen.bytes st (Scen.int_in st 0 3) in
  let ncmd = Scen.int_in st (if keys = [] then 1 else 0) 2 in
  let t = ref (Scen.int_in st 5_000 80_000) in
  let plan =
    List.init ncmd (fun i ->
        let v = Scen.pick st ([ 0xED; 0xEE; 0xF4; 0xF2; Random.State.int st 256 ] @ if i > 0 then [ 0xFE ] else []) in
        let at = !t in
        t := !t + Scen.int_in st 40_000 140_000;
        (at, v, Random.State.int st 4 > 0))
  in
  Tap.note "plan" (String.concat " " (List.map (fun (a, v, g) -> Printf.sprintf "%d:%02x:%d" a v (if g then 1 else 0)) plan));
  let bn, _m = P.ps2_bench plan in
  let c = chip bn 0 and d = "keyboard_device" in
  List.iter (fun k -> ignore (I.push c d "keys" (bits 8 k))) keys;
  (match Random.State.int st 3 with
  | 0 ->
      let a = Scen.int_in st 3_000 (!t + 100_000) and l = Scen.int_in st 6_000 12_000 in
      Tap.notef "inhibit" "%d:%d" a l;
      let old = bn.ext.(net bn "clk") in
      drive bn "clk" (fun now -> let x = old now in if now >= a && now < a + l then P.pull_low true else x)
  | _ -> ());
  I.start c d "serve";
  P.run_fast bn (!t + 180_000 + (List.length keys * 60_000));
  ignore (drain c d "commands")

let () = Scen.register "ps2_rand" ps2_rand
