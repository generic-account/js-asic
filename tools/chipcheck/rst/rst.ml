open Hardcaml
open Signal
let () =
  let clock = input "clock" 1 and rst_n = input "rst_n" 1 in
  let rspec = Reg_spec.create ~clock ~reset:(~:rst_n) () in
  let reset = ~:(reg rspec (reg rspec vdd)) in
  let spec = Reg_spec.create ~clock ~reset () in
  let cnt = reg_fb spec ~width:4 ~f:(fun x -> x +:. 1) in
  let c = Circuit.create_exn ~name:"t" [ output "cnt" cnt; output "reset" reset ] in
  let sim = Cyclesim.create c in
  let i = Cyclesim.in_port sim "rst_n" in
  let o = Cyclesim.out_port sim "cnt" and r = Cyclesim.out_port sim "reset" in
  for n = 0 to 7 do
    i := if n < 2 then Bits.gnd else Bits.vdd;
    Cyclesim.cycle sim;
    Printf.printf "edge %d rst_n %d -> reset %d cnt %d\n" n (if n < 2 then 0 else 1) (Bits.to_int !r) (Bits.to_int !o)
  done
