open Hardcaml
open Signal
let run name seq =
  let clock = input "clock" 1 and rst_n = input "rst_n" 1 in
  let rspec = Reg_spec.create ~clock ~reset:(~:rst_n) () in
  let reset = ~:(reg rspec (reg rspec vdd)) in
  let spec = Reg_spec.create ~clock ~reset () in
  let cnt = reg_fb spec ~width:4 ~f:(fun x -> x +:. 1) in
  let c = Circuit.create_exn ~name:"t" [ output "cnt" cnt; output "reset" reset ] in
  let sim = Cyclesim.create c in
  let i = Cyclesim.in_port sim "rst_n" in
  let o = Cyclesim.out_port sim "cnt" and r = Cyclesim.out_port sim "reset" in
  Printf.printf "%s:" name;
  List.iter (fun v -> i := Bits.of_int ~width:1 v; Cyclesim.cycle sim; Printf.printf " %d:r%d,c%d" v (Bits.to_int !r) (Bits.to_int !o)) seq;
  print_newline ()
let () =
  run "low-from-0" [0;0;1;1;1;1;1];
  run "high-then-low" [1;0;0;1;1;1;1;1];
  run "midrun" [1;0;0;1;1;1;1;1;1;1;0;0;1;1;1;1]
let () =
  let clock = input "clock" 1 and rst = input "rst" 1 in
  let spec = Reg_spec.create ~clock ~reset:rst () in
  let cnt = reg_fb spec ~width:4 ~f:(fun x -> x +:. 1) in
  let sim = Cyclesim.create (Circuit.create_exn ~name:"u" [ output "cnt" cnt ]) in
  let i = Cyclesim.in_port sim "rst" and o = Cyclesim.out_port sim "cnt" in
  print_string "direct port:";
  List.iter (fun v -> i := Bits.of_int ~width:1 v; Cyclesim.cycle sim; Printf.printf " %d:c%d" v (Bits.to_int !o)) [0;1;1;0;0;0;1;0];
  print_newline ();
  let rstn = input "rstn" 1 in
  let spec = Reg_spec.create ~clock ~reset:(~:rstn) () in
  let cnt = reg_fb spec ~width:4 ~f:(fun x -> x +:. 1) in
  let sim = Cyclesim.create (Circuit.create_exn ~name:"v" [ output "cnt" cnt ]) in
  let i = Cyclesim.in_port sim "rstn" and o = Cyclesim.out_port sim "cnt" in
  print_string "inverted port:";
  List.iter (fun v -> i := Bits.of_int ~width:1 v; Cyclesim.cycle sim; Printf.printf " %d:c%d" v (Bits.to_int !o)) [1;0;0;1;1;1;0;1];
  print_newline ()
