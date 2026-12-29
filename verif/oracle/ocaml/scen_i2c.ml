(* I2C (dsl/examples/i2c.ml): our controller (read_register) against our
   target on one open-drain bus, random device address, register, value,
   a target at another address (NACK), and random clock stretching from an
   outside target (SCL held low after random SCL falls). The Python side
   decodes the bus with sigrok's i2c decoder (checks/i2c.py).

   Also registers "i2c_node" (one i2c_node on uio 0 = SDA, uio 1 = SCL)
   for the cocotbext-i2c cosim (cosim/rev_i2c.py). *)
open Protodsl
open Harness
module I = Interp

let () =
  Serve.reg "i2c_node"
    (Proto.Declare.program "i2c_node" (Proto.chip [ Proto.place I2c.i2c_node Proto.[ I2c.sda => uio 0; I2c.scl => uio 1 ] ]))

let status_str = function
  | I.Idle -> "idle"
  | Busy -> "busy"
  | Done -> "done"
  | Failed k -> Printf.sprintf "failed %d" k
  | Stopped -> "stopped"

(* 7-bit addresses, not the 10-bit prefix 11110xx (sigrok reads those as a 10-bit address) *)
let rec addr7 st = let a = Random.State.int st 128 in if a land 0x7C = 0x78 then addr7 st else a

let i2c_read st =
  let a = program "i2c_a" [ Proto.place I2c.i2c_node Proto.[ I2c.sda => uio 0; I2c.scl => uio 1 ] ] in
  let b = program "i2c_b" [ Proto.place I2c.i2c_node Proto.[ I2c.sda => uio 0; I2c.scl => uio 1 ] ] in
  let bn = bench [ a; b ] [ ("sda", [ (0, Proto.uio 0); (1, Proto.uio 0) ]); ("scl", [ (0, Proto.uio 1); (1, Proto.uio 1) ]) ] in
  let ca = chip bn 0 and cb = chip bn 1 in
  let dev = addr7 st in
  let mine = if Random.State.int st 5 = 0 then (dev + 1 + Random.State.int st 126) mod 128 else dev in
  let reg = Random.State.int st 256 and value = Random.State.int st 256 in
  I.write ca "i2c_node" "device" (bits 7 dev);
  I.write ca "i2c_node" "register" (bits 8 reg);
  I.write cb "i2c_node" "my_addr" (bits 7 mine);
  ignore (I.push cb "i2c_node" "read_data" (bits 8 value));
  (* stretching: after up to 3 random SCL falls, held low for 1..1500 cycles *)
  let stretches = List.init (Random.State.int st 4) (fun _ -> (1 + Random.State.int st 28, 1 + Random.State.int st 1500)) in
  Tap.notef "stretches" "%s" (String.concat " " (List.map (fun (f, l) -> Printf.sprintf "%d:%d" f l) stretches));
  let scl = net bn "scl" in
  let falls = ref 0 and prev = ref true and hold_until = ref (-1) in
  drive bn "scl" (fun c ->
      let lv = match bn.last.(scl) with Some v -> v | None -> true in
      if !prev && not lv then (
        incr falls;
        List.iter (fun (f, l) -> if f = !falls then hold_until := max !hold_until (c - 1 + l)) stretches);
      prev := lv;
      if c < !hold_until then Some { I.value = false; enable = true } else None);
  I.start ca "i2c_node" "read_register";
  I.start cb "i2c_node" "target";
  run_until ~limit:400_000 bn (fun () -> I.status ca "i2c_node" <> I.Busy);
  run bn 1500;
  Tap.note "status" (status_str (I.status ca "i2c_node"));
  ignore (I.read ca "i2c_node" "value");
  ignore (drain cb "i2c_node" "writes")

let () = Scen.register "i2c_read" i2c_read
