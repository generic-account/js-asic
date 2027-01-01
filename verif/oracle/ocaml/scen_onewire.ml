(* 1-Wire (dsl/fanout/onewire.ml): our master against the board tests'
   standard-speed device models (T_fanout_misc.ow_device: AN126 timing,
   ROM commands CC/55/F0, function BE sends the scratchpad). Random ROM
   ids (with their AN27 CRC), 1..3 devices, Skip or Match ROM (sometimes
   an absent id), random function bytes, reads with or without crc_last,
   the strong pullup, and ROM searches. The Python side decodes the bus
   with sigrok's onewire_link + onewire_network (checks/onewire.py).

   Notes: "roms" (hex, per device), "scratch" (device 0's bytes), "status"
   per transaction run. *)
open Harness
module I = Interp
module M = Models

let status_str = Scen_i2c.status_str
let rom_int rom =
  let r = ref 0L in
  Array.iteri (fun i b -> if b then r := Int64.logor !r (Int64.shift_left 1L i)) rom;
  Printf.sprintf "%016Lx" !r

let random_rom st = M.rom_of ((if Random.State.bool st then 0x28 else 1 + Random.State.int st 255) :: Scen.bytes st 6)

let onewire_cmd st =
  let ndev = Scen.int_in st 1 3 in
  let roms = List.init ndev (fun _ -> random_rom st) in
  let nscr = Scen.int_in st 1 9 in
  let scr = Scen.bytes st nscr in
  let crc_last = nscr >= 2 && Random.State.bool st in
  let scratch = if crc_last then List.filteri (fun i _ -> i < nscr - 1) scr @ [ M.crc8 (List.filteri (fun i _ -> i < nscr - 1) scr) ] else scr in
  let devs = List.mapi (fun i r -> M.ow_device r (if i = 0 then scratch else Scen.bytes st 3)) roms in
  let bn, c = M.ow_bench devs in
  let m = "onewire_master" in
  (* Skip ROM only with one device when reading (others would answer too) *)
  let rc = if ndev = 1 && Random.State.bool st then 0 else 1 in
  let target = if Random.State.int st 6 = 0 then random_rom st else List.hd roms in
  let read = Random.State.int st 3 > 0 in
  let writes = if read then [ 0xBE ] else (let f = 1 + Random.State.int st 254 in (if f = 0xBE then 0xBF else f) :: Scen.bytes st (Random.State.int st 3)) in
  let reads = if read then Scen.int_in st 1 nscr else 0 in
  let pullup = if (not read) && Random.State.bool st then Scen.int_in st 1 3000 else 0 in
  Tap.note "roms" (String.concat " " (List.map rom_int roms));
  Tap.note "scratch" (String.concat " " (List.map (Printf.sprintf "%02x") scratch));
  Tap.note "target" (rom_int target);
  I.write c m "rom_command" (bits 2 rc);
  I.write c m "rom" (M.rom_bits64 target);
  I.write c m "writes" (bits 8 (List.length writes));
  I.write c m "reads" (bits 8 reads);
  I.write c m "crc_last" (bits 1 (if crc_last && reads = nscr then 1 else 0));
  I.write c m "pullup" (bits 26 pullup);
  List.iter (fun v -> ignore (I.push c m "tx_bytes" (bits 8 v))) writes;
  M.ow_run bn c "command";
  Tap.note "status" (status_str (I.status c m));
  ignore (drain c m "rx_bytes");
  ignore (I.read c m "crc_ok");
  let step = M.fast_stepper bn in
  for _ = 1 to 2000 do step () done

let onewire_search st =
  let ndev = Scen.int_in st 1 4 in
  let roms = List.init ndev (fun _ -> random_rom st) in
  let devs = List.map (fun r -> M.ow_device r []) roms in
  let bn, c = M.ow_bench devs in
  let m = "onewire_master" in
  Tap.note "roms" (String.concat " " (List.map rom_int roms));
  I.write c m "alarm" (bits 1 0);
  let sts = ref [] in
  let pass tr =
    M.ow_run bn c tr;
    let s = I.status c m in
    sts := status_str s :: !sts;
    if s = I.Done then (ignore (I.read c m "found"); ignore (I.read c m "last"));
    s
  in
  let rec go k tr = if k < 8 && pass tr = I.Done then go (k + 1) "search_next" in
  go 0 "search_first";
  Tap.note "status" (String.concat "," (List.rev !sts))

let () =
  Scen.register "onewire_cmd" onewire_cmd;
  Scen.register "onewire_search" onewire_search
