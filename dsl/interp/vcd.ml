type t = { oc : out_channel; ids : string array; last : bool option array }

let id i =
  (* printable identifiers: ! .. ~ *)
  let rec go i acc = if i < 94 then String.make 1 (Char.chr (33 + i)) ^ acc else go ((i / 94) - 1) (String.make 1 (Char.chr (33 + (i mod 94))) ^ acc) in
  go i ""

let create file names =
  let oc = open_out file in
  output_string oc "$timescale 1ps $end\n$scope module chip $end\n";
  let ids = Array.of_list (List.mapi (fun i _ -> id i) names) in
  List.iteri (fun i n -> Printf.fprintf oc "$var wire 1 %s %s $end\n" ids.(i) n) names;
  output_string oc "$upscope $end\n$enddefinitions $end\n";
  { oc; ids; last = Array.make (List.length names) None }

let sample t cycle values =
  let changed = ref [] in
  List.iteri
    (fun i v ->
      if i < Array.length t.ids && t.last.(i) <> Some v then (
        t.last.(i) <- Some v;
        changed := Printf.sprintf "%c%s\n" (if v then '1' else '0') t.ids.(i) :: !changed))
    values;
  if !changed <> [] then (
    Printf.fprintf t.oc "#%d\n" (cycle * 16667);
    List.iter (output_string t.oc) (List.rev !changed))

let close t = close_out t.oc

let pin_name i = if i < 8 then Printf.sprintf "ui%d" i else if i < 16 then Printf.sprintf "uo%d" (i - 8) else Printf.sprintf "uio%d" (i - 16)

let pins ?(prefix = "") ?(names = []) file =
  let name i = prefix ^ Option.value (List.assoc_opt i names) ~default:(pin_name i) in
  create file (List.init Interp.pins name @ List.init Interp.pins (fun i -> name i ^ "_oe"))

let sample_pins t cycle wire (o : Interp.out array) =
  sample t cycle (Array.to_list wire @ List.map (fun (x : Interp.out) -> x.enable) (Array.to_list o))
