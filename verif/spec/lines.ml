(* Layer (3b), the line lemmas: per line timing kind, bit slots against
   real waveforms under an adversarial line model (Line_kit; the lemmas in
   Line_uart, Line_spi, Line_i2c). Each obligation has a key
   (group/name, e.g. uart/rx2); JS_LINES=uart,spi/miso,... runs the keys
   that start with one of the given prefixes. Progress goes to stderr. *)
open Jsverif

let groups () = [ ("uart", Line_uart.all ()); ("core", Line_core.all ()) ]

let all () =
  let want = match Sys.getenv_opt "JS_LINES" with Some s when s <> "" -> Some (String.split_on_char ',' s) | _ -> None in
  let pick key =
    match want with
    | None -> true
    | Some l -> List.exists (fun p -> String.length p <= String.length key && String.sub key 0 (String.length p) = p) l
  in
  List.concat_map
    (fun (g, items) ->
      List.concat_map
        (fun (n, f) ->
          let key = g ^ "/" ^ n in
          if not (pick key) then []
          else (
            Printf.eprintf "[lines] %s ...\n%!" key;
            let rs = f () in
            List.iter (fun (r : Report.t) -> Printf.eprintf "[lines] %s: %s %.1fs  %s\n%!" key (Report.status_name r.status) r.time r.claim) rs;
            rs))
        items)
    (groups ())
