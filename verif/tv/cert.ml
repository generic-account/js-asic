(* Reading a certificate (compile/barrel_cert.ml writes them). *)
module B = Js_asic.Bisa

type home = Reg of int | Page of int

type t = {
  board : string;
  instance : string;
  process : string;
  ops : B.op array;
  entries : (int * int) list; (* transaction index, addr *)
  homes : ((int * int) * home) list; (* (var id, word) *)
  persist : int;
  ports : (int * string) list; (* port, line key *)
  chans : (int * int) list; (* index, channel id *)
  pins : (int * int) list; (* chip pin, pin id *)
  watches : (int * string) list;
  polys : (int * (int * int)) list;
  states : ((int * int * int) * int) list; (* (transaction, machine, state), addr *)
  handlers : ((int * int * int) * int) list; (* (transaction, machine, on index), addr *)
  late : int list; (* INs of the receive split *)
}

let read file =
  let ic = open_in file in
  let words = ref [] and entries = ref [] and homes = ref [] and persist = ref 0 and ports = ref [] and chans = ref [] and pins = ref [] and watches = ref []
  and polys = ref [] and states = ref [] and handlers = ref [] and late = ref [] and who = ref ("", "", "") in
  (try
     while true do
       let l = input_line ic in
       let rest n = (* the line after its first n words *)
         let rec skip i k = if k = 0 then String.sub l i (String.length l - i) else match String.index_from_opt l i ' ' with Some j -> skip (j + 1) (k - 1) | None -> "" in
         skip 0 n
       in
       match String.split_on_char ' ' l with
       | [ "instance"; b; i; p ] -> who := (b, i, p)
       | [ "w"; a; h ] -> words := (int_of_string a, int_of_string ("0x" ^ h)) :: !words
       | [ "entry"; t; a ] -> entries := (int_of_string t, int_of_string a) :: !entries
       | [ "home"; id; k; "r"; r ] -> homes := ((int_of_string id, int_of_string k), Reg (int_of_string r)) :: !homes
       | [ "home"; id; k; "p"; o ] -> homes := ((int_of_string id, int_of_string k), Page (int_of_string o)) :: !homes
       | [ "persist"; m ] -> persist := int_of_string m
       | "port" :: p :: _ -> ports := (int_of_string p, rest 2) :: !ports
       | [ "chan"; ix; id ] -> chans := (int_of_string ix, int_of_string id) :: !chans
       | [ "pin"; n; id ] -> pins := (int_of_string n, int_of_string id) :: !pins
       | "watch" :: ix :: _ -> watches := (int_of_string ix, rest 2) :: !watches
       | [ "poly"; ix; w; p ] -> polys := (int_of_string ix, (int_of_string w, int_of_string p)) :: !polys
       | [ "state"; t; m; s; a ] -> states := ((int_of_string t, int_of_string m, int_of_string s), int_of_string a) :: !states
       | [ "handler"; t; m; i; a ] -> handlers := ((int_of_string t, int_of_string m, int_of_string i), int_of_string a) :: !handlers
       | [ "late"; a ] -> late := int_of_string a :: !late
       | _ -> ()
     done
   with End_of_file -> ());
  close_in ic;
  let words = List.sort compare !words in
  let ops = Array.of_list (List.map (fun (_, w) -> B.decode_a w) words) in
  let b, i, p = !who in
  { board = b; instance = i; process = p; ops; entries = List.rev !entries; homes = List.rev !homes; persist = !persist; ports = List.rev !ports; chans = List.rev !chans;
    pins = List.rev !pins; watches = List.rev !watches; polys = List.rev !polys; states = List.rev !states; handlers = List.rev !handlers; late = !late }
