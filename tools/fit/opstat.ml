(* opstat IMG (docs/studies/fit.md section 3): an image's op histogram, the words in repeated 8- and 16-word runs (shared-subroutine / LOOP bound), and the LD->ALU / ALU->ST pairs a memory-operand ALU would fold *)
let () =
  let ic = open_in Sys.argv.(1) in
  let words = ref [] in
  (try while true do
    let l = input_line ic in
    match String.split_on_char ' ' l with
    | "prog" :: _ :: ws -> List.iter (fun w -> if w <> "" then words := int_of_string ("0x" ^ w) :: !words) ws
    | _ -> () done with End_of_file -> ());
  let ws = Array.of_list (List.rev !words) in
  let n = Array.length ws in
  let h = Hashtbl.create 16 in
  Array.iter (fun w ->
    let s = (try Js_asic.Bisa.show (Js_asic.Bisa.decode_a w) with _ -> "?") in
    let k = List.hd (String.split_on_char ' ' s) in
    Hashtbl.replace h k (1 + try Hashtbl.find h k with Not_found -> 0)) ws;
  let l = Hashtbl.fold (fun k v a -> (k, v) :: a) h [] |> List.sort (fun (_, a) (_, b) -> compare b a) in
  Printf.printf "words %d:" n;
  List.iter (fun (k, v) -> Printf.printf " %s=%d" k v) l;
  (* duplicated runs: greedy, length L windows (exact words, branch targets differ so this is a floor) *)
  let dup len =
    let seen = Hashtbl.create 1024 and cov = Array.make n false in
    for i = 0 to n - len do
      let key = Array.sub ws i len in
      (match Hashtbl.find_opt seen key with
       | Some j when j + len <= i -> for t = i to i + len - 1 do cov.(t) <- true done
       | Some _ -> ()
       | None -> Hashtbl.add seen key i)
    done;
    Array.fold_left (fun a b -> if b then a + 1 else a) 0 cov in
  Printf.printf " | dup8=%d dup16=%d\n" (dup 8) (dup 16)

(* #9 memory-operand ALU: LD rd then an ALU op reading rd (fold the load),
   an ALU op writing rd then ST rd (fold the store); #1 LOOP: backward
   conditional branches (DBNZ / BNEI / Bcc to a lower address): each is
   one op per pass that a zero-overhead loop removes *)
let () =
  let open Js_asic.Bisa in
  let ic = open_in Sys.argv.(1) in
  let words = ref [] in
  (try while true do
    let l = input_line ic in
    match String.split_on_char ' ' l with
    | "prog" :: _ :: ws -> List.iter (fun w -> if w <> "" then words := int_of_string ("0x" ^ w) :: !words) ws
    | _ -> () done with End_of_file -> ());
  let ops = Array.of_list (List.rev_map (fun w -> try decode_a w with _ -> Nop) !words) in
  let n = Array.length ops in
  let ldf = ref 0 and stf = ref 0 and back = ref 0 in
  for i = 0 to n - 2 do
    (match ops.(i), ops.(i + 1) with
     | Ld { rd; _ }, Alu { ra; b; f; _ } when f <> MOV && (ra = rd || b = R rd) -> incr ldf
     | Alu { rd; f; _ }, St { rd = r2; _ } when f <> CMP && f <> TST && rd = r2 -> incr stf
     | _ -> ());
    (match ops.(i) with
     | Dbnz { target; _ } | Bi { target; _ } | B { target; cc = (Z | NZ | C | NC | N | P | NP) } when target <= i -> incr back
     | _ -> ())
  done;
  Printf.printf "memop: ld-fold %d st-fold %d (words saved %d of %d); backward cond branches %d\n" !ldf !stf (!ldf + !stf) n !back
