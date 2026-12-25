(* One proof obligation's outcome, for every layer's report (make prove). *)

type status =
  | Proved
  | Refuted of string (* a counterexample, readable *)
  | Unknown of string (* the solver gave up / timed out *)
  | Stubbed of string (* not checked yet: why *)

type t = {
  layer : string; (* "tv", "spec/line", "spec/frame" *)
  subject : string; (* protocol / instance *)
  claim : string;
  bound : string; (* depth, message size; "" for unbounded *)
  status : status;
  time : float; (* seconds *)
}

let status_name = function Proved -> "PROVED" | Refuted _ -> "REFUTED" | Unknown _ -> "UNKNOWN" | Stubbed _ -> "STUB"

let detail = function Proved -> "" | Refuted m | Unknown m | Stubbed m -> m

let time f =
  let t0 = Unix.gettimeofday () in
  let r = f () in
  (r, Unix.gettimeofday () -. t0)

let print oc (r : t) =
  Printf.fprintf oc "%-8s %-10s %-22s %-58s %-26s %7.2fs%s\n" (status_name r.status) r.layer r.subject r.claim r.bound r.time
    (match detail r.status with "" -> "" | d -> "\n           " ^ String.concat "\n           " (String.split_on_char '\n' d))

let summary oc (rs : t list) =
  let n k = List.length (List.filter (fun r -> status_name r.status = k) rs) in
  Printf.fprintf oc "--- %d obligations: %d proved, %d refuted, %d unknown, %d stubbed; %.1fs\n" (List.length rs) (n "PROVED") (n "REFUTED") (n "UNKNOWN") (n "STUB")
    (List.fold_left (fun s r -> s +. r.time) 0. rs)

let failed rs = List.exists (fun r -> match r.status with Refuted _ | Unknown _ -> true | _ -> false) rs
