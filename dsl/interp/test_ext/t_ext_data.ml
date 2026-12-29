(* lang-ext (data): each construct against a partner (docs/studies/lang-ext.md). *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let ui = Proto.ui and uo = Proto.uo and uio = Proto.uio

(* ---------------- OCaml references ---------------- *)

let sum_add w l = List.fold_left (fun s b -> (s + b) land ((1 lsl w) - 1)) 0 l
let sum_carry w l = List.fold_left (fun s b -> let t = s + b in if t >= 1 lsl w then t - (1 lsl w) + 1 else t) 0 l
let sum_xor l = List.fold_left ( lxor ) 0 l

(* CRC-8, MSB first, no reflection, init 0 (SMBus PEC: poly 0x07). *)
let crc8 poly l =
  List.fold_left
    (fun r b ->
      let r = ref (r lxor b) in
      for _ = 1 to 8 do
        r := if !r land 0x80 <> 0 then ((!r lsl 1) lxor poly) land 0xff else (!r lsl 1) land 0xff
      done;
      !r)
    0 l

let push_all c inst ch l = List.iter (fun v -> ignore (I.push c inst ch (bits 8 v))) l

(* ---------------- sum accumulators over several transfers ---------------- *)

(* An 8N1 line at 20 cycles a bit, LSB first (MDB, LIN, KNX TP1 bytes). A
   frame is two transfers of n1 and n2 bytes, fed to three sums at once
   (nested feeds), then a transfer of the three checksums. The receiver
   feeds the same, compares each checksum (~ok) and keeps its own values. *)
module Sums = struct
  open Proto

  let%pin tx = output and rx = input
  let%from_host data = bits 8
  let%to_host got = bits 8
  let%param n1 = bits 4 and n2 = bits 4
  let%acc sa = sum_acc ~width:8 ()
  let%acc sc = sum_acc ~width:8 ~op:`Add_carry ()
  let%acc sx = sum_acc ~width:8 ~op:`Xor ()
  let%var oka = bits 1 and okc = bits 1 and okx = bits 1
  let%result ra = bits 8 and rc = bits 8 and rx_sum = bits 8 and oks = bits 3

  type err = Framing

  let uart = line ~tx ~rx ~bit_order:Lsb_first (Timing.period (cycles 20))
  let ch8 f = chars ~stop:1 ~else_:[ fail Framing ] f
  let fed n = ch8 [ feed sa [ feed sc [ feed sx [ stream data ~words:n ] ] ] ]
  let fed_rx n = ch8 [ feed sa [ feed sc [ feed sx [ stream got ~words:n ] ] ] ]

  let%transaction send_frame =
    [ reset sa; reset sc; reset sx;
      send uart [ fed n1 ];
      hold (cycles 100);
      send uart [ fed n2 ];
      hold (cycles 100);
      send uart [ ch8 [ checksum sa; checksum sc; checksum sx ] ] ]

  let%transaction receive_frame =
    [ reset sa; reset sc; reset sx;
      receive uart [ fed_rx n1 ];
      receive uart [ fed_rx n2 ];
      receive uart [ ch8 [ checksum sa ~ok:oka; checksum sc ~ok:okc; checksum sx ~ok:okx ] ];
      ra := value sa; rc := value sc; rx_sum := value sx;
      oks := oka @: okc @: okx ]

  let%process sender = [ send_frame ]
  let%process receiver = [ receive_frame ]
end

let sums () =
  print_endline "sums: Add, Add_carry and Xor fed across two transfers, checked by a partner";
  let pa = program "sum_tx" Proto.(Sums.[ place sender [ tx => uo 0 ] ]) in
  let pb = program "sum_rx" Proto.(Sums.[ place receiver [ rx => ui 0 ] ]) in
  let frames = [ ([ 0x12; 0xF0; 0x88 ], [ 0x7F; 0xC3 ]); ([ 0xFF; 0xFF ], [ 0xFF; 0x01; 0x80; 0x80 ]) ] in
  List.iteri
    (fun k (a, b) ->
      let bn = bench [ pa; pb ] [ ("line", [ (0, uo 0); (1, ui 0) ]) ] in
      let ca = chip bn 0 and cb = chip bn 1 in
      List.iter
        (fun c ->
          I.write c (if c == ca then "sender" else "receiver") "n1" (bits 4 (List.length a));
          I.write c (if c == ca then "sender" else "receiver") "n2" (bits 4 (List.length b)))
        [ ca; cb ];
      push_all ca "sender" "data" (a @ b);
      I.start cb "receiver" "receive_frame";
      I.start ca "sender" "send_frame";
      run_until ~limit:100_000 bn (fun () -> I.status cb "receiver" <> Busy && I.status ca "sender" <> Busy);
      let l = a @ b in
      let p = Printf.sprintf "frame %d " k in
      check_eq (p ^ "receiver done") show_status Done (I.status cb "receiver");
      check_eq (p ^ "bytes") show_hexes l (drain cb "receiver" "got");
      check_eq (p ^ "Add") show_hex (sum_add 8 l) (int (I.read cb "receiver" "ra"));
      check_eq (p ^ "Add_carry") show_hex (sum_carry 8 l) (int (I.read cb "receiver" "rc"));
      check_eq (p ^ "Xor") show_hex (sum_xor l) (int (I.read cb "receiver" "rx_sum"));
      check_eq (p ^ "the three checksums matched") show_int 7 (int (I.read cb "receiver" "oks"));
      check_eq (p ^ "sender's Add (its var)") show_hex (sum_add 8 l) (int (I.read ca "sender" "sa")))
    frames

(* ---------------- a CRC accumulator across two frames, an ACK slot not fed ---------------- *)

(* SMBus-like write-byte with PEC (CRC-8 0x07), MSB first, on an open-drain
   line at 20 cycles a bit (no start bits: the frames follow on one
   grid): frame 1 is the address byte and an ACK slot
   (the target drives it), frame 2 the command and data bytes, each with an
   ACK slot, then the PEC. The PEC covers the three bytes, not the ACK
   slots. The [inline] transaction sends the same bytes in one frame
   under an inline crc: the PEC on the wire must be the same. The target
   reads raw (each byte and the PEC into the FIFO) or checks (checksum
   ~ok). *)
module Pec = struct
  open Proto

  let%pin sda = open_drain
  let%param addr = bits 8 and cmd = bits 8 and dat = bits 8
  let%to_host bytes = bits 8
  let%acc pec = crc_acc ~width:8 ~poly:0x07 ()
  let%var b = bits 8 and ok1 = bits 1
  let%result pec_ok = bits 1 and pec_val = bits 8

  let smb = line ~tx:sda ~rx:sda (Timing.period (cycles 20))
  let ack = by_receiver [ reserved gnd ]

  let%transaction write_byte =
    [ reset pec;
      send smb [ feed pec [ field addr ]; ack ];
      send smb [ feed pec [ field cmd ]; ack; feed pec [ field dat ]; ack; checksum pec; ack ] ]

  let%transaction inline = [ send smb [ crc ~width:8 ~poly:0x07 [ field addr; field cmd; field dat ]; ack ] ]

  let%transaction raw =
    [ receive smb [ field b; ack ];
      push bytes b;
      receive smb [ field b; ack ];
      push bytes b;
      receive smb [ field b; ack ];
      push bytes b;
      receive smb [ field b; ack ];
      push bytes b ]

  let%transaction raw_inline =
    [ receive smb [ field b ];
      push bytes b;
      receive smb [ field b ];
      push bytes b;
      receive smb [ field b ];
      push bytes b;
      receive smb [ field b; ack ];
      push bytes b ]

  let%transaction checked =
    [ reset pec;
      receive smb [ feed pec [ field b ]; ack ];
      receive smb [ feed pec [ field b ]; ack; feed pec [ field b ]; ack; checksum pec ~ok:ok1; ack ];
      pec_ok := ok1;
      pec_val := value pec ]

  (* the PEC with its low bit wrong *)
  let%transaction bad_pec =
    [ reset pec;
      send smb [ feed pec [ field addr ]; ack ];
      send smb [ feed pec [ field cmd ]; ack; feed pec [ field dat ]; ack; field (value pec ^: of_int ~width:8 1); ack ] ]

  let%transaction checked_else =
    [ reset pec;
      receive smb [ feed pec [ field b ]; ack ];
      receive smb [ feed pec [ field b ]; ack; feed pec [ field b ]; ack; checksum pec ~else_:[ fail () ]; ack ];
      pec_ok := vdd ]

  let%process host = [ write_byte; inline; bad_pec ]
  let%process target = [ raw; raw_inline; checked; checked_else ]
end

let pec () =
  print_endline "pec: a CRC-8 accumulator fed across two frames, ACK slots not fed, vs the inline crc";
  let pa = program "smb_host" Proto.(Pec.[ place host [ sda => uio 0 ] ]) in
  let pb = program "smb_target" Proto.(Pec.[ place target [ sda => uio 0 ] ]) in
  let bytes = [ 0xA4; 0x3C; 0x5A ] in
  let want = crc8 0x07 bytes in
  let go ~tx ~rx =
    let bn = bench [ pa; pb ] [ ("sda", [ (0, uio 0); (1, uio 0) ]) ] in
    let ca = chip bn 0 and cb = chip bn 1 in
    List.iter2 (fun n v -> I.write ca "host" n (bits 8 v)) [ "addr"; "cmd"; "dat" ] bytes;
    I.start cb "target" rx;
    I.start ca "host" tx;
    run_until ~limit:100_000 bn (fun () -> I.status cb "target" <> Busy && I.status ca "host" <> Busy);
    check_eq (tx ^ " -> " ^ rx ^ ": both end") (fun (a, b) -> show_status a ^ ", " ^ show_status b)
      (Done, if tx = "bad_pec" then Failed 0 else Done)
      (I.status ca "host", I.status cb "target");
    cb
  in
  let cb = go ~tx:"write_byte" ~rx:"raw" in
  check_eq "accumulated: bytes, then the PEC over the three" show_hexes (bytes @ [ want ]) (drain cb "target" "bytes");
  let cb = go ~tx:"inline" ~rx:"raw_inline" in
  check_eq "inline crc: the same PEC" show_hexes (bytes @ [ want ]) (drain cb "target" "bytes");
  let cb = go ~tx:"write_byte" ~rx:"checked" in
  check_eq "the target's checksum matched" show_int 1 (int (I.read cb "target" "pec_ok"));
  check_eq "its accumulator's value" show_hex want (int (I.read cb "target" "pec_val"));
  let cb = go ~tx:"bad_pec" ~rx:"checked_else" in
  check_eq "a wrong PEC: checksum ~else_ (the transaction failed, nothing after it ran)" show_int 1 (int (I.read cb "target" "pec_ok") lxor 1)

(* lx-data: the same PEC accumulator at 100 cycles a bit (the barrel's
   sender reads each ACK slot before it queues the next byte: at 20 cycles
   a bit it cannot; see docs/studies/lang-ext-data.md, Lowered (r4)) *)
module Pec_slow = struct
  open Proto

  let%pin sda = open_drain
  let%param addr = bits 8 and cmd = bits 8 and dat = bits 8
  let%acc pec = crc_acc ~width:8 ~poly:0x07 ()
  let%var b = bits 8 and ok1 = bits 1
  let%result pec_ok = bits 1 and pec_val = bits 8

  let smb = line ~tx:sda ~rx:sda (Timing.period (cycles 100))
  let ack = by_receiver [ reserved gnd ]

  let%transaction write_byte =
    [ reset pec;
      send smb [ feed pec [ field addr ]; ack ];
      send smb [ feed pec [ field cmd ]; ack; feed pec [ field dat ]; ack; checksum pec; ack ] ]

  let%transaction bad_pec =
    [ reset pec;
      send smb [ feed pec [ field addr ]; ack ];
      send smb [ feed pec [ field cmd ]; ack; feed pec [ field dat ]; ack; field (value pec ^: of_int ~width:8 1); ack ] ]

  let%transaction checked =
    [ reset pec;
      receive smb [ feed pec [ field b ]; ack ];
      receive smb [ feed pec [ field b ]; ack; feed pec [ field b ]; ack; checksum pec ~ok:ok1; ack ];
      pec_ok := ok1;
      pec_val := value pec ]

  let%transaction checked_else =
    [ reset pec;
      receive smb [ feed pec [ field b ]; ack ];
      receive smb [ feed pec [ field b ]; ack; feed pec [ field b ]; ack; checksum pec ~else_:[ fail () ]; ack ];
      pec_ok := vdd ]

  let%process host = [ write_byte; bad_pec ]
  let%process target = [ checked; checked_else ]
end

let pec_slow () =
  print_endline "pec_slow: the CRC-8 accumulator at 100 cycles a bit, checked by the target";
  let pa = program "smb_host_slow" Proto.(Pec_slow.[ place host [ sda => uio 0 ] ]) in
  let pb = program "smb_target_slow" Proto.(Pec_slow.[ place target [ sda => uio 0 ] ]) in
  let bytes = [ 0xA4; 0x3C; 0x5A ] in
  let want = crc8 0x07 bytes in
  let go ~tx ~rx =
    let bn = bench [ pa; pb ] [ ("sda", [ (0, uio 0); (1, uio 0) ]) ] in
    let ca = chip bn 0 and cb = chip bn 1 in
    List.iter2 (fun n v -> I.write ca "host" n (bits 8 v)) [ "addr"; "cmd"; "dat" ] bytes;
    I.start cb "target" rx;
    I.start ca "host" tx;
    run_until ~limit:200_000 bn (fun () -> I.status cb "target" <> Busy && I.status ca "host" <> Busy);
    check_eq (tx ^ " -> " ^ rx ^ ": both end") (fun (a, b) -> show_status a ^ ", " ^ show_status b)
      (Done, if tx = "bad_pec" then Failed 0 else Done)
      (I.status ca "host", I.status cb "target");
    cb
  in
  let cb = go ~tx:"write_byte" ~rx:"checked" in
  check_eq "the target's checksum matched" show_int 1 (int (I.read cb "target" "pec_ok"));
  check_eq "its accumulator's value" show_hex want (int (I.read cb "target" "pec_val"));
  let cb = go ~tx:"bad_pec" ~rx:"checked_else" in
  check_eq "a wrong PEC: checksum ~else_" show_int 1 (int (I.read cb "target" "pec_ok") lxor 1)
(* /lx-data *)

(* ---------------- peek: the checksum before the data ---------------- *)

(* An IO-Link-like message whose check byte comes first: the sender peeks
   at the n words it will send (the host pushes them late: peek waits),
   XORs them into a var, then sends the check byte and streams the words. *)
module Peek_first = struct
  open Proto

  let%pin tx = output and rx = input
  let%from_host data = bits 8
  let%to_host got = bits 8
  let%param n = bits 4
  let%var i = bits 4 and w = bits 8 and x = bits 8

  let uart = line ~tx ~rx ~bit_order:Lsb_first (Timing.period (cycles 20))

  let%transaction send_msg =
    [ x := of_int ~width:8 0;
      loop ~index:i n [ peek data ~at:i ~into:w; x := x ^: w ];
      send uart [ chars ~stop:1 [ field x; stream data ~words:n ] ] ]

  let%transaction recv_msg = [ receive uart [ chars ~stop:1 ~else_:[ fail () ] [ stream got ~words:(n +: of_int ~width:4 1) ] ] ]
  let%process sender = [ send_msg ]
  let%process receiver = [ recv_msg ]
end

let peek_first () =
  print_endline "peek: a check byte worked out from the words before they are sent";
  let p = program "peek" Proto.(Peek_first.[ place sender [ tx => uo 0 ]; place receiver [ rx => ui 0 ] ]) in
  let bn = bench [ p ] [ ("line", [ (0, uo 0); (0, ui 0) ]) ] in
  let c = chip bn 0 in
  let words = [ 0x11; 0x24; 0x80; 0x0F ] in
  I.write c "sender" "n" (bits 4 4);
  I.write c "receiver" "n" (bits 4 4);
  push_all c "sender" "data" [ 0x11; 0x24 ];
  I.start c "receiver" "recv_msg";
  I.start c "sender" "send_msg";
  run bn 200;
  check_eq "waiting for the third word: nothing sent" show_int 0 (List.length (edges bn "line"));
  check_eq "nothing removed by peek" show_int 2 (I.level c "sender" "data");
  push_all c "sender" "data" [ 0x80; 0x0F ];
  run_until ~limit:100_000 bn (fun () -> I.status c "receiver" <> Busy);
  check_eq "check byte, then the words" show_hexes (sum_xor words :: words) (drain c "receiver" "got");
  check_eq "sent words removed" show_int 0 (I.level c "sender" "data")

(* ---------------- stream ~keep and commit: a retransmit ---------------- *)

(* The sender streams n kept words, then reads an answer: ACK (0x06)
   commits them, anything else sends them again. The partner NAKs the
   first copy and ACKs the second. *)
module Retry = struct
  open Proto

  let%pin tx = output and rx = input
  let%from_host data = bits 8
  let%to_host got = bits 8
  let%param n = bits 4
  let%var answer = bits 8
  let%result tries = bits 4

  let uart = line ~tx ~rx ~bit_order:Lsb_first (Timing.period (cycles 20))
  let ch8 f = chars ~stop:1 ~else_:[ fail () ] f

  type st = Try

  let%transaction send_reliably =
    [ tries := of_int ~width:4 0;
      machine Try (function
        | Try ->
            [ tries := tries +: of_int ~width:4 1;
              send uart [ ch8 [ stream data ~words:n ~keep:true ] ];
              receive uart [ ch8 [ field answer ] ];
              branch (answer ==: of_int ~width:8 0x06) [ commit data ] ~else_:[ goto Try ] ]) ]

  let%transaction plain = [ send uart [ ch8 [ stream data ~words:n ] ] ]
  let%transaction kept = [ send uart [ ch8 [ stream data ~words:n ~keep:true ] ] ]
  let%transaction commit_only = [ commit data ]

  let answer_with v = [ hold (cycles 200); send uart [ ch8 [ reserved (of_int ~width:8 v) ] ] ]

  let%transaction partner =
    [ receive uart [ ch8 [ stream got ~words:n ] ] ] @ answer_with 0x15
    @ [ receive uart [ ch8 [ stream got ~words:n ] ] ] @ answer_with 0x06

  let%transaction listen = [ forever [ receive uart [ ch8 [ stream got ] ] ] ]
  let%process sender = [ send_reliably; plain; kept; commit_only ]
  let%process partner_p = [ partner; listen ]
end

let retry () =
  print_endline "stream ~keep and commit: a NAKed frame sent again from the FIFO";
  let pa = program "retry_tx" Proto.(Retry.[ place sender [ tx => uo 0; rx => ui 0 ] ]) in
  let pb = program "retry_rx" Proto.(Retry.[ place partner_p [ tx => uo 0; rx => ui 0 ] ]) in
  let bn = bench [ pa; pb ] [ ("ab", [ (0, uo 0); (1, ui 0) ]); ("ba", [ (1, uo 0); (0, ui 0) ]) ] in
  let ca = chip bn 0 and cb = chip bn 1 in
  I.write ca "sender" "n" (bits 4 3);
  I.write cb "partner_p" "n" (bits 4 3);
  push_all ca "sender" "data" [ 1; 2; 3; 4 ];
  I.start cb "partner_p" "partner";
  I.start ca "sender" "send_reliably";
  run_until ~limit:200_000 bn (fun () -> I.status ca "sender" <> Busy);
  check_eq "sender done" show_status Done (I.status ca "sender");
  check_eq "two tries" show_int 2 (int (I.read ca "sender" "tries"));
  check_eq "the partner got the words twice" show_hexes [ 1; 2; 3; 1; 2; 3 ] (drain cb "partner_p" "got");
  check_eq "committed: the fourth word left" show_int 1 (I.level ca "sender" "data");
  (* host-driven: kept twice, then commit; kept, then a plain stream *)
  run_until bn (fun () -> I.status cb "partner_p" <> Busy);
  I.start cb "partner_p" "listen";
  let send t = I.start ca "sender" t; run_until ~limit:100_000 bn (fun () -> I.status ca "sender" <> Busy); run bn 100 in
  I.write ca "sender" "n" (bits 4 2);
  push_all ca "sender" "data" [ 5; 6 ];
  send "kept";
  check_eq "kept: all words still there" show_int 3 (I.level ca "sender" "data");
  send "kept";
  check_eq "kept again: the same words" show_hexes [ 4; 5; 4; 5 ] (drain cb "partner_p" "got");
  send "commit_only";
  check_eq "commit removes the kept words" show_int 1 (I.level ca "sender" "data");
  send "commit_only";
  check_eq "a second commit: nothing kept, nothing removed" show_int 1 (I.level ca "sender" "data");
  push_all ca "sender" "data" [ 7; 8 ];
  send "kept";
  I.write ca "sender" "n" (bits 4 3);
  send "plain";
  check_eq "a plain stream after a kept one reads from the oldest" show_hexes [ 6; 7; 6; 7; 8 ] (drain cb "partner_p" "got");
  check_eq "and removes them" show_int 0 (I.level ca "sender" "data");
  send "commit_only";
  check_eq "nothing left to commit" show_int 0 (I.level ca "sender" "data")

(* ---------------- tables, arrays and loop: a group address table ---------------- *)

(* KNX-like: the host writes its group addresses into a host array while
   idle; [lookup] searches it for [addr] with a loop and gives the index
   (or 15), maps the index through a constant table, logs each address
   seen into a var array, and reads past the ends (0). *)
module Groups = struct
  open Proto

  let%param addr = bits 16
  let%table groups = array ~host:true ~len:6 (bits 16)
  let%table flags = table ~width:8 [ 0x10; 0x21; 0x32; 0x43; 0x54; 0x65 ]
  let%table seen = array ~len:4 (bits 16)
  let%var i = bits 3 and k = bits 4 and n = bits 2
  let%result where = bits 4 and flag = bits 8 and past = bits 8 and past_arr = bits 16
  let%to_host log = bits 16

  let%transaction lookup =
    [ where := of_int ~width:4 15;
      loop ~index:i (of_int ~width:3 6) [ branch (groups.%(i) ==: addr) [ where := gnd @: i ] ];
      flag := flags.%(where);
      seen.%(n) <- addr;
      n := n +: of_int ~width:2 1;
      past := flags.%(of_int ~width:4 9);
      seen.%(of_int ~width:3 6) <- addr;
      past_arr := seen.%(of_int ~width:3 5);
      loop ~index:k (of_int ~width:4 4) [ push log seen.%(k) ] ]

  let%process groups_p = [ lookup ]
end

let groups () =
  print_endline "tables: a host array searched with loop, a constant table, a var array";
  let p = program "groups" Proto.(Groups.[ place groups_p [] ]) in
  let bn = bench [ p ] [] in
  let c = chip bn 0 in
  let table = [ 0x0901; 0x0A02; 0x1103; 0x0904; 0x2205; 0x0906 ] in
  List.iteri (fun i v -> I.write_elt c "groups_p" "groups" i (bits 16 v)) table;
  let look a =
    I.write c "groups_p" "addr" (bits 16 a);
    I.start c "groups_p" "lookup";
    run_until ~limit:10_000 bn (fun () -> I.status c "groups_p" <> Busy);
    (int (I.read c "groups_p" "where"), int (I.read c "groups_p" "flag"))
  in
  let show (w, f) = Printf.sprintf "(%d, 0x%x)" w f in
  check_eq "0x1103 at 2" show (2, 0x32) (look 0x1103);
  check_eq "0x0906 at 5 (the last)" show (5, 0x65) (look 0x0906);
  check_eq "0x7777 absent: 15, past the table's end reads 0" show (15, 0) (look 0x7777);
  check_eq "past a table's end: 0" show_int 0 (int (I.read c "groups_p" "past"));
  check_eq "a store past an array's end: nothing" show_int 0 (int (I.read c "groups_p" "past_arr"));
  let log = drain c "groups_p" "log" in
  check_eq "the var array logs each address" show_hexes [ 0x1103; 0x0906; 0x7777; 0 ] (List.filteri (fun i _ -> i >= List.length log - 4) log);
  check_eq "read_elt" show_hex 0x0906 (int (I.read_elt c "groups_p" "seen" 1));
  I.write_elt c "groups_p" "groups" 3 (bits 16 0x7777);
  check_eq "the host rewrites an element" show (3, 0x43) (look 0x7777)

(* ---------------- shared vars ---------------- *)

(* One process follows a button into a shared var; another waits on it
   and drives a LED, and counts the presses it sees in a branch. A third
   drives a LED from the button itself, as the reader does from the var:
   the reader's LED is 3 cycles later: the writer's store (1), the wait
   on what it stored (1, as on a var of its own), and the cycle after the
   store, where another process first sees it (1; 2 cycles if the var
   were seen at once). *)
module Share = struct
  open Proto

  let%pin btn = input and led = output and led2 = output
  let%shared link = bits 1
  let%result presses = bits 8 and presses2 = bits 8

  let%transaction follow = [ forever [ wait (is btn high); link := vdd; wait (is btn low); link := gnd ] ]
  let%transaction direct =
    [ presses2 := of_int ~width:8 0;
      forever
        [ wait (is btn high);
          drive led2 high;
          branch (is btn high) [ presses2 := presses2 +: of_int ~width:8 1 ];
          wait (is btn low);
          drive led2 low ] ]

  let%transaction show =
    [ presses := of_int ~width:8 0;
      forever
        [ wait link;
          drive led high;
          branch link [ presses := presses +: of_int ~width:8 1 ];
          wait (~: link);
          drive led low ] ]

  let%process writer = [ follow ]
  let%process reader = [ show ]
  let%process direct_p = [ direct ]
end

let shared () =
  print_endline "shared: one process writes a var, another waits on it";
  let p =
    Proto.(ir (Declare.program "share" (chip ~engines:[ { Chip.std with count = 3 } ]
      Share.[ place writer [ btn => ui 0 ]; place reader [ led => uo 0 ]; place direct_p [ btn => ui 0; led2 => uo 1 ] ])))
  in
  let bn = bench [ p ] [ ("btn", [ (0, ui 0) ]); ("led", [ (0, uo 0) ]); ("led2", [ (0, uo 1) ]) ] in
  let c = chip bn 0 in
  drive bn "btn" (fun t -> Some { I.value = (t >= 100 && t < 300) || (t >= 500 && t < 520); enable = true });
  I.start c "writer" "follow";
  I.start c "reader" "show";
  I.start c "direct_p" "direct";
  run bn 800;
  let led = edges bn "led" and led2 = edges bn "led2" in
  print_endline ("  from the button " ^ show_edges led2 ^ "; from the shared var " ^ show_edges led);
  check_eq "the reader's LED: 3 cycles after the direct one" show_edges (List.map (fun (t, v) -> (t + 3, v)) led2) led;
  check_eq "two presses seen" show_int 2 (int (I.read c "reader" "presses"));
  check_eq "the host reads the shared var" show_int 0 (int (I.read c "writer" "link"))

(* lx-data: the same with presses of 200 cycles: on the barrel the
   reader's [branch link] reads the var some ops after its wait (as a pin
   read would be), so a 20-cycle press is gone by then *)
let shared_slow () =
  print_endline "shared_slow: the shared var, presses the barrel's reader can follow";
  let p =
    Proto.(ir (Declare.program "share_slow" (chip ~engines:[ { Chip.std with count = 3 } ]
      Share.[ place writer [ btn => ui 0 ]; place reader [ led => uo 0 ]; place direct_p [ btn => ui 0; led2 => uo 1 ] ])))
  in
  let bn = bench [ p ] [ ("btn", [ (0, ui 0) ]); ("led", [ (0, uo 0) ]); ("led2", [ (0, uo 1) ]) ] in
  let c = chip bn 0 in
  drive bn "btn" (fun t -> Some { I.value = (t >= 100 && t < 300) || (t >= 500 && t < 700); enable = true });
  I.start c "writer" "follow";
  I.start c "reader" "show";
  I.start c "direct_p" "direct";
  run bn 1000;
  check_eq "the reader's LED: 3 cycles after the direct one" show_edges (List.map (fun (t, v) -> (t + 3, v)) (edges bn "led2")) (edges bn "led");
  check_eq "two presses seen" show_int 2 (int (I.read c "reader" "presses"));
  check_eq "the host reads the shared var" show_int 0 (int (I.read c "writer" "link"))
(* /lx-data *)

let tests = [ ("sums", sums); ("pec", pec); ("pec_slow", pec_slow); ("peek_first", peek_first); ("retry", retry); ("groups", groups); ("shared", shared); ("shared_slow", shared_slow) ]
