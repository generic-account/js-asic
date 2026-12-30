(* The open-drain family's library (docs/arch.md section 4, F11): lines
   whose clock is open drain, so that another node may hold it low
   (stretching, inhibit) or pull it early. No port feature of its own:
   - our clock is a port of its own, driven by segments (low for [low],
     then released); its high phase starts where the line is read high (a
     Wait on its level: a node holding it low stretches it) and ends at
     our fall, At-timed from that, or where another node pulls it low
     first (a Wait on its low level with our fall as the deadline);
   - the data port is clocked by the clock pin's net (Clock_in: sampled at
     [sample], changed [hold] after the other edge), whoever drives it;
   - long times are deadline chains (core_lower chunks a long Within) and
     held entries.
   Nothing here has semantics of its own: what a function means is the
   statements it returns. *)
open Core
open Lib

(* an open-drain line at rest released (the pull-up) *)
let od_coder ?msb ?start_on ?resync ?until ?code timing = coder ~od:true ~idle:Released ?msb ?start_on ?resync ?until ?code timing

(* a port that only takes segments (a Seg has its own length) *)
let seg_coder () = od_coder (rate (K 1) (K 1))

(* low for [len] cycles from its start ([at]: exactly then), then released *)
let low_pulse ?at pn len = [ Put (pn, Seg { level = `Low; len }, at); Put (pn, Seg { level = `Released; len = K 0 }, None) ]

(* an open-drain clock we drive: its pin, the data's sampling edge, the
   phases (cycles), the data's hold; the entries reading it high / low;
   the registers it uses (t: the cycle the clock is read high, sv a
   scratch, n the cycles left) *)
type clock = { clock : pin; sample : edge; low : int; high : int; hold : int; hi_e : cond; lo_e : cond; t : reg; sv : reg; n : reg; stretch : (int * label) option }

let od_clock ?stretch ~clock ~sample ~low ~high ~hold () =
  { clock; sample; low; high; hold; hi_e = is_high clock; lo_e = is_low clock; t = var "od_t" 16; sv = var "od_sv" 16; n = var "od_n" 6; stretch }

(* the data port's coder: clocked by the clock's net *)
let data_coder ?(msb = false) c = od_coder ~msb (Clock_in { clock = c.clock; sample = c.sample; hold = c.hold })

(* our release is read high (Level) 3 cycles after the cycle of its At:
   the pad a cycle later, the read 2 after (Port_spec) *)
let read_lat = 3

(* [k] cycles of the clock (k in register n), each a high phase from the
   cycle t the clock reads high, our fall [high] after it (At: on the pad
   a cycle later), low [low], released; another node's low before our
   fall: our low from then (from idle: 3 cycles after the Wait's end; the
   line between released, the latency of a thread), the cycle counted.
   A read high long after t (a node held it low: stretched, or an
   inhibit) is the stamp. Then [after]. The first high is the clock read
   high from the start (the pads' synchronisers' reset level is high:
   read only after 3 cycles: a delay, not an exact time), the next ones
   from our low read low, then high (the release taken first: room
   for it, at the low's end for the schedule check) (no exact At_t: a thread later than
   it waits on, the schedule check's miss). [release] the data port: released with the
   last rise (else as the port ends its word, [hold] after the rise is
   read). Blocks named [pre]... *)
let guard = 8

let cycles ?release c ~pre after =
  let l s = pre ^ s in
  let deadline = Option.map (fun (d, lb) -> (Within d, Some lb)) c.stretch in
  (* read high 8 or more cycles after t (mod 2^16: sv - t in [8, 2^15); a
     read before t, a thread's wait the check takes as at once, is none) *)
  let late = Op (Ltu, Op (Sub, R c.sv, Op (Add, R c.t, K 8)), K 0x7FF8) in
  let high_from before = before @ [ Wait ([ (Level c.hi_e, None) ], deadline); Stamp c.sv; If (late, [ Set (c.t, R c.sv) ], []) ] in
  [ { name = l "go"; body = [ Stamp c.t; Set (c.t, Op (Add, R c.t, K 1)) ] @ high_from [ delay read_lat ] };
    { name = l "high";
      body =
        (* the release queued after the Wait: a Put behind the low waits
           for it to start, past the Wait's exact time. The watch for an
           early pull ends [guard] cycles before our fall: a thread's
           Wait ends in its own slot, where our fall read low may already
           hold (a pull inside the guard: our fall is the cycle's) *)
        (match low_pulse ~at:c.t c.clock (K c.low) with
        | [ low; release ] ->
            [ Set (c.t, Op (Add, R c.t, K c.high)); low; Set (c.sv, Op (Sub, R c.t, K guard)); Wait ([ (Level c.lo_e, Some (l "early")) ], Some (At_t c.sv, None)); release;
              Set (c.t, Op (Add, R c.t, K (c.low + read_lat))); Goto (l "next") ]
        | _ -> assert false) };
    { name = l "early"; body = (Abort (`Port c.clock) :: Stamp c.t :: low_pulse c.clock (K (c.low - 2))) @ [ Set (c.t, Op (Add, R c.t, K (c.low + 1 + read_lat))) ] };
    { name = l "next"; body = [ Set (c.n, Op (Sub, R c.n, K 1)); If (Op (Eq, R c.n, K 0), [ Goto (l "end") ], []) ] @ high_from [ Wait ([ (Taken c.clock, None) ], None); Wait ([ (Level c.lo_e, None) ], None) ] @ [ Goto (l "high") ] };
    { name = l "end";
      body = (match release with Some d -> [ Set (c.sv, Op (Sub, R c.t, K 1)); Wait ([], Some (At_t c.sv, None)); Abort (`Port d) ] | None -> []) @ after } ]

(* a frame sent on the data port (at most 2 words: both queued before
   the clock runs; [Lib.send]'s words), one clock cycle a bit, the clock
   watched ([cycles]: stretching, an early pull) *)
let clocked_send c ~data ~msb ~pre items after =
  let puts = send ~last:true ~msb data items in
  if List.length puts > 2 then invalid_arg "Lib_od.clocked_send: a frame over 2 words";
  let bits = List.fold_left (fun s i -> s + width i) 0 items in
  match cycles c ~pre after with
  | go :: rest -> { go with body = [ Config (c.clock, seg_coder ()); Config (data, data_coder ~msb c) ] @ puts @ [ Set (c.n, K bits) ] @ go.body } :: rest
  | [] -> assert false
