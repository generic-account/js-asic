(* lang-ext variant of rdm.ml: the 16-bit additive checksum is a
   [sum_acc ~width:16 ~word:8] fed by the frames (the PD of a GET/SET is
   summed on chip, the host's answer too: G-SUM16's host workaround is
   gone), and the turnaround is anchored to the request's end ([hold
   ~from], [wait ~from], [send ~from ~at:(window 176us 2ms)]) instead of
   a hold after runs of unknown cost.

   RDM responder (ANSI E1.20-2010 Remote Device Management over DMX512,
   ANSI E1.11): a fixture's RDM side, on an RS-485 transceiver (tx, the
   driver enable de; the receiver is off while de is high).

   Line (E1.11 §8): 250 kbit/s, 8N2, LSB first. A controller's request
   (E1.20 §6.2, "Message Structure"):
     BREAK | MAB | CC 01 | len | dest UID(6) | src UID(6) | TN | port | msg count
       | sub-device(2) | CC | PID(2) | PDL | PD(PDL) | checksum(2)
   Multi-byte fields go most significant byte first. len = 24 + PDL
   (START code to the end of the PD). The checksum (§6.2.11) is the
   16-bit sum of every byte from the START code to the end of the PD.

   Discovery (§7): DISC_UNIQUE_BRANCH (CC 10, PID 0001, PD = lower UID,
   upper UID): an unmuted responder whose UID is in [lower, upper]
   answers WITHOUT break or MAB (§7.5, Table 7-1): 7 bytes FE (preamble),
   AA (separator), the encoded UID (EUID: each UID byte b as b|AA, b|55),
   the encoded checksum (the 16-bit sum of the 12 EUID bytes, hi|AA hi|55
   lo|AA lo|55). Several responders answering at once collide; only the
   controller can tell (a bad checksum), so it splits the range.
   DISC_MUTE (0002) / DISC_UN_MUTE (0003) to this UID: muted on / off, and
   an ACK with the 2-byte control field (§7.6.1); broadcast: no answer.
   GET (CC 20) / SET (30) to this UID or a broadcast: the request goes to
   the host, whose answer (response type, PDL, PD) is sent back with CC
   + 1 (21 / 31), source and destination swapped, the same TN and
   sub-device; nothing for a broadcast (§6.3.1).

   Timing (E1.20 §3, Table 3-2 "Responder packet timing" and Table 3-3
   "Responder turnaround"; numbers as I recall them from the standard):
   - a request's BREAK as received: >= 88 us (E1.11 Table 6 receive);
     MAB >= 8 us;
   - the responder's response: BREAK 176..352 us, MAB 12..88 us, inter-
     slot time < 2.0 ms (Table 3-2);
   - responder turnaround: the response (its BREAK, or a discovery
     answer's first byte) starts 176 us .. 2.0 ms after the end of the
     request's last stop bit (Table 3-3). *)
open Protodsl.Proto

let%pin rdm_tx = output and rdm_de = output
let%pin rdm_rx = input

let rdm = line ~tx:rdm_tx ~rx:rdm_rx ~bit_order:Lsb_first (Timing.period (us 4))

let%param my_uid = bits 48 (* manufacturer ID in bits 47..32 *)

(* The request's fields, in wire order: a field of n bytes read LSB first
   holds byte 0 (the most significant) in bits 7..0, so [bsw] swaps them
   into the number. Sending a field read this way sends the same bytes. *)
let%var len = bits 8 and dest = bits 48 and src = bits 48
let%var tn_port = bits 16 (* TN in 7..0, port in 15..8 *)
let%var mc_sd_cc = bits 32 (* message count 7..0, sub-device 23..8 (wire order), CC 31..24 *)
let%var pid = bits 16 (* wire order *)
let%var pdl = bits 8 and n = bits 8
let%var sum = bits 16 and ck = bits 16 and lower = bits 48 and upper = bits 48 and num = bits 48
let%var ok = bits 1 and muted = bits 1 and kind = bits 2 and dub = bits 1 and bc = bits 1

let%acc rsum = sum_acc ~width:16 ~word:8 ()
let%anchor rq_end = anchor

let euid_byte i = my_uid.:[47 - (8 * i), 40 - (8 * i)] (* UID byte i, most significant first *)

let bsw v =
  let k = width v / 8 in
  concat_msb (List.init k (fun i -> v.:[(8 * i) + 7, 8 * i]))

let w16 x = of_int ~width:16 x
let cc = mc_sd_cc.:[31, 24]
let pidn = bsw pid
let uid_dest = bsw dest

(* Host side. A GET/SET request: [pid; cc @: pdl] on requests, its PD
   bytes on pd_bytes. The host's answer: response type, PDL, the PD bytes. *)
let%to_host requests = bits 16 ~depth:16
let%to_host pd_bytes = bits 8 ~depth:256
let%to_host events = bits 8
let%from_host answer = bits 8 ~depth:256

type event = Bad_checksum | Not_rdm | Framing | Muted | Unmuted | Dub_answered | Answered | No_answer | Request

let report e = push events (code e ~width:8)

(* E1.11 Table 6 (receive): a BREAK is a low of 88 us or more. *)
let break_seen = stable (is rdm_rx low) ~for_:(us 88)

type st = Wait_break | Mab | Packet | Bad | Skip

let ch ~else_ items = chars ~stop:1 ~else_ items (* receive: only the first stop bit is required *)
let k x = of_int ~width:2 x

(* kind: what to answer once the machine ends: 0 nothing, 1 DUB, 2 mute
   ACK, 3 GET/SET answer from the host *)
let rx_states = function
  | Wait_break -> [ wait break_seen; goto Mab ]
  | Mab ->
      [ wait (is rdm_rx high);
        (* MAB >= 8 us (E1.11 Table 6): a fall sooner is not a packet *)
        wait (is rdm_rx low) ~timeout:(us 8) ~else_:[ goto Packet ];
        goto Wait_break ]
  | Packet ->
      [ reset rsum;
        receive rdm
          [ ch ~else_:[ goto Bad ]
              [ feed rsum [ expect (of_int ~width:8 0xCC) ~else_:[ goto Skip ] (* E1.20 §6.2.1 START code SC_RDM *);
                expect (of_int ~width:8 0x01) ~else_:[ goto Skip ] (* §6.2.2 SC_SUB_MESSAGE *);
                field len; field dest; field src; field tn_port; field mc_sd_cc; field pid; field pdl;
                (* a test in the frame, on what it read: DUB's PD is two UIDs *)
                branch ((cc ==:. 0x10) &: (pid ==:. 0x0100)) [ field lower; field upper ] ~else_:[ stream pd_bytes ~words:pdl ] ];
                field ck ] ];
        hold ~mark:rq_end (cycles 1) (* the request's end, 2 us into its last stop bit *);
        dub := (cc ==:. 0x10) &: (pidn ==:. 0x0001);
        kind := zero 2;
        ok := uid_dest ==: my_uid (* to this UID *);
        (* §6.2.3 broadcasts: FFFF:FFFFFFFF, or this manufacturer's mmmm:FFFFFFFF
           (wire order: the device ID is bits 47..16, the manufacturer 15..0) *)
        bc := dest.:[47, 16] ==: ones 32;
        bc := bc &: ((dest.:[15, 0] ==:. 0xFFFF) |: (bsw dest.:[15, 0] ==: my_uid.:[47, 32]));
        branch (~:(ok |: bc)) [ goto Wait_break ] (* for another responder *);
        branch ((cc ==:. 0x20) |: (cc ==:. 0x30))
          [ branch (bsw ck <>: value rsum) [ report Bad_checksum ]
              ~else_:[ push requests pidn; push requests (cc @: pdl); report Request; branch ok [ kind := k 3 ] ] ]
          ~else_:
            [ branch (bsw ck <>: value rsum) [ report Bad_checksum ]
                ~else_:
                  [ branch dub
                      [ (* into numbers, a step each (a 48-bit compare of a swap needs 3 temp words) *)
                        num := bsw lower;
                        dub := ~:muted &: (num <=: my_uid);
                        num := bsw upper;
                        branch (dub &: (my_uid <=: num)) [ kind := k 1 ] ];
                    branch ((cc ==:. 0x10) &: (pidn ==:. 0x0002)) [ muted := vdd; report Muted; branch ok [ kind := k 2 ] ];
                    branch ((cc ==:. 0x10) &: (pidn ==:. 0x0003)) [ muted := gnd; report Unmuted; branch ok [ kind := k 2 ] ] ] ] ]
  | Bad -> [ report Framing; goto Wait_break ]
  | Skip -> [ report Not_rdm; goto Wait_break ]

(* ---- the answers ---- *)

let%var rtype = bits 8 and rpdl = bits 8 and tmp = bits 8 (* CC + 1 *)

(* E1.20 Table 3-3: turnaround >= 176 us from the end of the request's
   last stop bit. The receive ends at the checksum's first stop bit's
   read (2 us into it), so 6 us of the request remain: 182 us after the
   receive; 190 here, counted from the anchor whatever the runs between
   cost. *)
let turnaround = hold ~from:rq_end (us 190)

(* E1.20 Table 3-2: the responder's BREAK 176..352 us, MAB 12..88 us. *)
let break_mab = seq [ drive rdm_de high; drive rdm_tx low; hold (us 180); drive rdm_tx high; hold (us 16) ]
let r8 x = reserved (of_int ~width:8 x)

(* the header of a response: dest = the request's source, src = us, same
   TN, response type, message count 0, same sub-device, CC + 1, PID, PDL *)
let header =
  [ r8 0xCC; r8 0x01; field (rpdl +:. 24); field src ]
  @ List.init 6 (fun i -> field (euid_byte i)) (* a 48-bit sent expression needs 3 temp words: a byte each *)
  @ [ field tn_port.:[7, 0]; field rtype; r8 0x00; field mc_sd_cc.:[23, 8]; field tmp; field pid; field rpdl ]

(* one send: header, PD (from the host, or the mute's 2-byte control
   field 0000, §7.6.1), checksum (most significant byte first: the line
   is LSB first, so a [checksum] would send the low byte first) *)
let answer_frame ~host =
  seq
    [ reset rsum;
      tmp := cc +:. 1;
      break_mab;
      send rdm
        [ chars ~stop:2
            [ feed rsum (header @ [ branch host [ stream answer ~words:rpdl ] ~else_:[ r8 0x00; r8 0x00 ] ]); field (bsw (value rsum)) ] ];
      drive rdm_de low ]

(* E1.20 §7.5 Table 7-1: the DISC_UNIQUE_BRANCH answer, no BREAK, no MAB *)
let dub_answer =
  seq
    [ (* the EUID sum: b|AA + b|55 over the 6 UID bytes *)
      sum := zero 16;
      seq (List.concat_map (fun i -> [ sum := sum +: uresize (euid_byte i |:. 0xAA) 16; sum := sum +: uresize (euid_byte i |:. 0x55) 16 ]) (List.init 6 Fun.id))
      (* (a feed of the EUID fields would do, but they are expressions sent
         once: summing them before the send is as short) *);
      drive rdm_de high (* a few us before the first start bit: the driver enable *);
      (* E1.20 Table 3-3: 176 us .. 2 ms after the request's end *)
      send ~from:rq_end ~at:(window (us 190) (us 1990)) rdm
        [ chars ~stop:2
            (List.init 7 (fun _ -> r8 0xFE)
            @ [ r8 0xAA ]
            @ List.concat_map (fun i -> [ field (euid_byte i |:. 0xAA); field (euid_byte i |:. 0x55) ]) (List.init 6 Fun.id)
            @ [ field (sum.:[15, 8] |:. 0xAA); field (sum.:[15, 8] |:. 0x55); field (sum.:[7, 0] |:. 0xAA); field (sum.:[7, 0] |:. 0x55) ]) ];
      drive rdm_de low;
      report Dub_answered ]

let%var host = bits 1

let respond =
  seq
    [ branch (kind ==:. 1) [ dub_answer; kind := zero 2 ];
      branch (kind <>:. 0)
        [ turnaround;
          branch (kind ==:. 2)
            [ rtype := zero 8 (* RESPONSE_TYPE_ACK *); rpdl := of_int ~width:8 2; host := gnd ]
            ~else_:
              [ (* the host answers within the turnaround window: by 1.7 ms after the request *)
                wait ~from:rq_end (has_data answer ~words:(of_int ~width:8 2)) ~timeout:(us 1700) ~else_:[ kind := zero 2; report No_answer ];
                branch (kind ==:. 3) [ pop answer ~into:rtype; pop answer ~into:rpdl; host := vdd ] ];
          branch (kind <>:. 0) [ answer_frame ~host; report Answered ] ];
      kind := zero 2 ]

let%transaction serve = [ muted := gnd; kind := zero 2; forever [ machine Wait_break ~on:[ (break_seen, Mab) ] rx_states; respond ] ]

let%process rdm_responder = [ serve ]

let%program rdm_ext_board = chip ~engines:Chip.[ times 2 full ] [ place rdm_responder [ rdm_tx => uo 0; rdm_de => uo 1; rdm_rx => ui 0 ] ]

(* two responders on one bus (the collision bench) *)
let%program rdm_ext_pair =
  chip ~engines:Chip.[ times 2 full ]
    [ place rdm_responder [ rdm_tx => uo 0; rdm_de => uo 1; rdm_rx => ui 0 ]; place rdm_responder [ rdm_tx => uo 2; rdm_de => uo 3; rdm_rx => ui 1 ] ]

let programs = [ ("rdm_ext_board", rdm_ext_board); ("rdm_ext_pair", rdm_ext_pair) ]
let rdm_board = rdm_ext_board and rdm_pair = rdm_ext_pair
