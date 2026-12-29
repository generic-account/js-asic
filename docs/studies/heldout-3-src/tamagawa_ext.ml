(* lang-ext variant (line ~de, receive ~from ~at): see tamagawa.ml for the
   standard; only the differences are commented here.

   Tamagawa T-format (Smartabs) encoder master, 2.5 Mbit/s over RS-485
   half duplex. From the T-format communication spec as published in
   Tamagawa encoder manuals (TS5700N8401 / TS5667 "Communication
   specification"; section and table names below are those of that
   document as recalled, not re-checked against the text).

   Physical (spec "Transmission specification"): NRZ, 2.5 Mbit/s (400 ns a
   bit = 24 cycles at 60 MHz, exact), RS-485 half duplex, one encoder.
   Every field is 10 bits: start bit 0, 8 data bits LSB first, delimiter
   (stop) 1; the fields of one frame follow back to back.

   Request (spec "Control field"): CF = sync code 010 (bits 0..2, LSB
   first: 0 1 0), data ID DI0..DI3 (bits 3..6), ID parity CC (bit 7, even
   over DI). ID0 = 0x02, ID1 = 0x8A, ID2 = 0x92, ID3 = 0x1A, ID6 = 0x32,
   ID7 = 0xBA, ID8 = 0xC2, IDC = 0x62, IDD = 0xEA. ID6 (EEPROM write)
   adds ADF EDF CRC, IDD (EEPROM read) ADF CRC.

   Response (spec "Data frame", per data ID):
     ID0, ID7, ID8, IDC : CF SF ABS0 ABS1 ABS2 CRC
     ID1                : CF SF ABM0 ABM1 ABM2 CRC
     ID2                : CF SF ENID CRC
     ID3                : CF SF ABS0..2 ENID ABM0..2 ALMC CRC
     ID6, IDD           : CF ADF EDF CRC
   SF (status field): bits 0-3 information (0), bit 4 EA0 (counting
   error), bit 5 EA1 (OR of the ALMC errors), bit 6 CA0 (request parity
   error), bit 7 CA1 (request delimiter error).
   CRC (spec "CRC"): G(x) = x^8 + 1 over the 8-bit data of every field
   from CF on (start and delimiter bits not included): the XOR of the
   bytes.
   Timing (spec "Communication timing"): the encoder answers within
   t_R <= 3 us of the request's delimiter (as recalled); the master turns
   its driver off right after its last delimiter bit. *)
open Protodsl.Proto

type error = No_response | Bad_cf | Crc_error | Framing | Request_error | Late

let%pin tx = output and de = output
let%pin rx = input

(* 2.5 Mbit/s: 24 cycles a bit (spec "Transmission specification");
   TAMA_BIT overrides it for the probe's speed search *)
let bit_cycles = match Sys.getenv_opt "TAMA_BIT" with Some s -> int_of_string s | None -> 24
let bit = cycles bit_cycles
(* lang-ext: [~de] drives the transceiver's DE in the bits we send, to
   the end of the last delimiter *)
let bus = line ~tx ~rx ~de ~bit_order:Lsb_first (Timing.period bit)
let%anchor sent = anchor

let%param id = bits 4 (* the data ID code DI3..DI0 *)
let%param adf_out = bits 8 (* ID6, IDD: EEPROM address (bit 7 busy = 0) *)
let%param edf_out = bits 8 (* ID6: EEPROM data *)
let%var cf = bits 8 and cf_echo = bits 8 and crc_ok = bits 1 and chars_ok = bits 1 and armed = bits 1

let%result sf = bits 8
let%result abs = bits 24 (* single-turn data ABS0..ABS2, ABS0 first *)
let%result abm = bits 24 (* multi-turn data *)
let%result enid = bits 8
let%result almc = bits 8
let%result adf = bits 8
let%result edf = bits 8

let is_id k = id ==:. k
let eeprom = is_id 6 |: is_id 0xD

(* CF = CC @ DI3..DI0 @ 010; CC is the even parity of DI *)
let make_cf = cf := reduce ~f:( ^: ) (List.init 4 (fun i -> id.:[i, i])) @: id @: of_int ~width:3 0b010

(* Fields: start 0, 8 bits LSB first, delimiter 1 ([chars ~stop:1]). The
   CRC (x^8 + 1: poly 0x01 without the x^8 term) over the data bits is the
   XOR of the bytes; inside the [chars], its 8 bits are framed as a field
   of their own. *)
let crc8 ?ok items = crc ?ok ~width:8 ~poly:0x01 items
let fields ~ok items = chars ~stop:1 ~ok items

type st = Request | Timeout

(* Response frame timeout: the longest response (ID3: 11 fields, 110 bits
   = 2640 cycles) plus t_R, rounded up (60 us at 2.5 Mbit/s). *)
let frame_timeout = cycles (150 * bit_cycles)

let%transaction transfer =
  [ make_cf;
    (* request: CF (ID6: ADF EDF; IDD: ADF; then a CRC over the request) *)
    send bus
      [ fields ~ok:chars_ok
          [ branch eeprom
              [ crc8 [ field cf; field adf_out; branch (is_id 6) [ field edf_out ] ] ]
              ~else_:[ field cf ] ] ];
    (* the anchor: the cycle after the request's last read (mid delimiter) *)
    hold ~mark:sent (cycles 1);
    armed := vdd;
    machine Request ~on:[ (stable armed ~for_:frame_timeout, Timeout) ] (function
      | Request ->
          [ (* lang-ext: the response's start bit within t_R (3 us) of the
               delimiter's end (12 cycles after the anchor) *)
            receive ~from:sent ~at:(window (cycles 0) (cycles ((bit_cycles / 2) + 180))) ~else_:[ armed := gnd; fail Late ] bus
              [ fields ~ok:chars_ok
                  [ crc8 ~ok:crc_ok
                      [ (* WORKAROUND: [expect] takes a constant only, so
                           the echoed CF is read and compared after *)
                        field cf_echo;
                        branch eeprom [ field adf; field edf ]
                          ~else_:
                            [ field sf;
                              branch (is_id 1) [ field abm ]
                                ~else_:
                                  [ branch (is_id 2) [ field enid ]
                                      ~else_:
                                        [ field abs;
                                          branch (is_id 3) [ field enid; field abm; field almc ] ] ] ] ] ] ];
            armed := gnd;
            branch (~:chars_ok) [ fail Framing ];
            branch (~:crc_ok) [ fail Crc_error ];
            branch (cf_echo <>: cf) [ fail Bad_cf ];
            (* CA0, CA1: the encoder saw a bad request *)
            branch (~:eeprom &: (sf.:[7, 6] <>:. 0)) [ fail Request_error ] ]
      | Timeout -> [ armed := gnd; fail No_response ]) ]

let%process tamagawa_master = [ transfer ]

let%program tamagawa_board = chip [ place tamagawa_master [ tx => uo 0; de => uo 1; rx => ui 0 ] ]
let programs = [ ("tamagawa_ext", tamagawa_board) ]
