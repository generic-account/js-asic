(* SD card host, native SD mode, 1-bit bus (SD Physical Layer Simplified
   Specification v9.10). Three transactions:
     init         power-up and identification (4.2), ending with the card
                  selected, in the transfer state;
     read_block   CMD17: one 512-byte block on DAT0, with its CRC16 (4.3.3);
     any_command  another command and its response (CMD9, CMD13, ...).

   The host drives CLK; host and card change CMD and DAT0 after its fall,
   and read them on its rise (6.6, bus timing). Every frame is MSB first.

     command   0 1 index(6) argument(32) CRC7 1               (4.7.2)
     R1 R6 R7  0 0 index(6) content(32)  CRC7 1               (4.9)
     R2        0 0 111111   CID or CSD [127:1] with its CRC7, 1
     R3        0 0 111111   OCR(32)      1111111 1
     block     0 data(512 bytes) CRC16 1                     (3.6)

   CRC7 is x^7 + x^3 + 1, CRC16 x^16 + x^12 + x^5 + 1, both from 0 (4.5).
   A response's start bit is read before its frame (see [until_level]):
   that leaves its CRC7 as it is, since a leading 0 keeps a 0 register 0.

   CLK = 60 MHz / (2 x clk_half): 100..400 kHz for init (clk_half
   75..300), then up to 15 MHz (clk_half 2), set by the host between
   transactions. *)
open Protodsl.Proto

type sd_error =
  | No_response (* no start bit within N_CR = 64 clocks (4.12.4) *)
  | Bad_response (* transmission bit, index, check bits or end bit wrong *)
  | Response_crc
  | Card_error (* an error bit in the card status (4.10.1): see [status] *)
  | Unusable_card (* CMD8 echoed another voltage or check pattern *)
  | Not_ready (* ACMD41 still busy after 1 s (4.2.3.1) *)
  | Busy_timeout (* DAT0 still low long after an R1b *)
  | Read_timeout (* no data start bit within N_AC (4.6.2.1, 4.12.4) *)
  | Data_crc
  | Data_end_bit

let%pin clk = output
let%pin cmd = inout (* pulled up on the board *)
let%pin dat0 = input (* reads only; writing blocks would make it inout *)

let%param clk_half = bits 9
let sd_timing = Timing.clocked clk ~t_low:(cycles_of clk_half) ~t_high:(cycles_of clk_half) ~t_hold:(cycles 1)
let sd_cmd = line ~tx:cmd ~rx:cmd sd_timing
let sd_dat = line ~rx:dat0 sd_timing

let crc7 ?ok items = crc ~width:7 ~poly:0x09 ?ok items
let index n = of_int ~width:6 n
let no_arg = reserved (zero 32)

(* 4.7.2, after N_CC / N_RC (4.12.4): at least 8 clocks since the last
   command or response, CMD pulled high. *)
let cmd_frame idx arg = [ skip (of_int ~width:4 8); crc7 [ reserved gnd (* start *); reserved vdd (* host *); idx; arg ]; reserved vdd ]
let issue n arg = send sd_cmd (cmd_frame (reserved (index n)) arg)

(* ---------------- Waiting for a start bit ---------------- *)

let%var bit = bits 1 and clocks = bits 24 and missing = bits 1

type hunt = Hunting | Found

(* Clock bits on [ln] until it reads [level], at most [limit] of them;
   then [missing] says whether it never did. A transfer on [ln] right
   after continues the bit grid, so a frame can follow the start bit.
   About 10 cycles of steps a bit: at high speed CLK's low phase stretches. *)
(* GAP: [receive ~hunt] has no limit and no ~else_, and no transfer has a
   timeout, so "a start bit within n clocks" is this loop of 1-bit
   receives. [receive ~hunt:c ~within:n ~else_:[..]] would say it (also
   N_AC, R1b busy, and BiSS's start bit). *)
let until_level ln level limit =
  seq
    [ clocks := zero 24;
      missing := gnd;
      machine Hunting (function
        | Hunting ->
            [ receive ln [ field bit ];
              branch (bit ==: level) [ goto Found ];
              clocks := clocks +:. 1;
              branch (clocks ==: limit) [ missing := vdd ] ~else_:[ goto Hunting ] ]
        | Found -> []) ]

let n_cr = of_int ~width:24 64

(* GAP: [goto] reaches only the nearest machine, so the hunt cannot jump
   to "no response" itself: it ends, and the caller tests [missing]. *)
let response frame = seq [ until_level sd_cmd gnd n_cr; branch missing [ fail No_response ]; receive sd_cmd frame ]

(* ---------------- Responses (4.9), from the transmission bit ---------------- *)

let%result status = bits 32 (* card status (4.10.1), from the last R1 *)
let%var resp_ok = bits 1

let bad = [ fail Bad_response ]

(* R1 (4.9.1): the card echoes the command's index. *)
let r1 n = [ crc7 ~ok:resp_ok [ expect gnd ~else_:bad; expect (index n) ~else_:bad; field status ]; expect vdd ~else_:bad ]

(* 4.10.1: the bits of type E (errors): 31..26, 24..19, 16 and 3. *)
let error_bits = of_int ~width:32 0xFDF90008
let check_r1 = seq [ branch (~:resp_ok) [ fail Response_crc ]; branch ((status &: error_bits) <>:. 0) [ fail Card_error ] ]
let exchange n arg = seq [ issue n arg; response (r1 n); check_r1 ]

(* R2 (4.9.3): the CRC7 covers the register's 120 bits only. *)
let%result cid = bits 120
let r2 = [ expect gnd ~else_:bad; expect (ones 6) ~else_:bad; crc7 ~ok:resp_ok [ field cid ]; expect vdd ~else_:bad ]

(* R3 (4.9.4): no CRC; 1111111 in its place, then the end bit. *)
let%result ocr = bits 32
let r3 = [ expect gnd ~else_:bad; expect (ones 6) ~else_:bad; field ocr; expect (ones 8) ~else_:bad ]

(* R6 (4.9.5): the card's new RCA, then 16 bits of status. *)
let%result rca = bits 16
let%var rca_status = bits 16
let r6 = [ crc7 ~ok:resp_ok [ expect gnd ~else_:bad; expect (index 3) ~else_:bad; field rca; field rca_status ]; expect vdd ~else_:bad ]

(* R7 (4.9.6): voltage accepted 0001 (2.7-3.6 V), check pattern echoed. *)
let r7 =
  [ crc7 ~ok:resp_ok
      [ expect gnd ~else_:bad;
        expect (index 8) ~else_:bad;
        reserved (zero 20);
        expect (of_int ~width:4 1) ~else_:[ fail Unusable_card ];
        expect (of_int ~width:8 0xAA) ~else_:[ fail Unusable_card ] ];
    expect vdd ~else_:bad ]

(* ---------------- R1b busy ---------------- *)

let%param nac_limit = bits 24 (* clocks in 100 ms (4.6.2.1); also the busy limit *)

(* R1b (4.9.2): the card holds DAT0 low while busy, from up to 2 clocks
   after the end bit. Read past those, then clock until DAT0 is high. *)
let busy = seq [ receive sd_dat [ reserved (zero 2) ]; until_level sd_dat vdd nac_limit; branch missing [ fail Busy_timeout ] ]

(* ---------------- Init (4.2.3, figure 4-2) ---------------- *)

let%var arg = bits 32 and hcs = bits 1 and ccs = bits 1 and tries = bits 7

type init_state = Ask | Ready

let%transaction init =
  [ send sd_cmd [ reserved (ones 80) ] (* 6.4.1: at least 74 clocks, CMD high *);
    issue 0 no_arg (* GO_IDLE_STATE: no response *);
    (* CMD8 SEND_IF_COND; a version 1.x card does not answer (4.2.2) *)
    arg := of_int ~width:32 0x1AA;
    issue 8 (field arg);
    until_level sd_cmd gnd n_cr;
    branch missing [ hcs := gnd ] ~else_:[ receive sd_cmd r7; branch (~:resp_ok) [ fail Response_crc ]; hcs := vdd ];
    (* ACMD41 until OCR bit 31 says the card is ready, for at most 1 s
       (4.2.3.1); the clock stops between tries *)
    tries := zero 7;
    machine Ask (function
      | Ask ->
          [ tries := tries +:. 1;
            branch (tries ==:. 100) [ fail Not_ready ];
            arg := zero 32;
            exchange 55 (field arg) (* APP_CMD, RCA 0 *);
            arg := gnd @: hcs @: of_int ~width:30 0x00FF8000 (* HCS, 2.7-3.6 V *);
            issue 41 (field arg);
            response r3;
            branch (msb ocr) [ goto Ready ];
            hold (ms 10);
            goto Ask ]
      | Ready -> []);
    ccs := ocr.:[30, 30] (* SDHC/SDXC: block addresses *);
    issue 2 no_arg (* ALL_SEND_CID *);
    response r2;
    branch (~:resp_ok) [ fail Response_crc ];
    issue 3 no_arg (* SEND_RELATIVE_ADDR *);
    response r6;
    branch (~:resp_ok) [ fail Response_crc ];
    arg := rca @: zero 16;
    exchange 7 (field arg) (* SELECT_CARD, R1b *);
    busy;
    branch (~:ccs) [ arg := of_int ~width:32 512; exchange 16 (field arg) (* SET_BLOCKLEN 512 *) ] ]

(* ---------------- One block (4.3.3) ---------------- *)

let%param block = bits 32
let%to_host block_data = bits 8 ~depth:512
let%var data_ok = bits 1

let block_frame =
  [ crc ~width:16 ~poly:0x1021 ~ok:data_ok [ stream block_data ~words:(of_int ~width:10 512) ];
    expect vdd ~else_:[ fail Data_end_bit ] ]

(* CMD13 SEND_STATUS: the status CMD17's R1 would have carried (its error
   bits are cleared when read, 4.10.1). *)
let get_status = seq [ arg := rca @: zero 16; exchange 13 (field arg) ]

(* GAP: CMD17's R1 (on CMD) and its block (on DAT0) can overlap, as N_AC
   counts from the command's end bit (4.12.4). A line reads one pin per
   bit, so one engine cannot read both: this reads DAT0, leaves R1 unread,
   and gets the status with CMD13. A line with several rx pins read in the
   same bits (lanes: also the 4-bit bus, DAT0..3) would read both. *)
let%transaction read_block =
  [ arg := mux2 ccs block (block.:[22, 0] @: zero 9) (* SDSC: a byte address *);
    issue 17 (field arg) (* READ_SINGLE_BLOCK *);
    until_level sd_dat gnd nac_limit;
    branch missing [ get_status; fail Read_timeout ];
    receive sd_dat block_frame;
    branch (~:data_ok) [ fail Data_crc ];
    get_status ]

(* ---------------- Any command ---------------- *)

let%param cmd_index = bits 6 and cmd_arg = bits 32
let%param resp_kind = bits 2 (* 0: none; 1: R1, R1b, R6, R7 (into status); 2: R2 (long_resp); 3: R3 (ocr) *)
let%param resp_busy = bits 1 (* R1b *)
let%result long_resp = bits 120
let%var resp_index = bits 6

let any_response =
  [ expect gnd ~else_:bad;
    branch (resp_kind ==:. 2)
      [ expect (ones 6) ~else_:bad; crc7 ~ok:resp_ok [ field long_resp ]; expect vdd ~else_:bad ]
      ~else_:
        [ branch (resp_kind ==:. 3)
            [ expect (ones 6) ~else_:bad; field ocr; expect (ones 8) ~else_:bad ]
            ~else_:[ crc7 ~ok:resp_ok [ field resp_index; field status ]; expect vdd ~else_:bad ] ] ]

let%transaction any_command =
  [ send sd_cmd (cmd_frame (field cmd_index) (field cmd_arg));
    branch (resp_kind <>:. 0)
      [ response any_response;
        branch ((resp_kind <>:. 3) &: ~:resp_ok) [ fail Response_crc ];
        branch ((resp_kind ==:. 1) &: (resp_index <>: cmd_index)) [ fail Bad_response ];
        branch resp_busy [ busy ] ] ]

let%process sd_host = [ init; read_block; any_command ]

let%program sd_board = chip [ place sd_host [ clk => uo 0; cmd => uio 0; dat0 => ui 0 ] ]
