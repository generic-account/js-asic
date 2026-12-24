(* Instruction decode of the barrel engine (barrel.ml): the study's 32-bit
   one-op ISA (docs/studies/barrel-study.md §2), made concrete. The
   pipeline only sees [Ctl]: a new ISA (hw/src/bisa.ml) replaces [decode]
   and [Asm] here and leaves barrel.ml alone, as long as it can say what it
   wants in Ctl's terms.

   Formats (bits; registers r0..r7, 16-bit data; pairs r0:r1 .. r6:r7,
   the odd register the high half):

     R   op 31:26 | rd 25:23 | ra 22:20 | rb 19:17 | 0 16 | aux 15:0
     I   op 31:26 | rd 25:23 | ra 22:20 | -  19:17 | 1 16 | imm 15:0
     B   op 31:26 | ra 25:23 | cc 22:20 | imm8 19:12 | target 11:0
     P   op 31:26 | r 25:23  | port 22:18 | n-1 17:14 | flags 13:9 | aux 8:4 | - 3:0
     W   op 31:26 | src0 25:19 | src1 18:12 | target 11:0
     ON  op 31:26 | k 25:24 | src 23:17 | - | target 11:0      OFF: mask 3:0
     M   op 31:26 | rd 25:23 | ra 22:20 | ch 19:17 | 0 16 | imm 15:0

   Changes from the study's table: the P format's port field is 5 bits
   (one port per pin, up to 24) and takes the study's rs field (OUT/START
   "at T" use the thread's T); n is stored as n-1 in 4 bits; event sources
   are 7 bits (W: src0 7 + src1 7, no ~on entry field; ON has its own k).

   Opcodes ([Op]):
     ALU  (R or I: b = rb or imm16; flags Z N always, C for arithmetic)
       0 ADD 1 ADDC 2 SUB 3 SUBC 4 AND 5 OR 6 XOR 7 ANDN 8 SHL 9 SHR
       10 SAR 11 CMP 12 CMPC 13 MOV (LDI = MOV #imm) 14 SEL (C ? ra : b)
       15 TST (AND, flags only)
       16 EXT rd, ra, pos, len   (aux: pos 3:0, len-1 7:4)
       17 INS rd, rb, pos, len   (rd's field pos..pos+len-1 = rb's low bits)
       18 BREV rd, ra, n         (aux: n-1 3:0: the low n bits reversed)
       19 PAR ra, b              (C = parity of ra & b)
       20 CRC rd:rd+1, rb, ...   (aux: n-1 2:0, lsb 3, hi byte 4, poly 6:5)
          The pair holds the CRC state (width <= 32). msb mode: the state
          MSB-aligned, the poly table entry MSB-aligned, the top n bits of
          the byte, MSB first. lsb mode (reflected CRCs): the same poly
          entry, the state LSB-aligned (reflected), the low n bits of the
          byte, LSB first.
     memory (data SRAM word addresses, 10 bits; page = the thread's page*16)
       24 LD rd, [page+imm]   25 LDX rd, [ra+imm]
       26 ST rd, [page+imm]   27 STX rd, [ra+imm]     (rd is the data)
       28 PUSH ch, ra (blocks while full)  29 POP rd, ch (blocks while empty)
       30 CHK ch (Z = empty, C = has room)
     ports (P; the timed port, hw/src/tport.ml; barrel.ml's W stage
     turns each into one port command)
       32 OUT p, r, n, flags   an item: the word r, n bits; flags ([Pf])
          tx 0, keep 1, last 2, rep 3, seg 4 are the item's f[8:4]
          (a segment's count is r). Blocks while ~txr.
       33 IN r, p (blocks until rxv; the word in r's top n bits; P flag =
          any port flag set)
       34 PSTART p, n, flags   an RX word: OUT with keep (blocks while ~txr)
       35 PCFG p, aux(field), r   config field 0 mode, 1 a, 2 b (blocks
          while the port is busy)
       36 PSTAT r, p (r = {busy 6, rxv 5, txr 4, flags 3:0}; clears the
          flags it read)
       37 PABORT p (STOP)      38 DRV p, r (a segment: r[0] level, r[1]
          drive, held; blocks while ~txr)
       aux[0] (@T) on OUT, PSTART, DRV: instead, only a delay segment
       that holds the pin and makes the next item start at the thread's
       T (write it to an idle port by T - 4, the next item by T - 3).
     time
       40 TIME rd   41 SETT ra (T = ra)   42 ADDT b (T += rb / imm)
     control
       48 B cc, L   49 BEQI ra, #imm8, L   50 BNEI   51 BLTUI (unsigned)
       52 CALL L (one level: LR)   53 RET   54 WAIT src0, src1, L
          (src0 true: next; else src1 true: jump to L; else wait)
       55 ON k, src, L   56 OFF mask   57 DONE   58 FAIL #e (imm 7:0)
       anything else: NOP
   cc: 0 always, 1 Z, 2 NZ, 3 C, 4 NC, 5 N, 6 P, 7 NP.

   Event sources (7 bits: kind 6:5, index 4:0):
     kind 0: index < 24 port txr; 24..31 channel has_data
     kind 1: index < 24 port rxv; 24..31 channel has_room
     kind 2: index < 24 port event (a flag set); 24 T reached (now - T >= 0,
             signed); 25 always
     kind 3: index < 24 port watch (its synchronised pin is low)
     anything else: never *)
open! Base
open Hardcaml
open Signal

module Op = struct
  let add = 0
  let addc = 1
  let sub = 2
  let subc = 3
  let and_ = 4
  let or_ = 5
  let xor = 6
  let andn = 7
  let shl = 8
  let shr = 9
  let sar = 10
  let cmp = 11
  let cmpc = 12
  let mov = 13
  let sel = 14
  let tst = 15
  let ext = 16
  let ins = 17
  let brev = 18
  let par = 19
  let crc = 20
  let ld = 24
  let ldx = 25
  let st = 26
  let stx = 27
  let push = 28
  let pop = 29
  let chk = 30
  let out = 32
  let in_ = 33
  let pstart = 34
  let pcfg = 35
  let pstat = 36
  let pabort = 37
  let drv = 38
  let time = 40
  let sett = 41
  let addt = 42
  let b = 48
  let beqi = 49
  let bnei = 50
  let bltui = 51
  let call = 52
  let ret = 53
  let wait = 54
  let on = 55
  let off = 56
  let done_ = 57
  let fail = 58
  let nop = 63
end

(* ALU functions (Ctl.alu) *)
module Alu = struct
  let add = 0 (* a + b + cin; cin and the b inversion by Ctl.sub / carry *)
  let and_ = 1
  let or_ = 2
  let xor = 3
  let andn = 4
  let shl = 5
  let shr = 6
  let sar = 7
  let mov = 8
  let sel = 9
  let ext = 10
  let ins = 11
  let brev = 12
end

(* X-stage result (Ctl.res) and W-stage write source (Ctl.wsrc) *)
module Res = struct
  let alu = 0
  let time = 1
  let rx = 2
  let status = 3
end

module Wsrc = struct
  let res = 0
  let mem = 1
  let crc = 2
end

(* Ctl.p_op *)
module Pop = struct
  let none = 0
  let out = 1
  let in_ = 2
  let start = 3
  let cfg = 4
  let stat = 5
  let abort = 6
  let drive = 7
end

(* OUT / PSTART flags (the port item's f[8:4]) *)
module Pf = struct
  let tx = 1
  let keep = 2
  let last = 4
  let rep = 8
  let seg = 16
end

(* Ctl.ch_op *)
module Chop = struct
  let none = 0
  let push = 1
  let pop = 2
  let chk = 3
end

(* Ctl.fl_src: where the written flags come from *)
module Flsrc = struct
  let alu = 0 (* Z N from the result, C from the adder / parity *)
  let chk = 1 (* Z = empty, C = has room *)
  let port = 2 (* P = rx_flag *)
end

(* Ctl.cmpi *)
module Cmpi = struct
  let none = 0
  let eq = 1
  let ne = 2
  let ltu = 3
end

(* event source numbers *)
module Src = struct
  let tx_ready p = p
  let rx_valid p = 32 + p
  let event p = 64 + p
  let watch p = 96 + p
  let has_data c = 24 + c
  let has_room c = 32 + 24 + c
  let t = 64 + 24
  let always = 64 + 25
  let never = 127
end

module Ctl = struct
  type 'a t =
    { rd : 'a [@bits 3] (* register written *)
    ; pa : 'a [@bits 3] (* pair-port read: A = pa's register, the pair = pa's pair *)
    ; rb : 'a [@bits 3] (* B-port read *)
    ; use_imm : 'a (* b = imm instead of the B read *)
    ; imm : 'a [@bits 16] (* imm16, or aux *)
    ; alu : 'a [@bits 4]
    ; sub : 'a (* invert b, carry in 1 (or C) *)
    ; carry : 'a (* carry in from C *)
    ; wr : 'a (* write rd *)
    ; wsrc : 'a [@bits 2]
    ; res : 'a [@bits 2]
    ; fl_we : 'a [@bits 4] (* Z C N P *)
    ; fl_src : 'a [@bits 2]
    ; z_chain : 'a (* Z = old Z & result zero (ADDC SUBC CMPC) *)
    ; par : 'a (* C = parity *)
    ; crc : 'a
    ; br : 'a
    ; cc : 'a [@bits 3]
    ; cmpi : 'a [@bits 2]
    ; imm8 : 'a [@bits 8]
    ; target : 'a [@bits 12]
    ; call : 'a
    ; ret : 'a
    ; mem_ld : 'a
    ; mem_st : 'a
    ; mem_x : 'a (* address ra + imm, else page + imm *)
    ; ch_op : 'a [@bits 2]
    ; ch : 'a [@bits 3]
    ; p_op : 'a [@bits 3]
    ; port : 'a [@bits 5]
    ; p_n : 'a [@bits 4]
    ; p_flags : 'a [@bits 5]
    ; p_aux : 'a [@bits 5]
    ; sett : 'a
    ; addt : 'a
    ; wait : 'a
    ; src0 : 'a [@bits 7]
    ; src1 : 'a [@bits 7]
    ; on : 'a
    ; on_k : 'a [@bits 2]
    ; on_src : 'a [@bits 7]
    ; off : 'a
    ; done_ : 'a
    ; fail : 'a
    }
  [@@deriving hardcaml]
end

let decode (w : Signal.t) : Signal.t Ctl.t =
  let f hi lo = select w hi lo in
  let op = f 31 26 in
  let is k = op ==:. k in
  let any l = List.fold l ~init:gnd ~f:(fun acc k -> acc |: is k) in
  let alu_ops = List.init 16 ~f:Fn.id in
  let is_alu = any alu_ops in
  let rd = f 25 23
  and ra = f 22 20
  and rb = f 19 17 in
  let imm_bit = bit w 16 in
  let b_fmt = any [ Op.beqi; Op.bnei; Op.bltui ] in
  let p_fmt = any [ Op.out; Op.in_; Op.pstart; Op.pcfg; Op.pstat; Op.pabort; Op.drv ] in
  let pa =
    mux2
      (any [ Op.ins; Op.crc ] |: b_fmt |: p_fmt)
      rd (* INS reads rd; CRC its pair; B/P formats keep the register at 25:23 *)
      ra
  in
  let rb_read = mux2 (any [ Op.st; Op.stx ]) rd rb in
  let use_imm = (is_alu |: is Op.par |: is Op.addt) &: imm_bit in
  let alu =
    let c k = of_int ~width:4 k in
    let table =
      [ Op.and_, Alu.and_; Op.tst, Alu.and_; Op.or_, Alu.or_; Op.xor, Alu.xor
      ; Op.andn, Alu.andn; Op.shl, Alu.shl; Op.shr, Alu.shr; Op.sar, Alu.sar
      ; Op.mov, Alu.mov; Op.sel, Alu.sel; Op.ext, Alu.ext; Op.ins, Alu.ins
      ; Op.brev, Alu.brev ]
    in
    List.fold table ~init:(c Alu.add) ~f:(fun acc (o, a) -> mux2 (is o) (c a) acc)
  in
  let arith = any [ Op.add; Op.addc; Op.sub; Op.subc; Op.cmp; Op.cmpc ] in
  let sub = any [ Op.sub; Op.subc; Op.cmp; Op.cmpc ] in
  let carry = any [ Op.addc; Op.subc; Op.cmpc ] in
  let writes_alu =
    (is_alu &: ~:(any [ Op.cmp; Op.cmpc; Op.tst ])) |: any [ Op.ext; Op.ins; Op.brev ]
  in
  let wr =
    writes_alu |: any [ Op.ld; Op.ldx; Op.pop; Op.in_; Op.pstat; Op.time ]
  in
  let c2 k = of_int ~width:2 k in
  let wsrc =
    mux2 (any [ Op.ld; Op.ldx; Op.pop ]) (c2 Wsrc.mem) (mux2 (is Op.crc) (c2 Wsrc.crc) (c2 Wsrc.res))
  in
  let res =
    mux2 (is Op.time) (c2 Res.time) (mux2 (is Op.in_) (c2 Res.rx) (mux2 (is Op.pstat) (c2 Res.status) (c2 Res.alu)))
  in
  (* flags: bit 0 Z, 1 C, 2 N, 3 P *)
  let zn = is_alu |: any [ Op.ext; Op.ins; Op.brev ] in
  let fl_we =
    concat_lsb
      [ zn |: is Op.chk; arith |: is Op.par |: is Op.chk; zn; is Op.in_ ]
  in
  let fl_src =
    mux2 (is Op.chk) (c2 Flsrc.chk) (mux2 (is Op.in_) (c2 Flsrc.port) (c2 Flsrc.alu))
  in
  let p_op =
    let c k = of_int ~width:3 k in
    List.fold
      [ Op.out, Pop.out; Op.in_, Pop.in_; Op.pstart, Pop.start; Op.pcfg, Pop.cfg
      ; Op.pstat, Pop.stat; Op.pabort, Pop.abort; Op.drv, Pop.drive ]
      ~init:(c Pop.none)
      ~f:(fun acc (o, p) -> mux2 (is o) (c p) acc)
  in
  let ch_op =
    mux2 (is Op.push) (c2 Chop.push) (mux2 (is Op.pop) (c2 Chop.pop) (mux2 (is Op.chk) (c2 Chop.chk) (c2 Chop.none)))
  in
  let cmpi =
    mux2 (is Op.beqi) (c2 Cmpi.eq) (mux2 (is Op.bnei) (c2 Cmpi.ne) (mux2 (is Op.bltui) (c2 Cmpi.ltu) (c2 Cmpi.none)))
  in
  { rd
  ; pa
  ; rb = rb_read
  ; use_imm
  ; imm = f 15 0
  ; alu
  ; sub
  ; carry
  ; wr
  ; wsrc
  ; res
  ; fl_we
  ; fl_src
  ; z_chain = carry
  ; par = is Op.par
  ; crc = is Op.crc
  ; br = is Op.b |: b_fmt
  ; cc = mux2 (is Op.b) (f 22 20) (zero 3)
  ; cmpi
  ; imm8 = f 19 12
  ; target = f 11 0
  ; call = is Op.call
  ; ret = is Op.ret
  ; mem_ld = any [ Op.ld; Op.ldx ]
  ; mem_st = any [ Op.st; Op.stx ]
  ; mem_x = any [ Op.ldx; Op.stx ]
  ; ch_op
  ; ch = f 19 17
  ; p_op
  ; port = f 22 18
  ; p_n = f 17 14
  ; p_flags = f 13 9
  ; p_aux = f 8 4
  ; sett = is Op.sett
  ; addt = is Op.addt
  ; wait = is Op.wait
  ; src0 = f 25 19
  ; src1 = f 18 12
  ; on = is Op.on
  ; on_k = f 25 24
  ; on_src = f 23 17
  ; off = is Op.off
  ; done_ = is Op.done_
  ; fail = is Op.fail
  }
;;

(* Assembler, for tests: [assemble] resolves labels (two passes). *)
module Asm = struct
  type item =
    | Label of string
    | I of ((string -> int) -> int)

  let fld v hi lo = (v land ((1 lsl (hi - lo + 1)) - 1)) lsl lo
  let r op rd ra rb aux = fld op 31 26 lor fld rd 25 23 lor fld ra 22 20 lor fld rb 19 17 lor fld aux 15 0
  let i op rd ra imm = fld op 31 26 lor fld rd 25 23 lor fld ra 22 20 lor (1 lsl 16) lor fld imm 15 0
  let k w = I (fun _ -> w)
  let label s = Label s

  (* ALU, register and immediate forms *)
  let alu op rd ra rb = k (r op rd ra rb 0)
  let alui op rd ra imm = k (i op rd ra imm)
  let add rd ra rb = alu Op.add rd ra rb
  let addi rd ra imm = alui Op.add rd ra imm
  let sub rd ra rb = alu Op.sub rd ra rb
  let subi rd ra imm = alui Op.sub rd ra imm
  let andi rd ra imm = alui Op.and_ rd ra imm
  let ori rd ra imm = alui Op.or_ rd ra imm
  let xori rd ra imm = alui Op.xor rd ra imm
  let shli rd ra n = alui Op.shl rd ra n
  let shri rd ra n = alui Op.shr rd ra n
  let cmp ra rb = alu Op.cmp 0 ra rb
  let cmpi ra imm = alui Op.cmp 0 ra imm
  let mov rd rb = alu Op.mov rd 0 rb
  let ldi rd imm = alui Op.mov rd 0 imm
  let ext rd ra ~pos ~len = k (r Op.ext rd ra 0 (fld pos 3 0 lor fld (len - 1) 7 4))
  let ins rd rb ~pos ~len = k (r Op.ins rd 0 rb (fld pos 3 0 lor fld (len - 1) 7 4))
  let brev rd ra n = k (r Op.brev rd ra 0 (n - 1))

  let crc ?(n = 8) ?(lsb = false) ?(hi = false) ?(poly = 0) pair rb =
    k (r Op.crc pair 0 rb (fld (n - 1) 2 0 lor fld (Bool.to_int lsb) 3 3 lor fld (Bool.to_int hi) 4 4 lor fld poly 6 5))
  ;;

  (* memory, channels *)
  let ld rd imm = k (r Op.ld rd 0 0 imm)
  let ldx rd ra imm = k (r Op.ldx rd ra 0 imm)
  let st rd imm = k (r Op.st rd 0 0 imm)
  let stx rd ra imm = k (r Op.stx rd ra 0 imm)
  let push ch ra = k (r Op.push 0 ra ch 0)
  let pop rd ch = k (r Op.pop rd 0 ch 0)
  let chk ch = k (r Op.chk 0 0 ch 0)

  (* ports *)
  let p op ?(n = 1) ?(flags = 0) ?(aux = 0) reg port =
    k (fld op 31 26 lor fld reg 25 23 lor fld port 22 18 lor fld (n - 1) 17 14 lor fld flags 13 9 lor fld aux 8 4)
  ;;

  (* flags: Pf.*; [seg] items take their count from ra *)
  let out ?flags port ra n = p Op.out ~n ?flags ra port
  let in_ rd port = p Op.in_ rd port
  let pstart ?flags port n = p Op.pstart ~n ?flags 0 port
  let pcfg port field ra = p Op.pcfg ~aux:field ra port
  let pstat rd port = p Op.pstat rd port
  let pabort port = p Op.pabort 0 port
  let drv port ra = p Op.drv ra port

  (* @T: the delay segment that starts the port's next item at T *)
  let at port = p Op.out ~aux:1 0 port

  (* time *)
  let time rd = k (r Op.time rd 0 0 0)
  let sett ra = k (r Op.sett 0 ra 0 0)
  let addt imm = k (i Op.addt 0 0 imm)

  (* control *)
  let target l f = fld (f l) 11 0
  let b ?(cc = 0) l = I (fun f -> fld Op.b 31 26 lor fld cc 22 20 lor target l f)
  let jmp l = b l
  let bz l = b ~cc:1 l
  let bnz l = b ~cc:2 l
  let bc l = b ~cc:3 l
  let bnc l = b ~cc:4 l
  let bi op ra imm8 l = I (fun f -> fld op 31 26 lor fld ra 25 23 lor fld imm8 19 12 lor target l f)
  let beqi ra imm8 l = bi Op.beqi ra imm8 l
  let bnei ra imm8 l = bi Op.bnei ra imm8 l
  let bltui ra imm8 l = bi Op.bltui ra imm8 l
  let call l = I (fun f -> fld Op.call 31 26 lor target l f)
  let ret = k (fld Op.ret 31 26)
  let wait ?(src1 = Src.never) ?(l = "") src0 =
    I (fun f -> fld Op.wait 31 26 lor fld src0 25 19 lor fld src1 18 12 lor if String.is_empty l then 0 else target l f)
  ;;

  let on kk src l = I (fun f -> fld Op.on 31 26 lor fld kk 25 24 lor fld src 23 17 lor target l f)
  let off mask = k (fld Op.off 31 26 lor fld mask 3 0)
  let done_ = k (fld Op.done_ 31 26)
  let fail e = k (fld Op.fail 31 26 lor fld e 7 0)
  let nop = k (fld Op.nop 31 26)

  (* [org]: the address of the first word (labels are absolute) *)
  let assemble ?(org = 0) items =
    let tbl = Hashtbl.create (module String) in
    let _ =
      List.fold items ~init:org ~f:(fun pc -> function
        | Label s ->
          Hashtbl.set tbl ~key:s ~data:pc;
          pc
        | I _ -> pc + 1)
    in
    let find s =
      match Hashtbl.find tbl s with
      | Some a -> a
      | None -> failwith ("Asm: unknown label " ^ s)
    in
    List.filter_map items ~f:(function
      | Label _ -> None
      | I f -> Some (f find))
  ;;
end
