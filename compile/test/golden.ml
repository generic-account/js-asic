(* The golden words of cases.ml (reviewed by hand against isa.ml sections
   8 and 9); regenerate with test_compile -print after a reviewed change. *)
let goldens : (string * string list) list = [
  ("fop", [
    "RUN fop f0 := lut44(f1, f2, c) | c false dl 1 | done t 0 set 0";
  ]);
  ("logic", [
    "RUN logic r2 := lute(r3, r4) /16 | c false dl 0 | seq t 0 set 0";
    "IMM logic r2 := lut6(r2, 0xff) /16 | dl 1 | done t 0 set 0";
  ]);
  ("add", [
    "RUN add r2 := r4 + r6 + 0 /16 | c false dl 0 | seq t 0 set 0";
    "RUN add r3 := r5 + r7 + cy /16 | c false dl 2 | next t 0 set 0";
    "IMM add r8 := r9 + 0xfffc + 1 /16 | dl 1 | done t 0 set 0";
  ]);
  ("cmp", [
    "RUN cmp - := r2 lt r4 /16 | c false dl 0 | seq t 0 set 0";
    "RUN cmp f0 := r3 lt r5 chain /16 | c false dl 1 | next t 0 set 0";
    "IMM cmp f0 := ~r6 eq 0x7 | dl 1 | done t 0 set 0";
  ]);
  ("not", [
    "RUN logic r2 := lut2(r3, r4) /16 | c false dl 1 | done t 0 set 0";
  ]);
  ("concat", [
    "RUN fsh r2 := (r2+1:r2) >> 8 [8,16) | c false dl 0 | seq t 0 set 0";
    "RUN fsh r2 := acc | (r3+1:r3) >> 12 [4,8) | c false dl 0 | seq t 0 set 0";
    "IMM logic r2 := lute(r2, 0x5) /16 | dl 0 | seq t 0 set 0";
    "RUN bset r2 := r2[3] <- f0 | c false dl 5 | done t 0 set 0";
  ]);
  ("select", [
    "RUN fsh r4 := (r2+1:r2) >> 8 [0,16) | c false dl 1 | next t 0 set 0";
    "RUN btst f0 := r5[3] | c false dl 1 | done t 0 set 0";
  ]);
  ("mux2", [
    "RUN mux r2 := c ? r4 : r3 /16 | c f0 dl 2 | next t 0 set 0";
    "IMM mux r2 := f0 ? 0x1234 : r3 | dl 2 | done t 0 set 0";
  ]);
  ("muxn", [
    "RUN sel pr := r3 /2; r2 := r4 | c false dl 0 | seq t 0 set 0";
    "RUN mux r2 := pr>=1 ? r5 : r2 /16 | c false dl 0 | seq t 0 set 0";
    "IMM mux r2 := pr>=2 ? 0x5 : r2 | dl 0 | seq t 0 set 0";
    "RUN mux r2 := pr>=3 ? r4 : r2 /16 | c false dl 1 | done t 0 set 0";
  ]);
  ("shift", [
    "RUN fsh r2 := (r3+1:r3) >> 0 [0,4) | c false dl 0 | seq t 0 set 0";
    "RUN fshp r2 := (0:r4) << r2, lo /16 | c false dl 1 | done t 0 set 0";
  ]);
  ("push", [
    "RUN nop | c false dl 0 | seq t 0 set 0";
    "RUN push ch0[0] := r4 last | c false dl 0 | next t 0 set 0";
    "RUN push ch1[0] := r2 | c false dl 0 | seq t 0 set 0";
    "RUN push ch1[1] := r3 last | c false dl 0 | done t 0 set 0";
  ]);
  ("pop", [
    "RUN pop r2 := ch0[0+1:0] >> 0 /16 wait | c false dl 0 | seq t 0 set 0";
    "RUN pop r3 := ch0[1+1:1] >> 0 /16 last | c false dl 0 | done t 0 set 0";
  ]);
  ("branch", [
    "RUN cmp f0 := r2 eq r3 /16 | c ~f0 dl 1 | br t 2 set 0";
    "IMM logic r4 := luta(zero, 0x1) /16 | dl 0 | done t 0 set 0";
    "IMM logic r4 := luta(zero, 0x2) /16 | dl 0 | done t 0 set 0";
  ]);
  ("drive", [
    "RUN drv pin1 high | c false dl 0 | done t 0 set 0";
  ]);
  ("fail", [
    "RUN logic r2 := lutc(r3, zero) /16 | c false dl 0 | fail t 3 set 0";
  ]);
  ("machine", [
    "RUN drv pin1 low | c false dl 0 | next t 0 set 1";
    "RUN nop | c false dl 0 | jmp t 2 set 0";
    "RUN drv pin1 high | c false dl 0 | next t 0 set 0";
    "RUN nop | c false dl 0 | jmp t 0 set 0";
    "RUN nop | c false dl 0 | done t 0 set 0";
  ]);
  ("hold", [
    "TIMED false len 100 | br t 0 set 0";
    "TIMED false len r2 floor 4 | jmp t 2 set 0";
    "RUN nop | c false dl 0 | done t 0 set 0";
  ]);
  ("wait", [
    "TIMED pin2 len 50 | seq t 2 set 0";
    "RUN drv pin1 low | c false dl 0 | done t 0 set 0";
    "RUN nop | c false dl 0 | fail t 1 set 0";
  ]);
  ("send", [
    "ITEM reserved 0xa5 /8 x1 | rc 0 hs send | seq t 0 set 0";
    "RUN fsh r0 := (r1+1:r1) >> 8 [8,16) | c false dl 0 inf | seq t 0 set 0";
    "RUN fsh r0 := acc | (r3+1:r3) >> 0 [0,8) | c false dl 2 inf | seq t 0 set 0";
    "ITEM data r0 /16 | rc 0 | seq t 0 set 0";
    "ITEM data r4 /16 | rc 0 | jmp t 5 set 0";
    "RUN nop | c false dl 0 | done t 0 set 0";
  ]);
  ("receive", [
    "ITEM hunt 0xb /4 within 32 | rc 0 receive | seq t 4 set 0";
    "ITEM expect 0x1 /2 x1 | rc 0 | seq t 5 set 0";
    "ITEM data r2 /16 | rc 0 | jmp t 3 set 0";
    "RUN nop | c false dl 0 | done t 0 set 0";
    "RUN nop | c false dl 0 | fail t 4 set 0";
    "RUN nop | c false dl 0 | fail t 5 set 0";
  ]);
  ("counted", [
    "ITEM until header ch0 pin2 count r2/8 ok f0 | rc 0 | next t 2 set 0";
    "ITEM until ch0 false count zero/1 ok - | rc 0 receive | jmp t 2 set 0";
    "RUN nop | c false dl 0 | done t 0 set 0";
  ]);
  ("setup", [
    "IMM add r4 := r2 + 0x4 + 0 /16 | dl 0 | next t 0 set 0";
    "RUN add r0 := r2 + r3 + 0 /16 | c false dl 0 | next t 0 set 0";
    "ITEM data r0 /16 | rc 0 send | jmp t 3 set 0";
    "RUN nop | c false dl 0 | done t 0 set 0";
  ]);
  ("frame_test", [
    "ITEM reserved 0x1 /1 x1 | rc 0 hs send | seq t 0 set 0";
    "RUN nop | c ~f0 dl 0 inf | br t 3 set 0";
    "ITEM data r2 /16 | rc 0 | jmp t 4 set 0";
    "ITEM reserved 0x0 /1 x2 | rc 0 | seq t 0 set 0";
    "ITEM reserved 0x1 /1 x1 | rc 0 | jmp t 5 set 0";
    "RUN nop | c false dl 0 | done t 0 set 0";
  ]);
  ("call", [
    "RUN fop f0 := lutcc(f1, false, c) | c false dl 0 | call t 3 set 0";
    "RUN fop f0 := lutcc(f2, false, c) | c false dl 0 | call t 3 set 0";
    "RUN fop f0 := lutcc(f1, false, c) | c false dl 0 | done t 0 set 0";
    "RUN add r6 := r6 + r7 + 0 /16 | c false dl 1 | next t 0 set 0";
    "RUN logic r6 := lut6(r6, r8) /16 | c false dl 1 | next t 0 set 0";
    "RUN add r2 := r2 + r4 + 0 /16 | c false dl 0 | seq t 0 set 0";
    "RUN add r3 := r3 + r5 + cy /16 | c false dl 2 | next t 0 set 0";
    "RUN logic r6 := lut8(r6, r7) /16 | c false dl 1 | ret t 0 set 0";
  ]);
  ("call_entry", [
    "RUN add r6 := r6 + r7 + 0 /16 | c false dl 1 | call t 5 set 0";
    "RUN logic r6 := lut8(r6, r7) /16 | c false dl 1 | next t 0 set 0";
    "RUN fop f0 := lutcc(f1, false, c) | c false dl 0 | next t 0 set 0";
    "RUN add r6 := r6 + r7 + 0 /16 | c false dl 1 | call t 5 set 0";
    "RUN logic r6 := lut8(r6, r7) /16 | c false dl 1 | done t 0 set 0";
    "RUN logic r6 := lut6(r6, r8) /16 | c false dl 1 | next t 0 set 0";
    "RUN add r2 := r2 + r4 + 0 /16 | c false dl 0 | seq t 0 set 0";
    "RUN add r3 := r3 + r5 + cy /16 | c false dl 2 | ret t 0 set 0";
  ]);
  ("call_arm", [
    "RUN fop f0 := lutcc(f1, false, c) | c false dl 0 | next t 0 set 0";
    "RUN add r6 := r6 + r7 + 0 /16 | c false dl 1 | call t 8 set 0";
    "RUN logic r6 := lut8(r6, r7) /16 | c false dl 1 | next t 0 set 0";
    "RUN fop f0 := lutcc(f2, false, c) | c false dl 0 | next t 0 set 0";
    "RUN nop | c ~f0 dl 0 | br t 7 set 0";
    "RUN add r6 := r6 + r7 + 0 /16 | c false dl 1 | call t 8 set 0";
    "RUN logic r6 := lut8(r6, r7) /16 | c false dl 1 | done t 0 set 0";
    "RUN nop | c false dl 0 | done t 0 set 0";
    "RUN logic r6 := lut6(r6, r8) /16 | c false dl 1 | next t 0 set 0";
    "RUN add r2 := r2 + r4 + 0 /16 | c false dl 0 | seq t 0 set 0";
    "RUN add r3 := r3 + r5 + cy /16 | c false dl 2 | ret t 0 set 0";
  ]);
  ("call_join", [
    "RUN nop | c ~f0 dl 0 | br t 2 set 0";
    "RUN logic r6 := lutc(r7, zero) /16 | c false dl 0 | next t 0 set 0";
    "RUN logic r6 := lut6(r6, r8) /16 | c false dl 1 | next t 0 set 0";
    "RUN add r2 := r2 + r4 + 0 /16 | c false dl 0 | seq t 0 set 0";
    "RUN add r3 := r3 + r5 + cy /16 | c false dl 2 | next t 0 set 0";
    "RUN logic r6 := lut8(r6, r7) /16 | c false dl 1 | next t 0 set 0";
    "RUN fop f0 := lutcc(f1, false, c) | c false dl 0 | next t 0 set 0";
    "RUN nop | c ~f0 dl 0 | br t 14 set 0";
    "RUN nop | c ~f0 dl 0 | br t 10 set 0";
    "RUN logic r6 := lutc(r7, zero) /16 | c false dl 0 | next t 0 set 0";
    "RUN logic r6 := lut6(r6, r8) /16 | c false dl 1 | next t 0 set 0";
    "RUN add r2 := r2 + r4 + 0 /16 | c false dl 0 | seq t 0 set 0";
    "RUN add r3 := r3 + r5 + cy /16 | c false dl 2 | next t 0 set 0";
    "RUN logic r6 := lut8(r6, r7) /16 | c false dl 1 | done t 0 set 0";
    "RUN nop | c false dl 0 | done t 0 set 0";
  ]);
  ("call_rest", [
    "RUN add r6 := r6 + r7 + 0 /16 | c false dl 1 | call t 4 set 0";
    "RUN fop f0 := lutcc(f1, false, c) | c false dl 0 | next t 0 set 0";
    "RUN add r6 := r6 + r7 + 0 /16 | c false dl 1 | call t 4 set 0";
    "RUN fop f0 := lutcc(f2, false, c) | c false dl 0 | done t 0 set 0";
    "RUN logic r6 := lut6(r6, r8) /16 | c false dl 1 | next t 0 set 0";
    "RUN add r2 := r2 + r4 + 0 /16 | c false dl 0 | seq t 0 set 0";
    "RUN add r3 := r3 + r5 + cy /16 | c false dl 2 | next t 0 set 0";
    "RUN logic r6 := lut8(r6, r7) /16 | c false dl 1 | ret t 0 set 0";
  ]);
  ("data_msb", [
    "ITEM data r6 /236 | rc 0 send | seq t 0 set 0";
    "ITEM data r2 /64 | rc 0 | jmp t 2 set 0";
    "RUN nop | c false dl 0 | done t 0 set 0";
  ]);
  ("data_lsb", [
    "ITEM data r2 /240 | rc 0 send | seq t 0 set 0";
    "ITEM data r17 /60 | rc 0 | jmp t 2 set 0";
    "RUN nop | c false dl 0 | done t 0 set 0";
  ]);
]
