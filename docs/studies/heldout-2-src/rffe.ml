(* MIPI RFFE controller (RF Front-End Control Interface, v2.x command
   set; single master, no interrupts/multi-master handover).

   SCLK: ours, idles low. SDATA: push-pull with bus holders (no pull-up):
   the transmitter changes SDATA on SCLK rise, the receiver samples on SCLK
   fall. A sequence:
     SSC (SCLK low: SDATA 0 -> 1 -> 0, each about a clock period)
     Command frame: SA[3:0] C[7:0] P          (P: odd parity over the frame)
     [address frames A[7:0] P] [write data frames D[7:0] P]
     write: BPC (Bus Park Cycle: the driver drives 0 while SCLK is high
            and releases SDATA at SCLK fall; the bus holder keeps 0)
     read:  BPC (master), the slave's data frames D[7:0] P, BPC (slave)
   Commands (C[7:0]):
     Extended Register Write       0000 BC[3:0]   1 address frame, BC+1 data
     Extended Register Read        0010 BC[3:0]   1 address frame, BC+1 data
     Extended Register Write Long  00110 BC[2:0]  2 address frames
     Extended Register Read Long   00111 BC[2:0]  2 address frames
     Register Write                010 A[4:0]     1 data frame
     Register Read                 011 A[4:0]     1 data frame
     Register 0 Write              1 D[6:0]       no data frame
     (Masked Write 0001 1001: addr, mask, data frames; a write here)
   The host gives SA, the command byte, the number of address frames and
   data frames, and the direction; address and write bytes from a FIFO.

   Speed: full-speed SCLK up to 26 MHz (v1.x), 2.3 cycles a bit at 60 MHz:
   below the language's 2-cycle phases. Here SCLK has RFFE_LOW / RFFE_HIGH
   cycle phases (default 2 + 2 = 15 MHz); see results_rffe.md. *)
open Protodsl.Proto

type error = Bad_parity

let env n d = match Sys.getenv_opt n with Some s -> int_of_string s | None -> d
let lo = env "RFFE_LOW" 2 and hi = env "RFFE_HIGH" 2

let%pin sclk = output
let%pin sdata = inout

(* SPI mode 1: SCLK idles low; a bit is SCLK high (change at the rise)
   then low (sample at the fall). *)
let rffe = line ~tx:sdata ~rx:sdata (Timing.clocked ~sample:Fall ~idle:low sclk ~t_low:(cycles lo) ~t_high:(cycles hi))

let%param sa = bits 4
let%param cmd = bits 8
let%param n_addr = bits 2 (* 0, 1 or 2 address frames *)
let%param n_data = bits 5 (* data frames, 0..16 *)
let%param is_read = bits 1
let%from_host wbytes = bits 8 ~depth:18
let%to_host rbytes = bits 8 ~depth:16
let%var b = bits 8 and n = bits 5 and k = bits 2 and pok = bits 1 and perr = bits 1

let odd ?ok items = crc ?ok ~width:1 ~poly:1 ~xor_out:1 items
let period = cycles (lo + hi)

type st = Addr | Wdata | Park | Rdata | Done

let%transaction sequence =
  [ (* SSC *)
    drive sdata low;
    hold period;
    drive sdata high;
    hold period;
    drive sdata low;
    hold period;
    send rffe [ odd [ field sa; field cmd ] ];
    k := n_addr;
    n := n_data;
    perr := gnd;
    machine Addr (function
      | Addr ->
          [ branch (k ==:. 0) [ branch is_read [ goto Park ] ~else_:[ goto Wdata ] ];
            pop wbytes ~into:b;
            send rffe [ odd [ field b ] ];
            k := k -:. 1;
            goto Addr ]
      | Wdata ->
          [ branch (n ==:. 0) [ send rffe [ reserved gnd (* BPC *) ]; goto Done ];
            pop wbytes ~into:b;
            send rffe [ odd [ field b ] ];
            n := n -:. 1;
            goto Wdata ]
      | Park ->
          [ (* our BPC: 0 while SCLK is high; we release SDATA at the next
               rise (not at this fall, as RFFE has it), where the slave
               starts driving D7 *)
            send rffe [ reserved gnd ];
            goto Rdata ]
      | Rdata ->
          [ branch (n ==:. 0) [ receive rffe [ skip vdd (* the slave's BPC *) ]; goto Done ];
            receive rffe [ odd ~ok:pok [ field b ] ];
            push rbytes b;
            perr := perr |: ~:pok;
            n := n -:. 1;
            goto Rdata ]
      | Done -> [ branch perr [ fail Bad_parity ] ]) ]

let%process rffe_master = [ sequence ]
let%program rffe_board = chip [ place rffe_master [ sclk => uo 0; sdata => uio 0 ] ]
let programs = [ ("rffe", rffe_board) ]
