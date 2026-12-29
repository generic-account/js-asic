#!/usr/bin/env python3
# mkw.py CHAR|gN ... -- an 8E1 waveform at p = 16 for repro.exe (pin 0 edges, pin:cycle:level):
# CHAR = byte,parity(ok|x),stopbit ; gN = N idle cycles. The first start is at cycle 10.
import sys
# chars: list of (byte, parity_ok, stop) with gaps; p=16; start at 10
p=16; t=10; ev=[]; lvl=1
def put(v):
    global lvl, t
    if v!=lvl: ev.append(f"0:{t}:{int(v)}"); lvl=v
    t+=p
args=sys.argv[1:]
for a in args:
    if a.startswith('g'):
        n=int(a[1:])
        if lvl!=1: ev.append(f"0:{t}:1"); lvl=1
        t+=n; continue
    b,par,stop=a.split(',')
    b=int(b,0); bits=[(b>>i)&1 for i in range(8)]
    pr=sum(bits)%2
    if par=='x': pr^=1
    put(0)
    for x in bits: put(x)
    put(pr); put(int(stop))
print(' '.join(ev))
