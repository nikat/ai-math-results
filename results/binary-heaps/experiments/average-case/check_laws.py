"""Verify the partitions, special states and shortcut cost by direct enumeration."""
from fractions import Fraction as F
from collections import Counter
from itertools import combinations
import bound as b
import builder as h
import sys

def verify_directions():
    _,mix=b.initial4()
    tested=0
    for w in b.flat(mix):
        t,x,y,_=b.S[w][0]
        if t!=b.D:continue
        for delay in (False,True):
            c,s=b.side_high(w,delay)
            v,z=b.high(x,delay)
            assert c==v
            assert b.flat(s)==b.flat(b.node(4,b.D,z,y))
            c,s=b.side_low(w,delay)
            v,r,o,g=b.low(x,delay)
            expected={}
            if o:expected[b.U,o,y]=r
            if g:expected[b.Q,g,y]=1-r
            assert c==v
            assert b.flat(s)==b.flat(b.iid(4,expected))
            tested+=2
    print("Known-direction checks",tested)

def early_gain():
    # Conditional on t>u, x is top with probability 1/30. Otherwise
    # its order among the remaining 13 keys of T is uniform.
    win=0
    for j in range(14):
        for g in combinations([x for x in range(14) if x!=j],6):
            win+=max(g)<j<13
    from math import comb
    gain=F(29,30)*F(win,14*comb(13,6))-F(1,30)
    assert gain==F(1,28) and gain*F(14,29)==F(1,58)
    print("Early gain given a win",gain)

def verify_pairing():
    from random import Random
    rng=Random(31258)
    # Capture the actual grouping function and compare every selected
    # class to its predicted pair count, including unbalanced inventories.
    tests=Counter()
    def tracer(frame,event,arg):
        if event!='call' or frame.f_code.co_name!='pair_layer':
            return
        d=frame.f_locals
        num=Counter(d['category'](j,d['k']) for j in range(d['l'],d['r']))
        tests[d['k']+1]+=min(num[0],num[1])
    stats=Counter()
    old=sys.getprofile()
    try:
        sys.setprofile(tracer)
        for n in [127,1023,4095,10000,32767,65535,131071,262143]:
            h.build_heap(rng.sample(range(n),n),stats)
    finally:
        sys.setprofile(old)
    for k in range(5,h.B+1):
        assert tests[k]==sum(stats['route',k,a] for a in [2,h.A_MARK,h.B_MARK])>0
    print("Matched inventories",tests)

if __name__=='__main__':
    assert __debug__
    early_gain()
    verify_directions()
    verify_pairing()
