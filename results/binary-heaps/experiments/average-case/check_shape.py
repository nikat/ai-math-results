"""Exact identities used for the correction term. These are checks, not a proof."""
from collections import Counter
from itertools import permutations
from fractions import Fraction as F
import builder, sys
from math import factorial

# Recover the local routines of the reference builder, including its direction array.
def routines():
    result={}
    def profiler(frame,event,arg):
        if frame.f_code is builder.build_heap.__code__ and event == 'return':
            result.update(frame.f_locals)
    old=sys.getprofile()
    try:
        sys.setprofile(profiler)
        builder.build_heap(list(range(7)))
    finally:
        sys.setprofile(old)
    return result

def test7():
    f=routines()
    a=f['a']
    mark=f['mark']
    dist=Counter()
    for w in permutations(range(7)):
        a[:]=w
        mark[:]=bytes(len(mark))
        f['merge'](2,1)
        f['merge'](3,1)
        f['merge'](1,2)
        dist[f['kind7'](1)]+=1
        assert all(a[(i-1)//2]>a[i] for i in range(1,len(a)))
    assert [dist[i] for i in range(5)] == [factorial(7)*t//21 for t in (2,1,8,8,2)]
    print("Seven-key types",sorted(dist.items()))

def shape(n):
    H=n.bit_length()-1
    B=builder.B
    lo=(n>>(B+1))+1
    hi=(n+1)>>B
    m=max(0,hi-lo)
    if m:
        assert 2*m.bit_length() <= m << (B-2)
    sum_h=0
    u_total=F()
    for h in range(H+1):
        q=1<<h
        start=n//(2*q)+1
        end=n//q
        u=F((n+1)%q,q)
        count=max(0,end-start+1)
        sum_h += h*count
        # Only the rightmost vertex can be partial.
        if count:
            last_size=(q-1)+min(q,n+1-end*q)
            assert F(last_size+1-q,q)==(u or 1)
            if count>1:
                assert end*q <= n+1
        else:
            assert not u
        if h==B:
            assert m==count-int(u>0)
        if h:
            u_total += u - F(1,q) + (u==0)
    assert sum_h==n-n.bit_count()
    assert u_total + F(n,1<<H) == n.bit_count()

assert __debug__
test7()
for n in [*range(1,4097), *(2**h+x for h in range(13,91) for x in [-2,-1,0,1,2,321,2**(h-1)])]:
    shape(n)
print("Shape, digit sum and cutoff identities passed.")
