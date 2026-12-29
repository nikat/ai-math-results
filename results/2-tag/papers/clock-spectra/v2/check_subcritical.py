"""Certificates for the coupled subcritical pair."""
from itertools import product
from collections import Counter
from recognizer import pads,horizon
from sandwich import witness
if not __debug__:raise RuntimeError('run without -O')
counts=Counter()
for x,y in product(pads('B'),pads('AA')):
    P=dict(A=x,B=y,E='')
    u,v=horizon(P)
    counts['II' if not u else 'V' if v else 'III']+=1
    if u:
        for w,t in [(u,2),(v,4)]:
            if w:assert witness(P,''.join(a+a for a in w),2000)==t
assert counts==dict(II=24,III=4,V=4)
print(counts)
