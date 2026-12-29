"""Partial decision procedure for bounded XOR clocks. Standard library only."""
from itertools import product
from collections import Counter

def horizon(P, n=3):
    # Generators h_i act on low-bit-first inputs.
    def act(w, x):
        out=0
        for i in range(n):
            k=(x>>i)&1
            out |= (k^(len(w)&1))<<i
            w=''.join(P[c] for c in w[k::2])
        return out
    X=tuple(range(1<<n))
    G=[tuple(act(w,x) for x in X) for w in P.values()]
    paths={X:''}
    Q=[X]
    for t in Q:
        for k,g in zip(P,G):
            v=tuple(g[x] for x in t)
            if v not in paths:
                paths[v]=paths[t]+k
                Q.append(v)
    return [paths.get(tuple(x^b for x in X)) for b in (1,2)]

def pads(w):
    for bits in product(['','E'],repeat=len(w)+1):
        yield bits[0]+''.join(i+j for i,j in zip(w,bits[1:]))

from itertools import combinations
import json
import sys

def det(M):
    if not M:return 1
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in M[1:]]) for i,x in enumerate(M[0]))

def reduce_table(P):
    """Remove every letter with an expectation obstruction to boundedness."""
    reach={k:set(v)|{k} for k,v in P.items()}
    for k in P:
        for a in P:
            if k in reach[a]:reach[a]|=reach[k]
    parts={frozenset(x for x in reach[a] if a in reach[x])for a in P}
    crit=set()
    bad=set()
    for C in parts:
        def minor(I):
            return det([[2*int(x==y)-P[x].count(y) for y in I]for x in I])
        if any(minor(I)<=0 for n in range(1,len(C))for I in combinations(C,n)) or minor(C)<0:
            bad.update(C)
        elif minor(C)==0:crit.update(C)
    for a in crit:
        if any(a not in reach[b] for b in reach[a]&crit):bad.add(a)
    R={a:w for a,w in P.items() if reach[a].isdisjoint(bad)}
    return R,not bool(crit & set(R))

def obstruction(P):
    """True rules out every nonzero mask."""
    n=len(P)
    V={0}
    def mul(x):
        return sum((sum((x>>j)&1 for j,k in enumerate(P) for _ in range(w.count(k)))%2)<<i for i,w in enumerate(P.values()))
    x=(1<<n)-1
    for _ in P:
        x=mul(x)
        V|={v^x for v in V}
    return (1<<n)-1 in V

def classify(P):
    """Return I--VII or '?' (unresolved). Keys must be single characters."""
    if not isinstance(P,dict) or len(P)>3 or any(not isinstance(k,str) or len(k)!=1 or not isinstance(w,str) or set(w)-P.keys() for k,w in P.items()):
        raise ValueError("expected a closed table on at most three single-character keys")
    P,sub=reduce_table(P)
    if not P or obstruction(P):return 'I'
    if all(len(w)%2==0 for w in P.values()):
        # All descendants of a letter after one sweep have even length.
        # In a critical component some parity could still cause unbounded growth.
        if sub or '' in P.values() or any(all(len(P[a])==2 for a in C) and
                all(set(P[a])<=set(C) for a in C)
                for m in range(1,len(P)+1) for C in combinations(P,m)):
            return 'II'
    if sub:
        if '' not in P.values():return 'I'
        e=next(k for k in P if not P[k])
        live=[k for k in P if k!=e]
        if len(live)<2:
            if not live:return 'II'
            a=live[0]
            return 'III' if a not in P[a] and len(P[a])%2 else 'II'
        a,b=live
        if a in P[b] and b in P[a]:
            if P[a].count(a) or P[b].count(b) or P[a].count(b)*P[b].count(a)!=2:
                return 'II'
            if P[a].count(b)==2:a,b=b,a
            # Each run of erasers can be reduced modulo two.
            def norm(w):
                r=''
                for k in w:
                    if k==e and r.endswith(e):r=r[:-1]
                    else:r+=k
                return r
            D={k:norm(w) for k,w in P.items()}
            u,v=horizon(D)
            return 'II' if not u else ('V' if v else 'III')
        if a in P[b]:a,b=b,a
        if b in P[b]:
            if a in P[a]:return 'II'
            if len(P[b])%2 and b in P[a]:return 'II'
            return 'III' if len(P[a])%2 else 'II'
        if a in P[a]:return 'III' if len(P[b])%2 else 'II'
        if not len(P[b])%2:return 'III' if len(P[a])%2 else 'II'
        return 'V' if any(P[a][j::2].count(b)%2 for j in range(2)) else 'III'
    if len(P)==1:return 'II'
    if len(P)==2:
        a,b=P
        if not len(P[a])%2:a,b=b,a
        if P[b]==b*2:
            return 'III' if a not in P[a] else 'II'
        if P[b]==a*4 and P[a]==b:return 'III'
        # With an eraser and a critical letter there are exactly two
        # copies of the critical letter. Same stripe with odd length doubles once
        # and the pair is stable.
        if not P[b] and P[a].count(a)==2:
            return 'IV' if P[a][::2].count(a)==1 else 'III'
        return 'I'
    return '?'
