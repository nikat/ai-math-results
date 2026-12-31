"""Sound lower and upper bounds for the unresolved three-letter cases."""
import json
import sys
from itertools import product
from recognizer import classify, reduce_table

def basis(*seeds):
    vals={0}
    for v in seeds:
        vals |= {x^v for x in vals}
    return frozenset(vals)

# Low bit first. First five bits distinguish all sixteen streams.
classes={'I':basis(), 'II':basis(1), 'III':basis(1,2), 'IV':basis(1,31),
         'V':basis(1,2,4),'VI':basis(1,2,28),'VII':basis(1,10,21)}

def shift(v):
    if v&8 and v&16: return (v>>1)|16
    if v in classes['VII']: return (v>>1)|((v&8)<<1)
    return v>>1

def compose(f,g):
    return tuple(g[i] for i in f)

def group_images(P,depth,cap):
    # Prefix actions of productions, with recursive construction so lengths
    # of expanded words never enter the permutation calculation.
    h={k:(0,) for k in P}
    for t in range(1,depth+1):
        letters={k:tuple((1+2*h[k][x//2]) if not x%2 else x-1 for x in range(1<<t)) for k in P}
        unit=tuple(range(1<<t))
        h={}
        for k,w in P.items():
            f=unit
            for c in w:f=compose(f,letters[c])
            h[k]=f
    Q=[unit];seen={unit}
    for f in Q:
        for g in h.values():
            z=compose(f,g)
            if z not in seen:
                if len(Q)>=cap:return None
                Q.append(z);seen.add(z)
    return {f[0] for f in seen if all(f[x]==x^f[0] for x in unit)}

def window(v,n):
    x=0
    for i in range(n):
        x|=(v&1)<<i
        v=shift(v)
    return x

def possible(P,depth,cap):
    allowed=set().union(*classes.values())
    for n in range(1,depth+1):
        H=group_images(P,n,cap)
        if H is None:break
        for v in list(allowed):
            u=shift(v)
            for _ in range(5):
                if window(u,n) not in H:
                    allowed.discard(v)
                    break
                u=shift(u)
    return [k for k,V in classes.items() if V<=allowed]

def witness(P,w,cap):
    # First five outputs on zero input determine a putative mask.
    z=w;v=0
    for j in range(5):
        if len(z)>cap:return None
        v|=(len(z)&1)<<j
        z=''.join(P[c]for c in z[::2])
    Q=[(w,v)];seen=set(Q)
    for z,u in Q:
        if len(z)>cap or len(seen)>cap or len(z)%2!=u%2:return None
        for i in (0,1):
            a=(''.join(P[c]for c in z[i::2]),shift(u))
            if a not in seen:
                seen.add(a)
                Q.append(a)
    return v

def solve(table,depth=4,length=6,cap=256,group_cap=40000):
    answer=classify(table)
    if answer!='?':return [answer],{}
    P,_=reduce_table(table)
    # Sink letter c acts by root flip. Letter a is a binary decrement.
    for a,b,c in product(P,repeat=3):
        if len({a,b,c})==3 and P[a]==a and P[c]==c+c and P[b] in (a+c,c+a):
            return ['II'],{'10000':c}
    cand=possible(P,depth,group_cap)
    words={}
    for n in range(1,length+1):
        if len(cand)==1:break
        for letters in product(P,repeat=n):
            v=witness(P,''.join(letters),cap)
            if v is None or v in words:continue
            words[v]=''.join(letters)
            cand=[k for k in cand if v in classes[k]]
            if not cand:raise AssertionError((P,words))
            if len(cand)==1:break
    return cand,{format(v,'05b')[::-1]:w for v,w in words.items()}

if __name__=='__main__':
    for P in ([json.loads(sys.argv[1])] if len(sys.argv)>1 else
             [dict(A='BBC',B='AA',C=''),dict(A='AAC',B='C',C=''),
              dict(A='B',B='ACA',C='BC'),dict(A='B',B='ACA',C='BB')]):
        print(P,solve(P))
