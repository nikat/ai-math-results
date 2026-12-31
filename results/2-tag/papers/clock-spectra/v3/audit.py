from recognizer import *
from collections import Counter
def probe(P,limit):
    Q=[''];masks=set()
    for w in Q:
        if len(w)<limit:Q.extend(w+x for x in P)
        z={w};m='';seen=set()
        while len(z)<=40 and max(map(len,z))<=40 and len(m)<30:
            p={len(v)%2 for v in z}
            if len(p)>1:break
            key=frozenset(z)
            if key in seen and len(m)>=6:
                masks.add(m[:6]);break
            seen.add(key)
            m+=str(p.pop())
            z={''.join(P[c] for c in v[i::2]) for v in z for i in [0,1]}
    return masks
def expected(k):
    gens={'I':[],'II':['100000'],'III':['100000','010000'],'IV':['100000','111111'],'V':['100000','010000','001000']}
    s={0}
    for g in gens[k]:s|={x^int(g,2) for x in s}
    return {format(x,'06b') for x in s}
def main():
    C=Counter()
    for A,n in [('AB',4),('ABE',3)]:
        W=[''.join(s) for l in range(n+1) for s in product(A,repeat=l)]
        for x,y in product(W,repeat=2):
            P=dict(A=x,B=y)
            if len(A)==3:P['E']=''
            k=classify(P)
            C[A,k]+=1
            if k=='?':continue
            m=probe(P,3)
            if not m<=expected(k):
                print('counterexample',P,k,m,flush=True);return
    print(C)
if __name__=='__main__':main()
