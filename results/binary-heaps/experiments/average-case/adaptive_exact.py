"""Optional one-step rerouting at the first visit to certain ordinary U63 blocks."""
from bound import *

def candidates(s):
    out=[]
    @cache
    def left(s):
        pairs=[]
        for t,x,y,p in S[s]:
            if t not in (U,D):continue
            for a,b,w in sides(t,x,y):
                def keep(st):
                    return rating('U'+st+'UUuuUuu') in range(8)
                r=split(a,keep)
                if True in r:
                    z,aa=r[True]
                    pairs.append((p*w*z,node(4,D,aa,b)))
        if pairs:
            return sum(p for p,t in pairs),mixture(4,pairs)
    @cache
    def right(s):
        return split(s,lambda st:st.startswith(('DDDd','ADDd','BDDd'))).get(True)
    for t,x,y,p in S[s]:
        if t!=U:continue
        for a,b,q in sides(t,x,y):
            u=right(b)
            if u:
                pa,sa=left(a)
                pb,sb=u
                out.append((p*q*pa*pb,sa,sb))
    return out

def delta_first(k=40,l=7,digits=10):
    _,s=initial(5)
    pairs=candidates(s)
    mass=sum(p for p,x,y in pairs)
    print('mass',rounded(mass),len(pairs),flush=True)
    base=mixture(5,[(p,node(5,D,x,y))for p,x,y in pairs])
    alt=mixture(5,[(p*F(30,61),node(5,A,x,y))for p,x,y in pairs]+[(p*F(31,61),node(5,B,y,x))for p,x,y in pairs])
    assert finish(base)==finish(alt)
    ws=order(5,k,l,digits)
    print('words',len(ws),flush=True)
    stack={'':(0,base,alt)}
    change=0;covered=ws['']
    for w in sorted(ws,key=len):
        if not w:continue
        d,a,b=stack[w[:-1]]
        v,x=visit(a,w[-1])
        u,y=visit(b,w[-1])
        stack[w]=d+u-v,x,y
        change+=ws[w]*(1+d+u-v+finish(y)-finish(x))
        covered+=ws[w]
    err=(1-covered)*(1+(k-5)*22+4*M(5))+F(2*(1+22+4*M(5)),2**(k-5))
    return (change-err)*mass/64,(change+err)*mass/64

if __name__=='__main__':
    lo,hi=delta_first()
    print('delta',rounded(lo),rounded(hi,True))
