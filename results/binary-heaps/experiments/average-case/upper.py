"""Decompose a change of policy into the two marginal child visit laws."""
from bound import (U,D,A,B,M,F,cache,defaultdict,S,initial,top5,oriented,
                   mixture,node,split,rating,visit,finish,order,rounded)

REV=5  # known maximum on side 1

@cache
def transitions(k,t,ch):
    n,m=M(k),M(k-1)
    if t in (U,D,REV):
        h=1 if ch=='H' else F(1,n)
        def branches(i,w):
            if h<1:
                yield w*(1-h),U,i,'L',int(t==U)
            yield w*h,(D,REV)[i],i,'H',1+int(t==U)
        if t==U:
            return tuple(branches(0,F(1,2)))+tuple(branches(1,F(1,2)))
        return tuple(branches(int(t==REV),1))
    assert t in (A,B)
    i=int(t==B)
    if ch=='H':
        return ((1,t,i,'H',1+i),)
    p=F(n-2,n)
    low=p*(1-F(i,m))
    return ((low*F(m,m-1),D,i,'L',0),
            (-low*F(1,m-1),D,i,'H',0),
            (p-low,D,i,'H',0),
            (1-p,t,i,'H',F(1,2)+i))

@cache
def marginal(k,t,word,side):
    if not word:
        return 0,{'':1}
    c=0
    out=defaultdict(F)
    for p,z,i,a,b in transitions(k,t,word[0]):
        if not p:continue
        x,d=marginal(k,z,word[1:],side)
        c+=p*(x+b)
        for u,r in d.items():
            out[(a if i==side else '')+u]+=p*r
    assert sum(out.values())==1
    return c,dict(out)

def scatter(k,t,weights):
    outs=[defaultdict(F),defaultdict(F)]
    c=0
    for word,p in weights.items():
        for j in (0,1):
            v,d=marginal(k,t,word,j)
            if j==0:c+=p*v
            for u,r in d.items():
                outs[j][u]+=p*r
    return c,*outs

def add(out,d,p=1,prefix=''):
    for u,r in d.items():
        out[prefix+u]+=p*r

def clean(d):
    assert sum(d.values())==0
    return {w:p for w,p in d.items() if p}

def change(k,steps,K=40,digits=10):
    m=M(k-1)
    n=M(k)
    wt={'L'+w:p for w,p in order(k,K,max(steps,7),digits=digits).items() if len(w)<=steps}
    c=sum(wt.values())
    l,r=defaultdict(F),defaultdict(F)
    for t,q in ((D,-1),(A,F(m-1,2*m-1)),(B,F(m,2*m-1))):
        v,a,b=scatter(k,t,wt)
        c+=q*v
        add(l,a,q)
        add(r,b,q)
    visit_cost=22+2*(k-5)
    err=(1-sum(wt.values()))*(1+4*n+(1+K-k)*visit_cost)
    err+=F(2*(visit_cost+4*n),2**(K-k))
    return c,clean(l),clean(r),err

def descend(k,law,is_left,filtered=False):
    const=0
    for j in range(k,5,-1):
        v,a,b=scatter(j,D if j==k else U,law)
        const+=v
        below=defaultdict(F)
        if j!=k or is_left:
            for g in (a,b):
                add(below,g,F(1,2))
                if filtered and not is_left and j==6:
                    assert k==7
                    add(below,g,F(63,124),'L')
                    add(below,g,F(-1,124),'H')
                else:
                    add(below,g,F(1,2),'L')
        else:
            add(below,a,1,'H')
            add(below,b)
        law=clean(below)
    return const,law

def group5(s):
    by=[[],[]]
    def ok(st):
        return not st.startswith(('DDDd','ADDd','BDDd'))
    for t,l,r,p in S[s]:
        if t!=U:continue
        if True in (ls:=split(l,ok)) and True in (rs:=split(r,ok)):
            pa,sa=ls[True]
            pb,sb=rs[True]
            by[1].append((p*pa*pb,node(5,U,sa,sb)))
        for a,(pa,sa) in split(l,lambda st: rating(st) if 0<=rating(st)<=9 else 10).items():
            if a>9:continue
            for yes,(pb,sb) in split(r,lambda st: rating(st)==9-a).items():
                if yes:by[0].append((p*pa*pb,node(5,U,sa,sb)))
    return [(sum(p for p,t in v),mixture(5,v))for v in by]

@cache
def after(s,w):
    if not w:return 0,s
    c,i=after(s,w[:-1])
    v,j=visit(i,w[-1])
    return c+v,j

def price(d,s,limit):
    v=err=0
    prefix=defaultdict(F)
    for w,p in d.items():
        for j in range(1,len(w)+1):
            prefix[w[:j]]+=p
    for w,p in sorted(prefix.items(),key=lambda x:-abs(x[1])):
        if not p:continue
        if abs(p)<limit:
            err+=(22+4*63)*abs(p)
            continue
        c,t=after(s,w)
        a,i=after(s,w[:-1])
        v+=p*(c-a+finish(t)-finish(i))
    return v,err

def read_interval(name):
    from pathlib import Path
    label,l,r=Path(__file__).with_name(name+'.log').read_text().splitlines()[-1].split()
    assert label in ('delta','rho')
    return F(l),F(r)

def compute(steps=7,limit=F(1,10**8),filtered=True,*,K=40,digits=10,components=False):
    _,s=initial(5)
    (x,a),(y,b),_=top5(s)
    (z,m),(t,h)=group5(s)
    u=x-y+z
    v=t-x-z
    q7=v/127
    q8=v*126/127/255*(F(62,63) if filtered else 1)
    l7=u*126/127
    l8=(l7-q7)*254/255
    assert x>y>0 and l7>q7>0 and l8>q8>0
    print('63 cohorts',u,v)
    print('available 255',rounded(l7),rounded(q7))
    print('available 511',rounded(l8),rounded(q8))
    lo,hi=read_interval('bound')
    lower=upper=0
    for k in (6,7,8):
        c,l,r,e=change(k,steps,K,digits)
        if k==6:
            q=y
            groups=[(l,oriented(a),1),(r,b,1)]
        else:
            j,l=descend(k-1,l,True)
            f,r=descend(k-1,r,False,filtered)
            c+=j+f
            # Left is the unused part of the score <=8 pool plus score 9.
            # Right is the nonreserved U pool less both score classes.
            groups=[(l,a,(x-y)/u),(l,m,z/u),(r,h,t/v),(r,a,-x/v),(r,m,-z/v)]
            q=q7 if k==7 else q8
        for d,g,p in groups:
            val,miss=price(d,g,limit)
            c+=p*val
            e+=abs(p)*miss
        dl,dh=(c-e)*q/(2<<k),(c+e)*q/(2<<k)
        print('conditional',M(k),rounded(c-e),rounded(c+e,True))
        print('change',M(k),rounded(dl),rounded(dh,True),flush=True)
        assert dl<dh<0
        lower+=dl
        upper+=dh
        if k==6:
            # Check against the earlier direct calculation. Keep its endpoints.
            l0,h0=read_interval('base')
            assert lo<=l0+dl and h0+dh<=hi
            continue
        if components:continue
        lo+=dl
        hi+=dh
        print('through',M(k),rounded(lo),rounded(hi,True))
    if components:
        return lower,upper
    assert hi<F('1.519')
    a,b=read_interval('adaptive')
    lo+=a
    hi+=b
    if filtered:
        print('with first 63',rounded(lo),rounded(hi,True))
        a,b=read_interval('first')
        lo+=a
        hi+=b
        assert hi<F('1.518977')
    print('rho',rounded(lo),rounded(hi,True))
    assert lo<hi<F('1.518990')

if __name__=='__main__':
    assert __debug__
    import sys
    assert sys.argv[1:] in ([],['--control'])
    compute(filtered=not sys.argv[1:])
