"""First-visit corrections at heights six to eight."""
from upper import *
from bound import sides, high

def first_change(k,steps=7,K=40,digits=10):
    m,n=M(k-1),M(k)
    words=order(k,K,max(steps,7),digits=digits)
    wt={w:p for w,p in words.items() if 0<len(w)<=steps}
    c=sum(wt.values())
    l,r=defaultdict(F),defaultdict(F)
    for t,q in ((D,-1),(A,F(m-1,2*m-1)),(B,F(m,2*m-1))):
        v,a,b=scatter(k,t,wt)
        c+=q*v
        add(l,a,q)
        add(r,b,q)
    vc=22+2*(k-5)
    err=(1-sum(wt.values())-words[''])*(1+4*n+(K-k)*vc)
    err+=F(2*(vc+4*n+1),2**(K-k))
    return c,clean(l),clean(r),err

def vgroup(s):
    # U63 with no reserved side and score sum > 9.
    out=[]
    def rank(st):
        if st.startswith(('DDDd','ADDd','BDDd')):return -1
        j=rating(st)
        return j if 0<=j<=9 else 10
    for t,l,r,p in S[s]:
        if t!=U:continue
        for a,(pa,sa) in split(l,rank).items():
            if a==-1:continue
            d=split(r,lambda st: rank(st)>9-a)
            if True in d:
                pb,sb=d[True]
                out.append((p*pa*pb,node(5,U,sa,sb)))
    return sum(p for p,t in out),mixture(5,out)

def left(st):
    if st[0]!='U':return 2
    return 0 if st[1]==st[8]=='U' else 1

def right(st):
    if st.startswith('DDDu'):return 0
    if st.startswith('DDDd'):return 1
    return 2

def classes(s,sel):
    out=defaultdict(list)
    @cache
    def by(a):
        if sel==right:
            _,a=high(a,True)
        return split(a,sel)
    for t,l,r,p in S[s]:
        assert t==U
        for a,b,q in sides(t,l,r):
            for z,(pa,sa) in by(a).items():
                if z<=1:
                    out[z].append((p*q*pa,node(5,D,sa,b)))
    return [(sum(p for p,t in out[z]),mixture(5,out[z]))for z in (0,1)]

def delta127(steps=7,limit=F(1,10**9),K=40,digits=10):
    _,s=initial(5)
    v,g=vgroup(s)
    (x,a),_,_=top5(s)
    (z,m),(t,h)=group5(s)
    assert v==t-x-z
    _,low=visit(g,'L')
    _,hi=visit(g,'H')
    assert all(tag==D for tag,u,w,p in S[hi])
    assert [(u,w,p*63) for tag,u,w,p in S[low] if tag==D]==[(u,w,p) for tag,u,w,p in S[hi]]
    print('v',rounded(v),len(S[g]),flush=True)
    c,l,r,e=first_change(6,steps,K,digits)
    print('first change',rounded(c),rounded(e,True),flush=True)
    def groups(sel,w):
        out=[]
        for p,a in classes(g,sel):
            cost,err=price(w,a,limit)
            print(sel.__name__,rounded(p),rounded(cost),rounded(err,True),flush=True)
            out.append((p,cost,err))
        return out
    L,R=groups(left,l),groups(right,r)
    val=err=0
    for i,(p,x,u) in enumerate(L):
        for j,(q,y,z) in enumerate(R):
            if i<=j:
                val+=p*q*(c+x+y)
                err+=p*q*(e+u+z)
    mass=v*F(126,127)*F(1,63)*F(1,2)/128
    return (val-err)*mass,(val+err)*mass

def extend(k,g,v,steps=7,limit=F(1,10**9),K=40,digits=10):
    c,l,r,e=first_change(k,steps,K,digits)
    print('first visit',M(k),rounded(c),rounded(e,True),flush=True)
    desc=defaultdict(F)
    for law,hr in [(l,''),(r,'H')]:
        cost,a,b=scatter(k-1,D,law)
        c+=cost
        for ch,w in [(hr,a),('',b)]:
            add(desc,w,1,ch)
    for j in range(k-2,4,-1):
        group=defaultdict(F)
        m=M(j)
        # A marginal of W_(j+1) is half W_j and half W_j
        # with an L input conditioned on the absence of a D output.
        add(group,desc,F(1,2))
        add(group,desc,F(m,2*(m-1)),'L')
        add(group,desc,F(-1,2*(m-1)),'H')
        desc=clean(group)
        if j>5:
            cost,a,b=scatter(j,U,desc)
            c+=cost
            desc=defaultdict(F)
            add(desc,a)
            add(desc,b)
    p,err=price(clean(desc),g,limit)
    c+=p
    e+=err
    print('conditional',rounded(c),rounded(e,True),flush=True)
    mass=v
    for j in range(6,k):
        mass*=F(M(j)-1,M(j))*F(M(j-1)-1,M(j-1))
    mass*=F(M(k)-1,M(k))*F(1,M(k-1))*F(1,2)/(2<<k)
    return (c-e)*mass,(c+e)*mass


if __name__=='__main__':
    assert __debug__
    lo,hi=delta127()
    assert lo<hi<0
    print('delta',127,rounded(lo),rounded(hi,True),flush=True)
    _,s=initial(5)
    v,g=vgroup(s)
    for k in (7,8):
        l,r=extend(k,g,v)
        assert l<r<0
        print('delta',M(k),rounded(l),rounded(r,True),flush=True)
        lo+=l
        hi+=r
    print('delta',rounded(lo),rounded(hi,True))
