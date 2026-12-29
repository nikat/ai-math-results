"""Upper certificate. Uses integer arithmetic and fractions only. Run without -O."""
from fractions import Fraction as F
from collections import defaultdict
from functools import cache

U, D, Q, A, B = range(5)

def M(k):
    return (2 << k) - 1
S = [None]
height = [0]
memo = {}

def iid(k, a):
    """Intern a probability distribution given as a mixture of independent child laws."""
    w = tuple(sorted(((t, x, y, p) for (t, x, y), p in a.items() if p)))
    i = memo.get(w)
    if i is None:
        assert sum((p for t, x, y, p in w)) == 1 and all((p > 0 for t, x, y, p in w))
        i = len(S)
        memo[w] = i
        S.append(w)
        height.append(k)
    return i

def node(k, t, x=0, y=0):
    return iid(k, {(t, x, y): 1})

def sides(t, x, y):
    """Choose the larger child. D stores it on the first side."""
    if t == D or x == y:
        yield (x, y, 1)
    else:
        yield (x, y, F(1, 2))
        yield (y, x, F(1, 2))

@cache
def high(s, delay):
    """Expected cost and output law when the incoming key exceeds the old maximum."""
    k = height[s]
    c = 0
    r = defaultdict(int)
    if k == 1:
        return (2, s) if delay else (2 + sum((p for t, x, y, p in S[s] if t == U)), node(1, D))
    for t, x, y, p in S[s]:
        if t in (A, B):
            # Formal state r > s > max(x, y). In A, x wins. In B, y wins.
            # The open group x has 14 or 30 keys. B also needs the maximum of y.
            assert k >= 3
            v, z = side_high(x, delay)
            c += p * (v + 2 + (t == B))
            r[t, z, y] += p
        elif t == Q:
            v, z = high(x, k >= 4)
            c += p * (v + 1)
            r[Q, z, y] += p
        else:
            for a, b, w in sides(t, x, y):
                v, z = high(a, delay)
                c += p * w * (v + 1 + (t == U))
                r[D, z, b] += p * w
    return (c, iid(k, r))

@cache
def low(s, delay):
    """Expected cost, regular probability, conditional regular and pending output laws."""
    k = height[s]
    c = 0
    r = defaultdict(int)
    g = defaultdict(int)
    for t, x, y, p in S[s]:
        if k == 1:
            if delay and t == U:
                c += p * F(3, 2)
                g[D, 0, 0] += p
            else:
                c += p * (F(4, 3) + (t == U))
                r[D, 0, 0] += p * F(1, 3)
                r[U, 0, 0] += p * F(2, 3)
        elif t in (A, B):
            assert k >= 3
            cl, sl = side_low(x, delay)
            ch, sh = side_high(x, delay)
            # Incoming key is below the open group maximum, between p and q (only B),
            # or above both. The last branch keeps the guard order.
            pl = F(M(k)-2,M(k)) * (1 if t == A else F(M(k-1)-1,M(k-1)))
            pm = F(M(k)-2,M(k)) - pl
            ph = F(2,M(k))
            c += p * (pl*cl + pm*(ch+1) + ph*(ch+F(3,2)+(t == B)))
            if t == A:
                r[D, sl, y] += p * pl
            else:
                r[D, y, sl] += p * pl
                r[D, y, sh] += p * pm
            r[t, sh, y] += p * ph
        elif t == Q:
            v, z = fill(x, k >= 4)
            c += p * (v + 1 + F(1, M(k) - 1))
            g[D, z, y] += p * F(1, 2)
            g[D, y, z] += p * F(1, 2)
        else:
            u = F(1, M(k))
            for a, b, w in sides(t, x, y):
                v, z = high(a, delay)
                if k==6:
                    # Resolve a pending output locally at height five.
                    d,e=visit(a,'L')
                    reg,f=1,0
                else:
                    d, reg, e, f = low(a, delay)
                c += p * w * ((t == U) + u * (v + 1) + (1 - u) * d)
                r[D, z, b] += p * w * u
                if e:
                    r[U, min(e, b), max(e, b)] += p * w * (1 - u) * reg
                if f:
                    r[Q, f, b] += p * w * (1 - u) * (1 - reg)

    def norm(law):
        m = sum(law.values())
        if not m:
            return 0
        return iid(k, {key: F(w, m) for key, w in law.items()})
    return (c, sum(r.values()), norm(r), norm(g))

@cache
def fill(s, delay):
    """Filling a vacant root omits the last comparison with that root."""
    v, p, x, y = low(s, delay)
    assert not y
    return (v - F(1, M(height[s])), x)

@cache
def finish(s):
    if not s:
        return 0
    k = height[s]
    c = 0
    for t, x, y, p in S[s]:
        v = 0
        if t == Q:
            v, x = fill(x, k >= 4)
        c += p * (v + finish(x) + finish(y))
    return c

@cache
def visit(s, ch):
    """One visit at the cutoff, resolving an outgoing G immediately."""
    k = height[s]
    if ch == 'H':
        return high(s, True)
    c, p, x, y = low(s, True)
    if not y:
        return (c, x)
    v, z = fill(y, True)
    c += (1 - p) * v
    law = defaultdict(int)
    for a, w in [(x, p), (z, 1 - p)]:
        if a:
            for t, i, j, l in S[a]:
                law[t, i, j] += w * l
    return (c, iid(k, law))

def order(b, K, L, digits=14):
    """Keep lower word probabilities for one bottom block. Round down after every split."""
    grid = 1 << 112
    m = {'': grid}
    for k in range(K, b, -1):
        new = defaultdict(int)
        for w, p in m.items():
            d = {(True, ''): p // 2, (False, ''): p // 2}
            for ch in 'L' + w:
                e = defaultdict(int)
                for (route, s), q in d.items():
                    a = s + 'H' * route
                    if ch == 'H':
                        e[route, a] += q
                    else:
                        e[route, a] += q // M(k)
                        for t in (True, False):
                            e[t, s + 'L' * route] += q * M(k - 1) // M(k)
                d = e
            for (_, s), q in d.items():
                if len(s) <= max(L, 9 if k > b + 1 else L) and q >= grid // 10 ** 16:
                    new[s] += q
        m = new
    return {w: F(p, grid) for w, p in m.items() if p > grid // 10 ** digits}

def initialize():
    """Five states in order D10, D11, U00, U01, U11."""
    a = node(1, U)
    b = node(1, D)
    return [node(2, D, b, a), node(2, D, b, b), node(2, U, a, a), node(2, U, a, b), node(2, U, b, b)]

def fixed(B, K):
    """Comparisons outside the bottom blocks, normalized by 2**(K+1)."""
    x = F(0)
    for k in range(B + 1, K + 1):
        d = k - B
        x += (d - F((1 << d) - d - 1, M(k - 1)) + F((2 << d) - d - 3, M(k))) / (2 << k)
    return x

@cache
def flat(s):
    """Expand the mixture into a law on individual canonical configurations."""
    if not s:
        return {0: 1}
    r = defaultdict(int)
    for t, a, b, p in S[s]:
        for x, q in flat(a).items():
            for y, z in flat(b).items():
                if t == U:
                    w = node(height[s], U, min(x, y), max(x, y))
                else:
                    w = node(height[s], t, x, y)
                r[w] += p * q * z
    return r

def rounded(x, up=False):
    if x<0:return "-"+rounded(-x,not up)
    g = 10 ** 15
    i = -(-x * g // 1) if up else x * g // 1
    return str(i // g) + '.' + str(i % g).zfill(15)
@cache
def side_low(w, delay):
    """Fill an open group of 14, 30 or 62 when the incoming key is below its maximum."""
    if height[w] == 4 and any(t!=D for t,x,y,p in S[w]):
        # Accepted laws of a guarded child have a known first direction.
        # The open root receives a low call, conditioned on not beating both children.
        assert all(t in (D,A,B) for t,a,b,p in S[w])
        v, prob, lo, g = low(w,delay)
        assert prob == 1 and not g
        c, hi = high(w,delay)
        out = defaultdict(F)
        for t,x,y,p in S[lo]:
            out[t,x,y] += p*F(M(height[w]),M(height[w])-1)
        for t,x,y,p in S[hi]:
            out[t,x,y] -= p*F(1,M(height[w])-1)
        return (M(height[w])*v-c)*F(1,M(height[w])-1), iid(height[w],out)
    c = 0
    out = defaultdict(int)
    for t, a, b, p in S[w]:
        assert height[w] >= 2 and t == D
        v, r, z, g = low(a, delay)
        c += p*v
        if r:
            out[U,min(z,b),max(z,b)] += p*r
        if g:
            out[Q,g,b] += p*(1-r)
    return c, iid(height[w],out)


@cache
def side_high(w, delay):
    """Fill an open group of 14, 30 or 62 when the incoming key becomes its new maximum."""
    if height[w] == 4 and any(t!=D for t,x,y,p in S[w]):
        c,hi = high(w,delay)
        return c-1,hi
    c = 0
    out = defaultdict(int)
    for t, a, b, p in S[w]:
        assert height[w] >= 2 and t == D
        v, z = high(a, delay)
        c += p*v
        out[D,z,b] += p
    return c, iid(height[w],out)


def mixture(k, pairs):
    mass = sum(r for r,s in pairs)
    assert mass>0
    out = defaultdict(F)
    for r,s in pairs:
        assert height[s]==k
        for t,a,b,p in S[s]:
            out[t,a,b] += r*p/mass
    return iid(k,out)

def combine(k, paths):
    assert sum(r for r,_ in paths)==1
    return (sum(r*v for r,(v,s) in paths), mixture(k,[(r,s) for r,(v,s) in paths]))

def step4(w, u, types):
    """Early comparison on the left. After a right win, open its direction."""
    c = 1-F(1,58)
    paths = []
    def case(p, tag, left, right):
        paths.append((p,fill(node(4,tag,left,right),True)))
    l,sl = side_low(w,False)
    h,sh = side_high(w,False)
    p = F(14,29)
    c += p*(29*l+h)/30
    case(p*F(29,30),D,sl,u)
    case(p*F(1,30),A,sh,u)
    t,a,b,_ = S[u][0]
    assert len(S[u])==1 and t in (U,D)
    if t==U and a==b==types[3] and SKIP:
        l,sl=side_low(w,True)
        h,sh=side_high(w,True)
        pl,pm,ph=F(14,30),F(1,30),F(15,29*30)
        c+=pl*l+(pm+ph)*(h+1)
        case(pl,D,u,sl)
        case(pm,D,u,sh)
        case(ph,B,sh,u)
        v,s=combine(4,paths)
        return c+v,s
    c += F(15,29)*(t==U)
    for o,z,r in sides(t,a,b):
        v = node(3,D,o,z)
        j = types.index(o)
        opened,held = (w,v) if j==2 else (v,w)
        delay = j in (2,3)
        l,sl = side_low(opened,delay)
        h,sh = side_high(opened,delay)
        pl,pm,ph = r*F(14,30), r*F(1,30), r*F(15,29*30)
        c += pl*l + (pm+ph)*(h+1)
        case(pl,D,held,sl)
        case(pm,D,held,sh)
        case(ph,B,sh,held)
    v,s = combine(4,paths)
    return c+v,s

def initial4():
    types = initialize()
    pool=defaultdict(F)
    # Relative to one finished block on 31 keys.
    for i,j,mass in [(0,3,F(8*999,21*1000)),(0,0,F(4,21000)),(1,1,F(2,21)),
                     (2,2,F(16,21)),(3,3,F(12,21)+F(4,21000)),(4,4,F(4,21))]:
        pool[i,j]+=mass/2
        pool[j,i]+=mass/2
    assert sum(pool.values())==2
    held=pool.pop((2,2))
    w=node(3,D,types[2],types[2])
    base=4*F(149,21)+2
    ready=defaultdict(F)
    for (i,j),p in pool.items():
        c,s=fill(node(3,D,types[i],types[j]),False)
        base+=p*c
        for state,r in flat(s).items():
            ready[state]+=p*r
    def code(t):
        a,b,c,_=S[t][0]
        i,j=types.index(b),types.index(c)
        return 25+5*i+j if a==D else min(i,j)*5+max(i,j)
    plan=[]
    for t in sorted(ready,key=lambda x:(code(x)==13,code(x)==18,code(x))):
        take=min(ready[t],held)
        if take:
            plan.append((take,step4(w,t,types)))
            held-=take
            ready[t]-=take
            if code(t)==18:assert ready[t]>0
    assert held==0
    left={code(t): (t,m) for t,m in ready.items() if m}
    assert set(left)=={13,18}
    a,x=left[13]
    b,y=left[18]
    assert x>y
    plan.append((y,fill(node(4,U,a,b),True)))
    plan.append(((x-y)/2,fill(node(4,U,a,a),True)))
    v,s=combine(4,plan)
    return base+v,s

def fmt(s):
    if not s:return ''
    assert len(S[s])==1
    t,a,b,_=S[s][0]
    if height[s]==1:return 'ud'[t]
    x,y=fmt(a),fmt(b)
    return 'UDQAB'[t]+(x+y if t!=U or x>=y else y+x)

SKIP=True
def split(s, classifier):
    by=defaultdict(list)
    for t,p in flat(s).items():
        by[classifier(fmt(t))].append((p,t))
    return {g:(sum(p for p,t in m),mixture(height[s],m))for g,m in by.items()}

def initial(b):
    c,s=initial4()
    assert b==5
    def cat(st):
        return 0 if st.startswith('DUUuuUuu') else 1 if st.startswith(('DDDd','ADDd','BDDd')) else 2
    d=split(s,cat)
    (x,a),(y,h),(z,r)=[d[i] for i in range(3)]
    print('proportions5',x,y,z,flush=True)
    assert x>y>0 and x+y+z==1
    other=mixture(4,[(x-y,a),(z,r)])
    v,s=combine(5,[(2*y,branch(5,a,h)),(1-2*y,fill(node(5,U,other,other),True))])
    c=2*c+v
    return c,s
def branch(k,a,b):
    paths=[(F(1,2),fill(node(k,D,b,a),True))]
    n=M(k-1)
    price=F(3,2)
    if all(t==D for t,x,y,p in S[a]):
        paths.append((F(n-1,4*n-2),fill(node(k,A,a,b),True)))
        paths.append((F(n,4*n-2),fill(node(k,B,b,a),True)))
        c,s=combine(k,paths)
        return c+price,s
    for t,x,y,p in S[a]:
        assert t in (U,D)
        price+=p*F(1,2)*(t==U)
        for u,v,q in sides(t,x,y):
            w=node(k-1,D,u,v)
            paths.append((p*q*F(n-1,4*n-2),fill(node(k,A,w,b),True)))
            paths.append((p*q*F(n,4*n-2),fill(node(k,B,b,w),True)))
    c,s=combine(k,paths)
    return c+price,s

def rating(st):
    if st.startswith('DDD'):return -1
    if any(st[i]!='U' for i in (0,1,8)):return 100
    scores={'Uuu':0,'Uud':2,'Udd':4,'Qdu':1,'Qdd':3}
    return sum(scores.get(st[i:i+3],100)for i in [2,5,9,12])

def top5(s):
    by=[[],[],[]]
    for t,l,r,p in S[s]:
        if t==D:
            for match,(pa,sa) in split(l,lambda s:rating(s)==-1).items():
                by[1 if match else 2].append((p*pa,node(5,t,sa,r)))
        elif t==U:
            for a,(pa,sa) in split(l,lambda s: min(9,max(0,rating(s))) if rating(s)>=0 else 9).items():
                for yes,(pb,sb) in split(r,lambda s: 0<=rating(s)<=8-a).items():
                    by[0 if yes else 2].append((p*pa*pb,node(5,t,sa,sb)))
        else:
            by[2].append((p,node(5,t,l,r)))
    return [(sum(p for p,s in m),mixture(5,m))for m in by]

def oriented(a):
    """Reveal the larger child in the left law, common to both policies."""
    return mixture(5,[(p*q,node(5,D,u,v))for t,x,y,p in S[a] for u,v,q in sides(t,x,y)])

def delta(steps=6):
    _,s=initial(5)
    (x,a),(y,h),(z,r)=top5(s)
    assert x>y>0 and x+y+z==1
    print('left',x,'right',y,flush=True)
    assert all(t==U for t,_,_,_ in S[a])
    assert all(t==D for t,_,_,_ in S[h])
    a=oriented(a)
    ref=fill(node(6,D,a,h),True)
    alt=combine(6,[(F(62,125),fill(node(6,A,a,h),True)),(F(63,125),fill(node(6,B,h,a),True))])
    k=40
    weights=order(6,k,7,digits=10)
    val=alt[0]-ref[0]+1
    prior=0
    u,v=ref[1],alt[1]
    stack={'':(0,u,v)}
    rows=sorted(weights,key=len)
    for length in range(steps+1):
        for w in rows:
            if len(w)!=length:continue
            if w:
                d,l,r=stack[w[:-1]]
                c1,l=visit(l,w[-1])
                c2,r=visit(r,w[-1])
                stack[w]=(d+c2-c1,l,r)
            d,l,r=stack[w]
            val+=weights[w]*(d+finish(r)-finish(l))
            prior+=weights[w]
        print('length',length,'delta',rounded(val),'missing',rounded(1-prior,True),flush=True)
    # One completion has charge at most 4 M(6). A visit costs at most 26.
    # Charge the full width of the two nonnegative ranges as an absolute bound.
    local=4*M(6)+(k-6)*26
    truncation=(1-prior)*local
    # Coupling successive perfect sizes adds one visit and may change completion.
    tail=F(2*(26+4*M(6)),2**(k-6))
    error=truncation+tail
    return (val-error)*y/128,(val+error)*y/128

def read63():
    from pathlib import Path
    tag,u,v=Path(__file__).with_name('base.log').read_text().splitlines()[-1].split()
    assert tag=='rho'
    return F(u),F(v)

def solve(b=5,k=40,l=7):
    assert 4 <= b <= 7 and k >= b and l >= 1
    vals = order(b,k,l)
    miss = 1-sum(vals.values())
    assert 0 <= miss <= 1 and '' in vals
    print('words',len(vals),'missing at most',rounded(miss,True),flush=True)
    c, s = initial(b)
    print('build cost',rounded(c),'states',len(S[s]),flush=True)
    stack = {'': (0,s)}
    y = c
    for w in sorted(vals,key=len):
        if w:
            cost, t = stack[w[:-1]]
            v, u = visit(t,w[-1])
            stack[w] = cost+v,u
        cost, t = stack[w]
        y += vals[w]*(cost+finish(t))
    y = y/(2 << b)+fixed(b,k)
    # Each external visit costs at most 4b+2 and a finish at most 4M_b.
    bound = 4*M(b)+(k-b)*(4*b+2)
    tail = F(2*(k+2)+4*M(b),2<<k)
    lo = y-tail
    hi = y+miss*bound/(2 << b)+tail
    print('rho',rounded(lo),rounded(hi,True),flush=True)
    return lo,hi



if __name__=='__main__':
    assert __debug__
    import sys
    if sys.argv[1:]==['--base']:
        lo,hi=solve()
        assert lo < hi < F('1.519025220')
        sys.exit(0)
    assert not sys.argv[1:]
    lo,hi=read63()
    p,q=delta()
    print('change',rounded(p),rounded(q,True))
    print('rho',rounded(lo+p),rounded(hi+q,True))
    assert lo+p < hi+q < F('1.519007531')
