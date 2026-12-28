def subs(d):
    a=d
    while a:
        yield a
        a=(a-1)&d
from array import array
from functools import lru_cache
from itertools import combinations
BASE=(640,544,520,514,160,136,129,40,34,10,3)
def labels(base):
    ds=tuple(base)
    bad=set()
    for i in ds:
        bits=set(subs(i))
        assert not bits.intersection(set(ds)-{i})
        bad.update(bits)
    assert all(i-j not in bad for i,j in combinations(ds,2))
    return bad|{0}
def pack(masks,test,base=BASE):
    ds=tuple(2*d for d in base)
    bad=labels(ds)
    D=ds[0]
    F=sum(1<<(D+j) for j in bad)+sum(1<<(D-j) for j in bad if j)
    @lru_cache(None)
    def row(ms):
        points=[]
        for j,s in enumerate(ms):
            points.append(j)
            for i,d in enumerate(ds):
                if s>>i&1:points.append(j-d)
        L=len(ms)
        gap=1 if not ms[-1] else 2
        step=L+gap
        forbid=((1<<step)-1)<<D
        for off in points:
            forbid|=(F<<off if off>=0 else F>>(-off))
        return tuple(points),tuple(D+t for t in points),forbid,step
    starts=array('Q')
    pos=0;now=D;blocked=0;when=None;loc=array('Q')
    while pos<len(masks):
        if pos==test:
            when=now
            ops=(masks[pos],)
            pos+=1
        else:
            ops=(masks[pos],0)
            pos+=1
        offs,shifts,forbid,step=row(ops)
        reject=0
        for d in shifts:reject|=blocked>>d
        delta=(reject^(reject+1)).bit_length()-1
        now+=delta
        if pos-1==test:when=now
        loc.extend(now+x for x in offs)
        starts.append(now)
        blocked=((blocked>>delta)|forbid)>>step
        now+=step
    assert when
    K=1<<(now+D-1).bit_length()
    y=bytearray(K)
    for i in loc:y[i]=1
    assert sum(y)==len(loc) and len(starts)==len(masks) and starts[test]==when
    assert not y[when+1]
    return y,ds,starts
