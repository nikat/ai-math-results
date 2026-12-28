"""Lay out the exact masks from the compiled program in one binary clock."""
from array import array
from itertools import combinations
from pack import subs
from functools import lru_cache
ADDR=(2048,1088,1040,1025,544,520,320,257,80,20,5)
WIDTH=16
PITCH=33

def check(a=ADDR,p=PITCH):
    assert list(a)==sorted(set(a),reverse=True) and a[-1]>0
    bad=set()
    for d in a:
        z=set(subs(d))
        assert z.intersection(a)=={d}
        bad.update(z)
    both=bad|{-v for v in bad}|{0}
    # In two rows of the same column no two distinct groups may
    # interfere, except when the displacement of the rows is zero.
    for d in (0,*a[6:]):
        for e in (0,*a[6:]):
            assert all((d-e+j)%p for j in both if d-e+j)
    return both

def stripe_pack(masks,test,width=WIDTH):
    assert width>1 and not width&(width-1)
    both=check()
    @lru_cache(None)
    def taps(mask):
        values=tuple(d for i,d in enumerate(ADDR) if mask>>i&1)
        assert all(a-b not in both for a,b in combinations(values,2))
        return (0,)+values
    @lru_cache(None)
    def forbidden(i,j):
        return tuple(v//PITCH for h in both if (v:=i-j+h)>0 and v%PITCH==0)
    @lru_cache(None)
    def collisions(d,e):
        return [(i,j,forbidden(i,j)) for i in d for j in e
                if (i not in common or j not in common) and forbidden(i,j)]
    # A group can use the last column for a certified q=0 command.
    # Otherwise reserve an active reset, except at the unguarded test.
    starts=array('Q');ones=array('Q')
    prev=[];row=0;pos=0
    D=ADDR[0]
    common=(0,*ADDR[6:])
    while pos<len(masks):
        last=min(len(masks),pos+width-1)
        if pos<=test<last:last=test+1
        elif last<len(masks) and last!=test and masks[last] in (128,896):last+=1
        cmds=masks[pos:last]
        guarded=last!=test+1 and last-pos<width
        group={}
        for j,m in enumerate(cmds):
            for d in taps(m):group[d]=group.get(d,0)|(1<<j)
        if guarded:group[0]|=1<<len(cmds)
        prev=[(t,a) for t,a in prev if (row-t)*PITCH<=2*D]
        exclude=set()
        keys=tuple(sorted(group))
        for t,a in prev:
            for i,j,delays in collisions(keys,tuple(sorted(a))):
                if group[i]&a[j]:exclude.update(t+v for v in delays)
        while row in exclude:row+=1
        prev.append((row,group))
        now=(D+row*PITCH)*width
        for j,m in enumerate(cmds):
            starts.append(now+j)
            for d in taps(m):ones.append(now+j-d*width)
        if guarded:ones.append(now+len(cmds))
        row+=1
        pos=last
    limit=now+width*(1+D)
    K=1<<(limit-1).bit_length()
    y=bytearray(K)
    for t in ones:y[t]=1
    assert sum(y)==len(ones) and len(starts)==len(masks)
    assert not y[starts[test]+1]
    assert all(t==starts[test] or y[t+1] or m in (128,896) for t,m in zip(starts,masks))
    print('stripes',row,'width',width,'required',limit)
    return y,tuple(width*d for d in ADDR),starts

if __name__=='__main__':
    from codes import KEEP,DROP,WRITE1,WRITE2,SIZE,masks,FRONT
    universe=set().union(*(set(masks(w)) for w in KEEP+DROP+[WRITE1,WRITE2,"019","0f","07f"]),
                         *(set(masks(SIZE,u)) for u in FRONT),
                         set(masks(DROP[10],56)),set(masks("2a",control=False)))
    forbidden=check()
    for m in universe:
        ds=[d for i,d in enumerate(ADDR) if m>>i&1]
        assert not any(a-b in forbidden for a,b in combinations(ds,2))
    print(len(universe),'legal masks OK')
    print('pitch',PITCH,'addresses',ADDR,'signed offsets',sorted(check()))
