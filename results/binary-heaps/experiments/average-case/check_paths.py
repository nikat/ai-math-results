"""Check all height-dependent choices, nested guards and subsequent visits."""
from collections import Counter
from random import Random
from check_rotation import ranks
import sys, builder
assert __debug__
A,B=builder.A_MARK,builder.B_MARK

def collect_samples():
    found={}
    def collect(frame,event,arg):
        if event!='call' or frame.f_code.co_name!='pair_layer':
            return
        data=frame.f_locals
        k=data['k']
        for v in range(data['l'],data['r']):
            a,marks=frame.f_back.f_locals['a'],frame.f_back.f_locals['mark']
            cls=data['category'](v,k)
            if cls>1: continue
            kind=0 if not cls else marks[v] if marks[v] in (A,B) else 1
            if (k,kind) not in found:
                keys=[]; tags=[]
                for d in range(k+1):
                    li=v<<d
                    keys.extend(a[li-1:li+(1<<d)-1])
                    if d<k: tags.extend(marks[li:li+(1<<d)])
                found[k,kind]=[sorted(keys).index(x) for x in keys],tags
    rng=Random(251122)
    old=sys.getprofile()
    try:
        sys.setprofile(collect)
        for _ in range(8):
            builder.build_heap(rng.sample(range(131071),131071))
            if len(found)==2*builder.B-6:break
    finally:
        sys.setprofile(old)
    assert len(found)==2*builder.B-6, found.keys()
    return found

def inspect(n):
    result={}
    def profiler(frame,event,arg):
        if frame.f_code is builder.build_heap.__code__ and event=='return':
            result.update(frame.f_locals)
    old=sys.getprofile()
    try:
        sys.setprofile(profiler)
        builder.build_heap(list(range(n)))
    finally:
        sys.setprofile(old)
    return result

def test(k,found):
    m=(1<<k)-1
    n=2*m+1
    rng=Random(237411)
    f=inspect(n)
    a,marks=f['a'],f['mark']
    f['pending'][:]=bytes(len(f['pending']))
    cnt=Counter()
    choices=(1,A,B) if k==5 else (1,)
    for sample in range(100*len(choices)):
        values=rng.sample(range(1024,n*1024,1024),n-1)
        for i in (0,1):
            keys,flags=found[k-1,choices[sample%len(choices)] if i else 0]
            side=sorted(values[m*i:m*(i+1)])
            for d in range(k):
                for j in range(1<<d):
                    index=((2+i)<<d)+j
                    idx=(1<<d)-1+j
                    a[index-1]=side[keys[idx]]
                    if d!=k-1: marks[index]=flags[idx]
        marks[1]=0
        for i in (0,1):
            if k<=6:assert f['category_of'](f['string'](2+i,k-1))==i
            else:assert bool(marks[2+i])==bool(i)
        old=a[:]; base=marks[:]
        kind=2 if old[1]<old[2] else A if max(old[3],old[4])>old[2] else B
        for x in ranks(old[1:]):
            a[:]=[x]+old[1:];marks[:]=base
            expected=sorted(a)
            f['guarded'](1,k)
            assert a[0]==expected[-1]
            cnt[kind]+=1
            if marks[1] in (A,B):
                assert marks[1]==kind
                ready,flags=a[:],marks[:]
                for y in ranks(ready):
                    a[:],marks[:]=ready,flags
                    state=f['visit'](1,k,y,True)
                    assert state==(builder.HIGH if y>ready[0] else builder.LOW)
                    f['finish'](1,k)
                    assert sorted(a)==sorted(expected+[y])[:-1]
                    assert all(a[(i-1)//2]>a[i] for i in range(1,n))
                    cnt['extra']+=1
                a[:],marks[:]=ready,flags
            f['finish'](1,k)
            assert sorted(a)==expected
            assert all(a[(i-1)//2]>a[i] for i in range(1,n))
    assert min(cnt[2],cnt[A],cnt[B],cnt['extra'])>0
    print(n,"keys",cnt)

samples=collect_samples()
for k in range(5,builder.B+1):
    test(k,samples)
