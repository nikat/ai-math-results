"""Exercise first visits from actual unvisited blocks at each height."""
from collections import Counter
from random import Random
import sys
import builder
from check_rotation import ranks

assert __debug__

def capture():
    cases={}
    tracing=Counter()
    live=[]
    def sample(frame,event,value):
        if frame.f_code.co_name!='visit':
            return
        if event=='call':
            f=frame.f_locals
            k=f['k']
            if k<5 or not f['pending'][f['i']]:
                return
            i,a,marks=f['i'],f['a'],f['mark']
            assert not live and not f['vacant']
            keys=[]
            tags=[]
            for d in range(k+1):
                j=i<<d
                keys.extend(a[j-1:j+(1<<d)-1])
                if d<k:tags.extend(marks[j:j+(1<<d)])
            live.append((frame,k,keys,tags,tracing.copy()))
        elif event=='return' and live and live[-1][0] is frame:
            _,k,keys,tags,old=live.pop()
            which=next((t for t in (5,6) if tracing['first',k,t]>old['first',k,t]),0)
            side=int(keys[1]<keys[2])
            cases.setdefault((k,which,side),(keys,tags))
    rng=Random(1201281)
    prior=sys.getprofile()
    try:
        sys.setprofile(sample)
        for _ in range(8):
            n=262143
            builder.build_heap(rng.sample(range(n),n),tracing)
            if all(any((k,t,h) in cases for t in (5,6) for h in (0,1)) for k in range(5,9)):
                break
    finally:
        sys.setprofile(prior)
    assert all(any((k,t,h) in cases for t in (5,6) for h in (0,1)) for k in range(5,9)),sorted(cases)
    return cases

def interleave(cases):
    # Remap the ranks of the two children, preserving all their internal
    # orders. Exercise both layouts, both guard outcomes and an ordinary win.
    out={}
    for k in range(5,9):
        t,h=next((t,h) for t in (5,6) for h in (0,1) if (k,t,h) in cases)
        keys,tags=cases[k,t,h]
        n=len(keys)
        def side(b):
            return [(1<<j)-1+i+b*(1<<(j-1)) for j in range(1,k+1) for i in range(1<<(j-1))]
        w=sorted(side(h),key=keys.__getitem__,reverse=True)
        b=sorted(side(1-h),key=keys.__getitem__,reverse=True)
        for tag,order in [(0,b+w),(5,w+b),(6,w[:1]+b+w[1:])]:
            new=keys[:]
            for j,i in enumerate([0]+order):
                new[i]=n-j
            other=new[:]
            other_tags=tags[:]
            for i,j in zip(side(0),side(1)):
                other[i],other[j]=other[j],other[i]
                if i<len(tags):
                    other_tags[i],other_tags[j]=other_tags[j],other_tags[i]
            out[k,tag,h]=(new,tags)
            out[k,tag,1-h]=(other,other_tags)
    return out

def context(n):
    ns={}
    def grab(frame,event,value):
        if frame.f_code is builder.build_heap.__code__ and event=='return':
            ns.update(frame.f_locals)
    previous=sys.getprofile()
    try:
        sys.setprofile(grab)
        builder.build_heap(list(range(n)),Counter())
    finally:
        sys.setprofile(previous)
    return ns

def replay(cases):
    total=Counter()
    for (k,t,h),(keys,tags) in sorted(cases.items()):
        n=len(keys)
        f=context(n)
        a,mark,pend,tr=f['a'],f['mark'],f['pending'],f['trace']
        keys=[v*8 for v in keys]
        expected=sorted(keys)
        for x in ranks(keys):
            a[:]=keys
            mark[1:]=bytes(tags)
            pend[:]=bytes(len(pend))
            pend[1]=1
            tr.clear()
            result=f['visit'](1,k,x,True)
            assert not pend[1]
            assert result==(builder.HIGH if x>keys[0] else builder.LOW)
            assert all(tr['first',k,j]==(j==t) for j in (5,6))
            f['finish'](1,k)
            assert sorted(a)==sorted(expected+[x])[:-1]
            assert all(a[(i-1)//2]>a[i] for i in range(1,n))
            total[n,t]+=1
    print('First visits by size and branch',sorted(total.items()))

if __name__=='__main__':
    replay(interleave(capture()))
