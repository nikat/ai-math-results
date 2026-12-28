"""Compare macro transitions to literal steps from the table."""
from tag import *
from engine import fire,resize
from itertools import product
from random import Random
def local():
    rng=Random(32011)
    ds=list(range(15,4,-1))
    hist=[0]*32
    n=0
    for mask in range(2048):
        for active,h in product(range(2),repeat=2):
            p=[1-((mask>>j)&1) for j in range(11)]+[0,0,0,0,active]
            y=T([a^b for a,b in zip(p,[0]+p)])
            assert y[0]==active
            blocks=[[rng.randrange(2) for j in range(rng.randint(1,4))] for i in range(11)]
            w=serial(y,ds,blocks,h,'W')
            q=0
            if active:
                try:q=fire(blocks,mask)
                except AssertionError:continue # empty filter, outside the invariant
            for j in range(4 if active else 1 if h else 3):
                _,w,rep,cts=literal(w,(len(w)+1)//2)
                assert not rep
                hist=[a+b for a,b in zip(hist,cts)]
            if not active and h:
                steps,end,ev,_=literal(w)
                assert ev==[(0,w)] and end==bytes([0]) and steps==len(w)
            else:assert w==serial(y[1:]+y[:1],ds,blocks,q,'W')
            n+=1
    assert min(hist)
    print('literal passes',n,'rules',len(hist))
def shapes():
    n=0
    for t in (0,1):
        for g,f,b in [(0,0,0),(1,0,0),(0,1,0),(0,0,1)]:
            for a0,a1,a2,b0,b1,b2,b3 in product(range(2),repeat=7):
                A=[0,a0,a1,a2]
                B=[b0,b1,b2,b3]
                if f and sum(A)==4 or b and sum(B)==4:continue
                z=[[t],[t],[t],A,[0],B]
                resize(z,t,g,f,b)
                dup=lambda v:[i for i in v for _ in (0,1)]
                assert z[3]==(dup(A) if g else [1]*(4-sum(A)) if f else A)
                assert z[5]==(dup(B) if g else [1-x for x in B] if f else [0]*(4-sum(B)) if b else B)
                n+=1
    print('size cases',n)
if __name__=='__main__':
    local()
    shapes()
