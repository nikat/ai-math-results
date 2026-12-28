from build import *
from compact import compact
from collections import deque
from itertools import product
from pathlib import Path
def reg(a):return [[1],[1]*(1+a),[1],[1]]
def transition_word(t,pat,x):
    xorq=0
    for j,c in enumerate(pat):
        u=[[x if j==0 else 0]]+t
        q=fire(u,(tail_mask(c)>>6)|1)
        if j and tail_mask(c) in (128,896):assert q==0
        xorq^=q
        t=u[1:]
    return t,1^x^xorq
def cert():
    for a,x in product(range(2),repeat=2):
        t,z=transition_word(reg(a),'0',0)
        t,z2=transition_word(t,'0',0)
        assert t==reg(a) and z==z2==0
        assert transition_word(reg(a),"0f",0)==(reg(a),0)
        assert transition_word(reg(a),"019",x)==(reg(a),x^1)
        for row,y in ((KEEP,x),(DROP,0)):
            for j,w in enumerate(row):
                t,b=transition_word(reg(a),w,x)
                assert t==reg((j>>(2*a+x))&1) and b==y,(a,x,j,t,b)
        t,b=transition_word(reg(a),WRITE1,0)
        assert b==a
        assert transition_word(t,"07f",0)==(reg(a),a)
        t,b=transition_word(t,WRITE2,0)
        assert t==reg(0) and b==a
        t,b=transition_word(reg(0),SIZE,x)
        assert t==reg(0) and b==1
        t=reg(a)
        assert fire(t,tail_mask('2')>>7)==a
        if not a:assert fire(t,tail_mask('a')>>7)==0 and t==reg(0)
    print('128 truth-table cases plus 0f, 019, broadcast, write, size, guard and halt OK')
def tick(w,c,tail,program):
    def flip():
        for i,v in enumerate(w):w[i]=[1-x for x in v]
    for n,(op,x) in enumerate(program):
        if op=='blank':
            assert x%2==0
            for j in range(x):
                assert not c.popleft()
                c.append(0)
            continue
        if op=='skip':
            c.rotate(-x)
            if x&1:flip()
            continue
        if op=='test':
            v=w+[[0]]+tail
            q=fire(v,tail_mask('2'))
            w[:]=v[:6]
            tail[:]=v[7:]
            if q:
                c[-1]^=1
                return True
            assert fire(v,tail_mask('a'))==0
            tail[:]=v[7:]
            continue
        if op=='code':
            a=c.popleft()
            t,y=transition_word(tail,x,a)
            tail[:]=t
            if y^1^a:flip()
            c.append(y)
        else:
            p=FRONT[x] if op=='size' else 56
            pat=SIZE if op=='size' else DROP[10]
            head=c.popleft()
            y=0
            for j,code in enumerate(pat):
                v=w+[[head if j==0 else 0]]+tail
                q=fire(v,tail_mask(code)|((64|p) if j==0 else 0))
                if j==0:y=v[6][0]
                else:y^=q
                tail[:]=v[7:]
                w[:]=v[:6]
            c.append(y)
    return False
def hardware(P,a,b,loop=False):
    hw=compact(P)
    st=hw.initial(a,b)
    w=st[:6];c=deque(T(st[6]));tail=st[7:]
    s=init(P)
    ref=layout(a,b)
    for i in range(5000):
        h=tick(w,c,tail,hw.program)
        s,h0=step(P,s,ref)
        assert w==ref and h==h0,(i,h,h0,w,ref)
        if not h:
            assert tail==reg(0)
            ctrl=list(c)
            r=s+(ref[3][0],ref[0][0])
            target=[0]*hw.n
            target[PAR]=ctrl[PAR]
            target[STATE:STATE+len(r)*2]=[x for x in r for _ in (0,1)]
            assert target==ctrl,(i,[j for j in range(hw.n) if ctrl[j]!=target[j]],r)
        if h or loop and s==init(P):
            assert bool(h)!=loop
            if not loop:assert stacks(queue(*unpack(w)))==trial(P,a,b)[:2]
            print('compiled periods',i+1,'loop' if loop else 'halt',stacks(queue(*unpack(w))))
            return
    raise TimeoutError
if __name__=='__main__':
    cert()
    hardware([(7,)],[1],[])
    hardware([(6,0)],[1],[],True)
    hardware(BOTH,[],[])
    hardware(ADD,add_input(2,3),[])
