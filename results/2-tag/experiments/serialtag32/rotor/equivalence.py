"""Independent symbolic replay of one complete ring rotation program."""
from functools import lru_cache
from collections import deque
from compact import compact
from build import PAR,STATE,FLAG
from engine import init,outgoing,transition,size_masks
from codes import KEEP,DROP,WRITE1,WRITE2

# Reduced ordered binary decision diagrams. IDs 0, 1 are terminals.
class BDD:
    def __init__(self):
        self.nodes=[(10**9,0,0),(10**9,1,1)]
        self.ids={}
        self.apply=lru_cache(None)(self.apply)
    def make(self,i,z,o):
        if z==o:return z
        if (i,z,o) not in self.ids:
            self.ids[i,z,o]=len(self.nodes)
            self.nodes.append((i,z,o))
        return self.ids[i,z,o]
    def bit(self,x):
        return x if isinstance(x,Bit) else Bit(self,x)
    def var(self,i):return self.bit(self.make(i,0,1))
    def apply(self,j,x,y):
        if x<2 and y<2:return (j>>(2*x+y))&1
        if x==y and j==6:return 0
        if x==y and j in (8,14):return x
        if j in (8,14,6):
            if x==0:return 0 if j==8 else y
            if y==0:return 0 if j==8 else x
        if j==10:return y
        if j==12:return x
        if j==0:return 0
        if j==15:return 1
        k=min(self.nodes[x][0],self.nodes[y][0])
        def sub(v,i):return self.nodes[v][i] if self.nodes[v][0]==k else v
        return self.make(k,*(self.apply(j,sub(x,i),sub(y,i)) for i in (1,2)))
    def gate(self,j,x,y):
        return self.bit(self.apply(j,self.bit(x).v,self.bit(y).v))
class Bit:
    def __init__(self,g,v):
        self.g,self.v=g,v
        self.n=2*v-1
    def __xor__(self,b):return self.g.gate(6,self,b)
    def __or__(self,b):return self.g.gate(14,self,b)
    def __and__(self,b):return self.g.gate(8,self,b)
    __rxor__=__xor__
    __ror__=__or__
    __rand__=__and__
    def __bool__(self):raise ValueError('symbolic bit')

def check(P,hw=None,verbose=True):
    if hw is None:hw=compact(P)
    g=BDD()
    n=len(init(P))
    s=tuple(g.var(j) for j in range(n))
    k,t,par=[g.var(n+j) for j in range(3)]
    raw=[g.var(n+3+j) for j in range(8)]
    sent=outgoing(s)
    expected=[]
    for e,r in zip(raw,sent):
        expected.append(e^k^r)
        k=k^e;t=t^e^1
    nxt=transition(P,s,expected)
    grow,fa,fb,flag=nxt[-4:]
    size=size_masks(t,grow,fa,fb)
    target=nxt[:-4]+(k^fa,t^grow^fa)
    c=[0]*hw.n
    c[PAR]=par
    for j,v in enumerate(s+(g.var(n),g.var(n+1))):
        c[STATE+2*j:STATE+2*j+2]=[v,v]
    c=deque(c)
    acc=flip=ni=ns=tests=0
    live=1
    if hasattr(hw,'lookup'):
        from machine import eq as matches,any1
        live=any1(matches(s[16:],j) for j in range(len(P)))
    writing=False
    def eq(a,b):
        assert g.bit((a^b)&live).v==0,(i,op,arg,g.bit(a).v,g.bit(b).v)
    for i,(op,arg) in enumerate(hw.program):
        if writing:assert op=='code' and arg in (WRITE2,'07f')
        if op=='skip':
            c.rotate(-arg)
            flip^=arg%2
        elif op=='blank':
            assert arg%2==0
            for _ in range(arg):
                eq(c.popleft(),0);c.append(0)
        elif op=='data':
            eq(flip,0);eq(c.popleft(),sent[ni]);c.append(0)
            acc=raw[ni];ni+=1
        elif op=='size':
            assert arg==ns and ni==8
            eq(flip,0);eq(acc,0)
            eq(c.popleft(),size[ns]);c.append(1);ns+=1
        elif op=='test':
            assert ns==16 and not tests
            eq(acc,flag);eq(flip,1)
            # Halt restores the data with q=1. Only flag=0 continues.
            tests+=1;live=live&(flag^1);acc=0
        else:
            assert op=='code'
            x=c.popleft()
            if arg=="019":y=1^x
            elif arg=="0f":eq(x,0);y=0
            elif arg in (WRITE1,WRITE2,'07f'):
                eq(x,0);y=acc
                if arg==WRITE1:writing=True
                else:
                    assert writing
                    writing=False
                    if arg==WRITE2:acc=0
            else:
                table=KEEP if arg in KEEP else DROP
                y=x if table is KEEP else 0
                acc=g.gate(table.index(arg),acc,x)
            c.append(y)
            flip^=1^x^y
    assert tests==1 and not writing
    eq(flip,0);eq(acc,0)
    for j,x in enumerate(c):
        if j==PAR:continue # carried parity can have either value
        eq(x,target[(j-STATE)//2] if STATE<=j<STATE+2*len(target) else 0)
    if verbose:print('BDD',len(P) if isinstance(P,list) else len(P[1]),"instructions",n+11,'input bits',2**(n+11),'assignments',len(g.nodes),'nodes OK')
    return True
if __name__=='__main__':
    from test import EXPAND,ADD,BOTH
    for p in (EXPAND,ADD,BOTH,[(7,)],[(6,0)]):check(p)
