from collections import Counter
from engine import *
from codes import *
class Wire:
    def __init__(self,g,n):
        self.g,self.n=g,n
    def __invert__(self): return Wire(self.g,-self.n)
    def __or__(self,b): return self.g.union(self,b)
    __ror__=__or__
    def __and__(self,b): return ~self.g.union(~self,~self.g.bit(b))
    __rand__=__and__
    def __xor__(self,b):
        if type(b)==int: return self if b==0 else ~self
        return (self|b)&~(self&b)
    __rxor__=__xor__

class Graph:
    def __init__(self):
        self.nodes=[None,None] # 1 = true, -1 = false
        self.ids={}
    def bit(self,b):
        return b if isinstance(b,Wire) else Wire(self,2*b-1)
    def fresh(self):
        self.nodes.append(None)
        return Wire(self,len(self.nodes)-1)
    def union(self,x,y):
        a,b=sorted((x.n,self.bit(y).n))
        if a==1 or b==1 or a==-b: return Wire(self,1)
        if a==-1 or a==b: return Wire(self,b)
        if b==-1: return Wire(self,a)
        if (a,b) not in self.ids:
            self.ids[a,b]=len(self.nodes)
            self.nodes.append((a,b)) # node = NOR
        return Wire(self,-self.ids[a,b])

# C layout. Eight groups of three (port, two blank receivers), sixteen
# resize controls, a spare pair, one parity bit plus a blank, flag and state.
PAR=42
FLAG=44
STATE=46

class Compiler:
    def __init__(self,P):
        self.P=P
        self.g=g=Graph()
        self.init=init(P)+(0,0) # k and common front bit
        state=tuple(g.fresh() for _ in self.init)
        self.env={w.n:STATE+2*i for i,w in enumerate(state)}
        self.top=STATE+2*len(state)
        self.free=[]
        self.ops=[]
        self.s=state
    def alloc(self):
        if self.free:return self.free.pop()
        a=self.top
        self.top+=2
        return a
    def put(self,addr,code):
        self.ops.append((addr,'code',code))
    def write(self,dst,single=False):
        self.put(dst,WRITE1)
        self.put(dst+1,WRITE2)
        if single:self.put(dst+1,DROP[0])
    def clear(self,addr):
        self.put(addr,DROP[0])
        self.put(addr+1,DROP[0])
    def network(self,outputs,retain):
        g=self.g
        seen=set(self.env)
        refs=Counter()
        agenda=[]
        def need(w):
            k=abs(w)
            refs[k]+=1
            if k!=1 and k not in seen:
                seen.add(k)
                a,b=g.nodes[k]
                need(a)
                need(b)
                agenda.append((k,a,b))
        for w in outputs:need(w)
        def release(k):
            if self.env[k]>=self.fixed:
                self.free.append(self.env.pop(k))
            else:del self.env[k]
        def use(w,f):
            k=abs(w)
            refs[k]-=1
            pos=self.env[k]
            if refs[k] or k in retain:self.put(pos,KEEP[f])
            else:
                self.put(pos,DROP[f])
                self.put(pos+1,DROP[12])
                release(k)
        for k,a,b in agenda:
            use(a,10 if a>0 else 5)
            use(b,1 if b>0 else 2)
            z=self.alloc()
            self.write(z)
            self.env[k]=z
        # Move outputs to fresh temporaries before resetting the input area.
        out=[]
        for w in outputs:
            if abs(w)==1:out.append((None,int(w==1)))
            else:
                use(w,10 if w>0 else 5)
                z=self.alloc()
                self.write(z)
                out.append((z,None))
        for k in list(self.env):
            if k not in retain:
                self.clear(self.env[k])
                release(k)
        return out
    def store(self,value,dst,single=False):
        pos,c=value
        if pos is None:
            if c:
                self.put(dst,KEEP[15])
                self.write(dst,single)
        else:
            self.put(pos,DROP[10])
            self.put(pos+1,DROP[12])
            self.free.append(pos)
            self.write(dst,single)
    def parity(self,values):
        # Update the parity bit by XORing the outgoing single cells.
        self.put(PAR,DROP[10])
        for pos,c in values:
            if pos is not None:self.put(pos,KEEP[6])
            elif c:self.put(PAR,KEEP[3])
        self.write(PAR,True)
    def plan(self):
        s=self.s[:-2]
        k,t=self.s[-2:]
        g=self.g
        self.fixed=self.top
        sent=outgoing(s)
        raw=[g.fresh() for _ in range(8)]
        inputs=[]
        before=k
        for r,e in zip(sent,raw):
            inputs.append(e^k^r)
            k=k^e
        t=t^before^k
        result=transition(self.P,s,inputs,getattr(self,"lookup",None))
        grow,fa,fb,flag=result[-4:]
        cmds=size_masks(t,grow,fa,fb)
        nxt=result[:-4]+(k^fa,t^grow^fa)
        keys=lambda v:[g.bit(w).n for w in v]
        # Build the first circuit independently: shared gates are recomputed.
        copies=self.network(keys(sent),set(self.env))
        self.parity(copies)
        for j,z in enumerate(copies):self.store(z,3*j,True)
        for j,w in enumerate(raw):
            self.ops.append((3*j,'data',0))
            self.write(3*j+1)
            self.env[w.n]=3*j+1
        outputs=self.network(keys(tuple(cmds)+(flag,)+nxt),set())
        self.parity(outputs[:16])
        for j,z in enumerate(outputs[:16]):self.store(z,24+j,True)
        for j,z in enumerate(outputs[16:]):self.store(z,FLAG+2*j)
        for j in range(16):self.ops.append((24+j,'size',j))
        for j in range(16):self.put(24+j,DROP[0])
        self.put(FLAG,KEEP[10])
        self.ops.append((FLAG+1,'test',0))
        self.n=1<<(self.top-1).bit_length()
        self.program=[]
        cur=0
        for addr,op,a in self.ops:
            skip=(addr-cur)%self.n
            if skip:self.program.append(('skip',skip))
            self.program.append((op,a))
            cur=(addr+(op!='test'))%self.n
        if cur:self.program.append(('skip',self.n-cur))
        return self
    def initial(self,a,b):
        c=[0]*self.n
        for j,x in enumerate(self.init):
            c[STATE+2*j:STATE+2*j+2]=[x,x]
        return layout(a,b)+[list(T(c))]+[[1] for _ in range(4)]
def compile_program(P):
    return Compiler(P).plan()
