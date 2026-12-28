"""Compile a finite circuit into one deterministic stream on SerialTag-32."""
from build import *
class Bit(Wire):
    def __invert__(self):return Bit(self.g,-self.n)
    def __xor__(self,b):
        return self.g.combine(self,self.g.bit(b),True)
    __rxor__=__xor__
class Net(Graph):
    def fresh(self):return Bit(self,super().fresh().n)
    def bit(self,b):return b if isinstance(b,Bit) else Bit(self,2*b-1)
    def union(self,x,y):return self.combine(x,self.bit(y),False)
    def combine(self,x,y,xor):
        a,b=sorted((x.n,y.n))
        if xor:
            if a==-b:return self.bit(1)
            if a==b:return self.bit(0)
            sign=1 if a*b>0 else -1
            a,b=sorted((abs(a),abs(b)))
            if a==1:return Bit(self,-sign*b)
        else:
            if a==1 or b==1 or a==-b:return self.bit(1)
            if a==-1 or a==b:return Bit(self,b)
            if b==-1:return Bit(self,a)
            sign=-1
        key=(a,b,xor)
        if key not in self.ids:
            self.ids[key]=len(self.nodes)
            self.nodes.append(key)
        return Bit(self,sign*self.ids[key])

def truth(a,b,xor):
    return sum(((i^j) if xor else int(not ((i^(a<0))|(j^(b<0)))))<<(2*i+j)
               for i in (0,1) for j in (0,1))

def folds(g,env,outputs):
    """Each record loads a positive wire then folds binary functions into it."""
    roots={abs(w) for w in outputs if abs(w)>1}
    uses=Counter()
    order=[]
    seen=set(env)
    def need(k):
        uses[k]+=1
        if k not in seen:
            seen.add(k)
            a,b,xor=g.nodes[k]
            need(abs(a));need(abs(b));order.append(k)
    for k in dict.fromkeys(abs(w) for w in outputs if abs(w)>1):need(k)
    depth={k:0 for k in env}
    ops={}
    for k in order:
        a,b,xor=g.nodes[k]
        def can(x):return abs(x) in ops and uses[abs(x)]==1 and abs(x) not in roots
        if can(b) and (not can(a) or depth[abs(a)]<depth[abs(b)]):a,b=b,a
        first=ops.pop(abs(a)) if can(a) else [(abs(a),10)]
        first.append((abs(b),truth(a,b,xor)))
        ops[k]=first
        depth[k]=len(first)
    return ops,roots
def rev(j):return (j&9)|((j&2)<<1)|((j&4)>>1)
def sorted_seq(seq,env,cursor,n):
    # A consecutive group of AND gates (with input polarities), or XOR gates.
    # Keep a previously computed prefix fixed and sort the other arguments.
    j=1
    v=[]
    while j<len(seq):
        x,f=seq[j]
        stop=j+1
        while stop<len(seq) and seq[stop][1] in ((6,) if f==6 else (4,8)):
            stop+=1
        if f==6:
            group=[(z,False) for z,_ in seq[(0 if j==1 else j):stop]]
        else:
            assert f in (1,2,4,8)
            group=[(z,op in (1,4)) for z,op in seq[j:stop]]
            if j==1:group.append((seq[0][0],f in (1,2)))
        group.sort(key=lambda r:(env[r[0]]-cursor)%n)
        if j==1:
            z,minus=group.pop(0)
            v.append((z,10))
        else:minus=f in (1,2)
        for z,negative in group:
            v.append((z,6 if f==6 else 1<<((0 if minus else 2)+(0 if negative else 1))))
            minus=False
        cursor=(env[v[-1][0]]+1)%n
        j=stop
    return v
class NoSpace(Exception):pass
class Compact(Compiler):
    def __init__(self,P,n):
        self.P=P;self.n=n;self.top=n
        self.g=g=Net()
        self.init=init(P)+(0,0)
        self.s=tuple(g.fresh() for _ in self.init)
        self.env={w.n:STATE+2*i for i,w in enumerate(self.s)}
        self.ops=[]
        self.cursor=0
        self.distance=0
        self.stats=[];self.junk=set();self.singles=False
        self.slots=set(range(1,24,3))|set(range(24,42,2))|set(range(44,n,2))
        self.peak=0
        if set(self.env.values())-self.slots:raise NoSpace
    def flush(self,addr):
        stop=(addr-self.cursor)%self.n
        for i in sorted(list(self.junk),key=lambda i:(i-self.cursor)%self.n):
            if (i-self.cursor)%self.n>=stop:break
            self.junk.remove(i)
            self.basic(i,DROP[12])
            stop=(addr-self.cursor)%self.n
        assert addr not in self.junk,(addr,self.junk)
    def put(self,addr,code):
        self.flush(addr)
        self.basic(addr,code)
    def basic(self,addr,code):
        self.distance+=(addr-self.cursor)%self.n+1
        self.cursor=(addr+1)%self.n
        super().put(addr,code)
    def plain(self,addr,op,j):
        self.flush(addr)
        self.distance+=(addr-self.cursor)%self.n+(op!='test')
        self.cursor=(addr+(op!='test'))%self.n
        self.ops.append((addr,op,j))
    def network(self,outputs,retain):
        ops,roots=folds(self.g,self.env,outputs)
        if self.style:
            ordered={}
            def get(k):
                if k in ordered or k not in ops:return
                for x,j in ops[k]:get(x)
                ordered[k]=ops[k]
            seq=outputs
            if not retain:
                seq={1:outputs,2:outputs[33:]+outputs[17:33]+outputs[:17],
                    3:outputs[33:]+outputs[22:33]+outputs[17:22]+outputs[:17],
                    4:outputs[::-1],5:outputs[17:]+outputs[:17],6:outputs[22:33]+outputs[33:]+outputs[17:22]+outputs[:17]}[self.style]
            for x in seq:get(abs(x))
            ops=ordered
        refs=Counter(k for chain in ops.values() for k,j in chain)
        protect=roots|retain
        single=self.singles=not retain
        if single:
            self.junk.update(z+1 for z in self.env.values())
            free=(set(range(42))|set(range(44,self.n)))-set(self.env.values())
        else:free=self.slots-set(self.env.values())
        for k in list(self.env):
            if k not in protect and not refs[k]:
                self.put(self.env[k],DROP[0]);free.add(self.env.pop(k))
        start=self.distance
        total=len(ops)
        while ops:
            self.peak=max(self.peak,len(self.env))
            best=None
            for idx,(k,seq) in enumerate(ops.items()):
                if not all(x in self.env for x,j in seq):continue
                opts=[seq]
                (a,_),(b,v)=seq[:2]
                opts.append([(b,10),(a,rev(v))]+seq[2:])
                if len(seq)>2:opts.append(sorted_seq(seq,self.env,self.cursor,self.n))
                for instr in opts:
                    count=Counter()
                    avail=free.copy()
                    p=self.cursor;cost=0;course=[]
                    for x,j in instr:
                        pos=self.env[x]
                        last=x not in protect and count[x]+1==refs[x]
                        count[x]+=1
                        cost+=(pos-p)%self.n+1+(last and not single)
                        p=(pos+1+(last and not single))%self.n
                        if last:avail.add(pos)
                        course.append((x,j,last))
                    if not avail:continue
                    if single:
                        skip=10000
                        dest=None
                        for z in avail:
                            dz=(z-p)%self.n
                            if z+1 not in avail:continue
                            pen=self.edge*(int(z-1 in avail)+int(z+2 not in avail))
                            if dz+pen>=skip:continue
                            if any(i in self.junk and cost+dz+i-z==(i-self.cursor)%self.n for i in (z,z+1)): continue
                            skip=dz+pen;dest=z
                        if dest is None:continue
                    else:dest=min(avail,key=lambda s:(s-p)%self.n)
                    cost+=(dest-p)%self.n+2
                    rank=(cost+self.bias*(len(free)-len(avail))+self.order*idx,cost,idx)
                    if best is None or rank<best[0]:best=(rank,k,course,dest)
            if best is None:raise NoSpace
            rank,k,course,dest=best
            for x,j,last in course:
                self.put(self.env[x],(DROP if last else KEEP)[j])
                refs[x]-=1
                if last:
                    assert not refs[x]
                    if not single:self.put(self.env[x]+1,DROP[12])
                    free.add(self.env.pop(x))
            free.remove(dest)
            self.write(dest)
            if single:self.junk.add(dest+1)
            self.env[k]=dest
            del ops[k]
        assert set(self.env)==protect
        self.stats.append((total,self.distance-start,len(protect)))
    def output(self,values,singles,retain):
        start=self.distance
        parity=Counter(abs(x) for x in values[:singles] if abs(x)>1)
        inv=sum(x<0 if abs(x)>1 else x>0 for x in values[:singles])%2
        self.put(PAR,DROP[5 if inv else 10])
        for z in sorted((self.env[k] for k,v in parity.items() if v%2),key=lambda a:(a-PAR)%self.n):
            self.put(z,KEEP[6])
        self.write(PAR,True)
        refs=Counter(abs(x) for x in values if abs(x)>1)
        todo={((3*j if retain else 24+j) if j<singles else FLAG+2*(j-singles)):(x,j<singles)
              for j,x in enumerate(values) if x!=-1}
        occupied=set()
        while todo:
            best=None
            pos=set(self.env.values())
            if retain:pos|={z+1 for z in pos}
            for d,(x,single) in todo.items():
                if (pos|self.junk|occupied)&{d,d+1}:continue
                # An earlier single port must not be blocked by this write.
                if d-1 in todo and todo[d-1][1]:continue
                u=d if x==1 else self.env[abs(x)]
                score=(u-self.cursor)%self.n+1+(d-u-1)%self.n
                score+=45*(x==1)
                rank=(score,d)
                if best is None or rank<best:best=rank
            if best is None:
                if self.junk:
                    for z in sorted(list(self.junk),key=lambda z:(z-self.cursor)%self.n):
                        self.junk.remove(z)
                        self.put(z,DROP[12])
                    continue
                blocked={i for d in todo for i in (d,d+1)}
                h=min((k for k,z in self.env.items() if z in blocked and k not in retain),
                      key=lambda k:(self.env[k]-self.cursor)%self.n,default=None)
                if h is None:raise NoSpace
                free=set(range(self.n))-occupied-blocked-pos-{PAR,PAR+1}
                self.put(self.env[h],DROP[10])
                if retain:self.put(self.env[h]+1,DROP[12])
                safe=[z for z in free if z+1 in free]
                if not safe:raise NoSpace
                z=min(safe,key=lambda z:(z-self.cursor)%self.n)
                self.write(z,not retain)
                self.env[h]=z
                continue
            dst=best[1]
            x,single=todo.pop(dst)
            if x==1:self.put(dst,KEEP[15])
            else:
                k=abs(x);refs[k]-=1
                last=k not in retain and not refs[k]
                self.put(self.env[k],(DROP if last else KEEP)[10 if x>0 else 5])
                if last:
                    old=self.env.pop(k)
                    if retain:self.put(old+1,DROP[12])
            self.write(dst)
            occupied.add(dst)
            if single:self.junk.add(dst+1)
            else:occupied.add(dst+1)
        for t in sorted(list(self.junk),key=lambda z:(z-self.cursor)%self.n):
            self.junk.remove(t)
            self.put(t,DROP[12])
        assert set(self.env)==retain and not self.junk
        self.stats.append(("out",self.distance-start,len(values)))
    def plan(self,bias,order,edge=0,style=0):
        self.edge=edge;self.style=style
        self.bias=bias;self.order=order
        s=self.s[:-2]
        k,t=self.s[-2:]
        g=self.g
        sent=outgoing(s)
        raw=[g.fresh() for _ in range(8)]
        inputs=[]
        before=k
        for r,e in zip(sent,raw):
            inputs.append(e^k^r)
            k=k^e
        t=t^before^k
        result=transition(self.P,s,inputs)
        grow,fa,fb,flag=result[-4:]
        cmds=size_masks(t,grow,fa,fb)
        nxt=result[:-4]+(k^fa,t^grow^fa)
        keys=lambda v:[g.bit(w).n for w in v]
        retain=set(self.env)
        self.network(keys(sent),retain)
        self.output(keys(sent),8,retain)
        for j,w in enumerate(raw):
            self.plain(3*j,'data',0)
            self.write(3*j+1)
            self.env[w.n]=3*j+1
        outputs=keys(tuple(cmds)+(flag,)+nxt)
        self.network(outputs,set())
        self.output(outputs,16,set())
        for j in range(16):self.plain(24+j,'size',j)
        for j in range(16):self.put(24+j,DROP[0])
        self.put(FLAG,KEEP[10])
        self.plain(FLAG+1,'test',0)
        self.finish()
        return self
    def finish(self):
        self.program=[]
        # Certain zero cells can be traversed in pairs, using two '0' pulses.
        unknown=set(range(STATE,STATE+2*len(self.init)))|{PAR}
        cur=0
        def emit(op,n):
            if n:
                if self.program and self.program[-1][0]==op:
                    n+=self.program.pop()[1]
                self.program.append((op,n))
        def advance(addr):
            nonlocal cur
            while cur!=addr:
                nxt=(cur+1)%self.n
                if nxt!=addr and cur not in unknown and nxt not in unknown:
                    emit('blank',2)
                    cur=(nxt+1)%self.n
                else:
                    if cur not in unknown:self.program.append(('code','0f'))
                    else:emit('skip',1)
                    cur=nxt
        for addr,op,a in self.ops:
            advance(addr)
            if op=='data' or (op=='code' and a in DROP):
                unknown.discard(addr)
            elif op=='size' or (op=='code' and a in (WRITE1,WRITE2)):
                if op=='code':assert addr not in unknown,(addr,op,a)
                unknown.add(addr)
            elif op=='test':
                assert addr==FLAG+1
                unknown.discard(FLAG)
                unknown.discard(FLAG+1)
            else:assert op=='code' and a in KEEP
            self.program.append((op,a))
            cur=(addr+(op!='test'))%self.n
        advance(0)
        assert unknown<=set(range(STATE,STATE+2*len(self.init)))|{PAR}
def compact(P):
    # The reference compiler supplies a fallback. See uniform.py for the program-length bound.
    from invert import invert
    opts=(65,5,52,3) if isinstance(P,list) else (37,13,44,3)
    n=1<<(STATE+2*(len(init(P))+2)-1).bit_length()
    for capacity in (n,2*n):
        try:return invert(Compact(P,capacity).plan(*opts))
        except NoSpace:pass
    return compile_program(P)
