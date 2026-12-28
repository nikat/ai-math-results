"""The same finite transducer runs on Python bits and on symbolic circuit wires.
Fields are little-endian. Words enter and leave the rings MSB first.
"""
from model import bits,slots,ring,queue,encode,stacks,num,val,ADD,add_input,refstep
from functools import reduce
from operator import or_,and_
from random import Random

def v(x,n=4):
    return tuple((x>>i)&1 for i in range(n))
def dec(t):
    return num(t[::-1])
def any1(xs):
    return reduce(or_,xs,0)
def eq(a,k):
    return reduce(and_,(x^(1-b) for x,b in zip(a,v(k,len(a)))),1)
def mux(b,x,y):
    return tuple((b&i)|((1^b)&j) if i is not j else i for i,j in zip(x,y))
def select(rows):
    # Exactly one selected row. Merge identical results and exploit complements.
    def column(c):
        if type(c[0]) is int and all(type(w) is int for w in c):
            ones=[b for b,w in zip(guards,c) if w]
            zeros=[b for b,w in zip(guards,c) if not w]
            return any1(ones) if len(ones)<=len(zeros) else 1^any1(zeros)
        groups={}
        for i,w in enumerate(c):
            key=w.n if hasattr(w,'n') else 2*w-1
            groups.setdefault(key,[]).append(i)
        if len(groups)==1:return c[0]
        return any1((1^any1(guards[i] for i in range(len(c)) if i not in inds)
                     if 2*len(inds)>len(c) else any1(guards[i] for i in inds)) & c[inds[0]]
                     for inds in groups.values() if not(type(c[inds[0]]) is int and c[inds[0]]==0))
    guards=[r[0] for r in rows]
    return tuple(column(col) for col in zip(*(r[1] for r in rows)))

EXEC,TURN,SORT,PAIR,TAIL,CHECK,GI,GJ,GT,GF,SI,SJ,ST,SF,DRAIN,LAST,ALIGN=range(17)
def init(P):
    if isinstance(P,list):
        if not P:raise ValueError("empty program")
        for op,*targets in P:
            if op not in range(8) or len(targets)!=(3 if op in (4,5) else 0 if op==7 else 1):raise ValueError("bad opcode or arity")
            if any(j not in range(len(P)) for j in targets):raise ValueError("bad address")
        return v(0,5)+v(1)+v(0)+v(0,3)+v(0,max(1,(len(P)-1).bit_length()))
    work,ops,acc=P
    assert len(work)>0 and len(ops)>0 and len(ops)%len(work)==0
    assert all(bit in (0,1) for bit in work) and all(op in range(8) for op in ops) and acc in range(4)
    return v(0,5)+v(1)+v(0)+v(0,3)+v(acc,2)+(0,)+tuple(work)+v(0,max(1,(len(ops)-1).bit_length()))

def transition(P,s,x,lookup=None):
    ph,p,last,flags,pc=s[:5],s[5:9],s[9:13],s[13:16],s[16:]
    done,hole,unmarked=flags
    m=[eq(ph,i) for i in range(17)]
    # x is the eight received bits in physical arrival order.
    normal=tuple(x[i] for i in (6,4,2,0))
    packed=(x[5]^x[7],0,x[1]^x[7],0)
    x=mux(m[GI]|m[GJ],packed,normal)
    end=eq(x,1)
    code=x[:3]
    empty=eq(code,0)
    flag=x[3]
    one=v(1)
    zero=v(0)
    if isinstance(P,list):
        # Execute one instruction during a sweep over the slots.
        if lookup is None:
            addr=[eq(pc,k) for k in range(len(P))]
            op=[any1(a for a,z in zip(addr,P) if z[0]==i) for i in range(8)]
            def target(j):
                return select([(a,v(k if z[0]==7 else z[min(len(z)-1,j+1)],len(pc)))
                               for k,(a,z) in enumerate(zip(addr,P)) if j==0 or z[0] in (4,5)]) if j==0 or any(z[0] in (4,5) for z in P) else pc
        else:
            op=lookup[:8]
            def target(j):return lookup[8+j*len(pc):8+(j+1)*len(pc)]
        push=any1(op[:4]) & empty
        pop=(op[4]&code[1]&(1^code[2])) | (op[5]&code[2]&(1^code[1]))
        change=(1^done)&(push|pop)
        repl=(op[1]|op[3],op[0]|op[1],op[2]|op[3])
        data=mux(change,repl,code)+(flag,)
        dest=mux(pop,mux(code[0],target(2),target(1)),target(0))
        halt=op[7]
    else:
        # Instruction lookup by a binary counter. The immutable table is compiled into the circuit.
        M=len(P[0])
        a,b,halt=pc[:3]
        work,ip=pc[3:3+M],pc[3+M:]
        addr=[eq(ip,i) for i in range(len(P[1]))]
        op=[any1(q for q,r in zip(addr,P[1]) if r==k) for k in range(8)]
        incip=select([(x,v((i+1)%len(addr),len(ip))) for i,x in enumerate(addr)])
        push_a,push_b=a&op[4],a&op[5]
        push=empty&(push_a|push_b)
        pop=a&((op[6]&code[1]&(1^code[2]))|(op[7]&code[2]&(1^code[1])))
        change=(1^done)&(push|pop)
        repl=(b&(push_a|push_b),push_a,push_b)
        data=mux(change,repl,code)+(flag,)
        store=op[2]|op[3]
        w=work[0]
        inc=op[1]&w
        y=(store&a)|((1^store)&w)
        stay=op[0]|op[1]
        na=(stay&(a^inc))|(store&b)|(pop&code[0])
        nb=(stay&(b^(a&inc)))|pop
        dest=(na,nb,op[3]&a)+work[1:]+(y,)+incip
    pc1=mux(m[EXEC]&(1^done)&(change|end),dest,pc)
    # Factored expressions for the data, the flags and the mode.
    ex,tu,so,pa,ta,ch,gi,gj,gt,gf,si,sj,st,sf,dr,la,al=m
    lf=last[3]
    finish=eq(last,0)&end
    inj=(1^lf)&flag
    grow=ch&(1^done)&(1^hole)
    shrink=ch&(1^done)&hole&(1^unmarked)
    ok=ch&(1^done)&hole&unmarked
    # End is nonempty. In a pair pass it flushes the final code.
    same=gi|(pa&(1^empty))|(sj&(1^inj))
    copy=so|gi|si|sj
    shift=pa&empty
    via=al|(ex&(1^change))
    replace=ex&change
    decpair=gj&(1^finish)
    setone=tu|so|ta|ch|gt|gf|si|st|(sj&inj)
    read=(x[0],x[2],last[0])
    send=tuple((same&u)|(via&y)|(replace&r)|(decpair&z)|c for u,y,r,z,c in
               zip(last,code,repl,read,(setone,st,0)))+(
          ((ex|al)&flag)|(lf&(gi|(pa&(end|flag))|(sj&done)))|(gj&(finish|last[2])),)
    buf=tuple(((copy|pa)&y)|(shift&u) for y,u in zip(code,last))+(
          ((copy|pa)&flag)|(pa&lf)|(gj&last[2]),)
    scan=pa&(1^end)
    both=pa|ta
    flags1=(((ex|both)&done)|(ex&change)|(sj&(done^lf))|
            (scan&((empty&(1^eq(last[:3],0)))|(lf&(1^flag)))),
            (both&hole)|((so|scan)&empty),(both&unmarked)|((so|scan)&(1^empty)&(1^flag)))
    # Encode the selected successor in five bits.
    pback=pa&(1^end)
    sback=sj&(1^end)
    again=gf|tu|(ch&done)
    trans=[(end&(ex|al),1),(again,2),(so|pback,3),(pa&end,4),(ta,5),
           (grow|(gj&(1^finish)),6),(gi,7),(gj&finish,8),(gt,9),(shrink,10),
           (si|sback,11),(sj&end,12),(st,13),(sf|dr,14),(dr&eq(x,6),1),(la|(al&(1^end)),16)]
    mode=tuple(any1(q for q,i in trans if i>>j&1) for j in range(5))
    return mode+send+buf+flags1+pc1+(grow,sf,la,ok&halt)

def outgoing(s):
    # Codes 6 (before the first filter) and 5 (before the second)
    # are raw bytes. Both are distinct from the usual padded encoding.
    data=tuple(t for b in reversed(s[5:9]) for t in (b,0))
    return mux(eq(s[:5],LAST),tuple(bits(5,8)),
               mux(eq(s[:5],SF),tuple(bits(6,8)),data))
