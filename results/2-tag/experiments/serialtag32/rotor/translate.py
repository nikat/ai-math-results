"""Translate a finite two-stack program to cyclic microcode, without a jump opcode."""
from random import Random
NOP,INC,OUT,TEST,PUSH_A,PUSH_B,POP_A,POP_B=range(8)
ONE,SINK,TOP,PRESENT,MISS,ZERO=range(6)

def translate(program):
    n=len(program)
    if n==0:raise ValueError('empty program')
    for op,*targets in program:
        if not (op in range(8) and len(targets)==(3 if op in (4,5) else 0 if op==7 else 1)
                and all(k in range(n) for k in targets)):
            raise ValueError((op,targets))
    m=1<<(6+2*n-1).bit_length()
    work=[0]*m
    cur=lambda i:6+i
    nxt=lambda i:6+n+i
    work[ONE]=work[cur(0)]=1
    code=[]
    def emit(op,i=None):
        if i is not None:code.extend([NOP]*((i-len(code))%m))
        code.append(op)
    def xor(dst,*src):
        for j in src:emit(INC,j)
        emit(OUT,dst)
        emit(OUT,SINK)
    for i,(op,*t) in enumerate(program):
        if op<4:
            emit(INC,cur(i))
            if op&1:
                emit(INC,ONE);emit(INC,ONE)
            emit(PUSH_A+op//2)
        if op in (4,5):
            emit(INC,cur(i));emit(POP_A+op-4)
            emit(OUT,TOP);emit(OUT,PRESENT)
            xor(MISS,cur(i),PRESENT)
            xor(ZERO,PRESENT,TOP)
            for dst,z in zip(t,[MISS,ZERO,TOP]):xor(nxt(dst),nxt(dst),z)
        elif op==7:
            emit(INC,cur(i));emit(TEST,SINK)
        else:xor(nxt(t[0]),nxt(t[0]),cur(i))
    for i in range(n):
        xor(cur(i),nxt(i))
        emit(OUT,nxt(i)) # V is zero
    code.extend([NOP]*((1<<(len(code)-1).bit_length())-len(code)))
    return work,code,0

def simulate(w,ops,acc,stacks):
    w=w[:]
    stacks=[s[:] for s in stacks]
    for j,op in enumerate(ops):
        i=j%len(w)
        if op==INC:acc=(acc+w[i])%4
        elif op in (OUT,TEST):
            w[i]=acc%2
            if op==TEST and acc%2:return w,acc,stacks,True
            acc//=2
        elif op>=4:
            stack=stacks[op%2]
            if op<6:
                if acc%2:stack.insert(0,acc//2)
                acc=0
            else:acc=2+stack.pop(0) if acc%2 and stack else 0
    return w,acc,stacks,False

def verify():
    rng=Random(32)
    count=0
    for n in range(1,10):
        for _ in range(20):
            p=[]
            for j in range(n):
                op=rng.randrange(8)
                p.append((op,)+tuple(rng.randrange(n) for k in range(3 if op in (4,5) else 0 if op==7 else 1)))
            w,ops,acc=translate(p)
            for index,(op,*args) in enumerate(p):
                for z in ([],[0],[1,0]):
                    w[6:6+n]=[int(i==index) for i in range(n)]
                    start=[z[:],z[:]]
                    w1,a1,s1,done=simulate(w,ops,acc,start)
                    assert done==(op==7)
                    choice=0
                    if op<4:start[op//2].insert(0,op%2)
                    if op in (4,5) and z:choice=1+start[op-4].pop(0)
                    assert s1==start
                    if not done:
                        assert a1==0 and w1[ONE]==1
                        assert w1[6:6+n]==[int(i==args[choice]) for i in range(n)]
                        assert not any(w1[6+n:])
                    count+=1
    print(count,'source steps checked against one full instruction cycle or an earlier TEST')
if __name__=='__main__':verify()
