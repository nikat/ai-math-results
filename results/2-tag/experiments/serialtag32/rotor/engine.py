"""Active pulses and the physical data interface. No stack operations here."""
from tag import T
from model import ring,queue,encode
from machine import *
def fire(blocks,mask):
    if not mask:return 0
    q=sum(sum(a) for i,a in enumerate(blocks) if mask>>i&1)&1
    p=0
    for i,a in enumerate(blocks):
        if mask>>i&1:
            b=[]
            for x in a:
                p^=x
                b.append(1^p^q)
            blocks[i]=b
        elif p:
            blocks[i]=[v for v in a for _ in (0,1)] if q else [1]*sum(a)
            assert blocks[i]
        elif q:blocks[i]=[v^1 for v in a]
    assert p==q
    return q

def layout(a,b):
    A,B=ring(encode(a,b))
    U=list(T(A))
    return [[0],[0],[0],[0]+U[:-1],U[-1:],list(T(B))]
def unpack(w):
    return list(T(w[3][1:]+w[4])),list(T(w[5]))

def size_masks(t,g,f,b):
    return [1^g^b,1,g^f,b,b,1,0,1,b,1^t^g^f^b,0,0,0,1^t^g^f^b,b,0]
# c = q XOR the prefix after B. The fourth command has c=b.
FRONT=(0,5,0,20,0,0,16,0,0,0,6,3,5,1,0,0)
def resize(w,t,g,f,b):
    k=w[3][0]
    assert w[:3]==[[t]]*3 and (not (g|f|b) or k==0) and w[4]==[0],(w,t,g,f,b)
    assert sum((g,f,b))<=1
    cmds=size_masks(t,g,f,b)
    for i,(m,c) in enumerate(zip(FRONT,cmds)):
        pre=sum(sum(a) for j,a in enumerate(w) if m>>j&1)%2
        assert pre==(g^b if i==3 else 0),(i,pre,cmds)
        y=w+[[c]]
        q=fire(y,m|64)
        w[:]=y[:6]
        if i==3:assert q==g
    assert w[:3]==[[t^g^f]]*3 and w[3][0]==(k^f) and w[4]==[0],(t,g,f,b,w)
def exchange(w,r):
    # Choose the rear parity 1 xor r.
    s=w+[[1^r]]
    k=w[3][0]
    q=fire(s,56|64)
    w[:]=s[:6]
    return 1^q^r^k
def step(P,s,w):
    send=outgoing(s)
    inp=[exchange(w,r) for r in send]
    z=transition(P,s,inp)
    g,f,b,h=z[-4:]
    t=w[0][0]
    resize(w,t,g,f,b)
    return z[:-4],h
def trial(P,a,b,limit=100000,debug=False):
    s=init(P)
    w=layout(a,b)
    visits=[0]*17
    pc=0
    for k in range(limit):
        mode=dec(s[:5])
        visits[mode]+=1
        if debug:
            A,B=unpack(w)
            print(k,mode,dec(s[16:]),num(outgoing(s)),w[3][0],w[4],list(map(num,[A[i:i+8] for i in range(0,len(A),8)])),list(map(num,[B[i:i+8] for i in range(0,len(B),8)])))
        if mode==EXEC and not s[13] and dec(s[5:9])==1:
            pc,a,b=refstep(P,pc,a,b)
        s,h=step(P,s,w)
        if dec(s[:5])==EXEC and not s[13] and dec(s[5:9])==1:
            A,B=unpack(w)
            z=queue(A,B)
            assert not any(z[1::2])
            assert dec(s[16:])==pc and stacks(z)==(a,b),(s,pc,z,slots(z),a,b)
            assert len(z)//32<len(a)+len(b)+2<len(z)//8
            assert z[::8]==[int(3*len(z)//32<=i<len(z)//8-1) for i in range(len(z)//8)]
            assert bool(h)==(P[pc][0]==7)
        if h:return a,b,visits
    raise TimeoutError
BOTH=[(0,1),(1,2),(4,3,3,3),(4,4,4,4),(7,)]
