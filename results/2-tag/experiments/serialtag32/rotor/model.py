"""Independent macroscopic semantics and the two-stack encoding."""
from tag import T

def bits(x,n=4):
    return [(x>>i)&1 for i in reversed(range(n))]

def num(v):
    a=0
    for x in v: a=2*a+x
    return a

def slots(z):
    return [num(z[j:j+8:2]) for j in range(0,len(z),8)]

def cell(n):
    return [t for b in bits(n) for t in (b,0)]

def ring(z):
    a,b=z[:len(z)//2],z[len(z)//2:]
    return [x^y for x,y in zip(a,b)], list(b)

def queue(A,B):
    assert len(A)==len(B)
    return [x^y for x,y in zip(A,B)]+list(B)

def encode(a,b):
    data=[2+x for x in a]+[4+x for x in b]+[6,1]
    n=len(data)
    c=1<<n.bit_length()
    s=[0]*(c-n)+data
    for i in range(c-c//4,c-1): s[i]|=8
    return [b for v in s for b in cell(v)]

def stacks(z):
    s=slots(z)
    assert s[-1]==1 and s[-2]&7==6 and all((v&7) in (0,2,3,4,5) for v in s[:-2])
    return tuple([v&1 for v in s if v&6==2*i] for i in (1,2))

def val(a):
    return sum(x<<i for i,x in enumerate(a))

ADD=[(4,10,2,3),(4,11,4,5),(4,10,6,7),(4,10,7,8),
     (4,10,7,8),(4,10,8,9),(2,0),(3,0),(2,1),(3,1),
     (5,14,12,13),(3,10),(0,10),(1,10),(7,)]

def add_input(x,y):
    return [z for i in range(max(x.bit_length(),y.bit_length())) for z in ((x>>i)&1,(y>>i)&1)]

def refstep(prog,pc,a,b):
    op,*args=prog[pc]
    if op==7: return pc,a,b
    stacks=[a[:],b[:]]
    if op<4: stacks[op//2].insert(0,op%2)
    which=0
    if op in (4,5) and stacks[op-4]: which=1+stacks[op-4].pop(0)
    return args[which],*stacks
