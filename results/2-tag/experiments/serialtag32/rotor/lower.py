"""A family of distinguishable two-stack programs for the length lower bound."""
from model import bits,refstep
from machine import init
from itertools import product

def emit(k,f):
    """Write all 2**k words f(i) above the original data. Begin and end with B empty."""
    N=1<<k
    assert k>0 and len(f)==N and all(0<=v<N for v in f)
    p=[]
    def add(row):
        p.append(row)
        return len(p)-1
    start=add(None)
    halt=add((7,))
    # Discard the wrapped zero counter.
    cleanup=halt
    for _ in range(k):cleanup=add((4,halt,cleanup,cleanup))
    root=add(None)
    # During restoration the auxiliary stack supplies the least significant bit first.
    nxt=[root,cleanup]
    for _ in range(k):
        current=[]
        for carry in (0,1):
            branches=[add(((d+carry)%2,nxt[(d+carry)//2])) for d in (0,1)]
            current.append(add((5,halt,*branches)))
        nxt=current
    # A shared prefix trie in reverse. Push the rightmost bit of each word first.
    write={():nxt[1]}
    for depth in range(1,k+1):
        for w in product(range(2),repeat=depth):
            write[w]=add((w[-1],write[w[:-1]]))
    # Read the counter from the most significant end and save all bits on B.
    layer=[write[tuple(bits(z,k))] for z in f]
    for depth in range(k):
        parent=[]
        for i in range(0,len(layer),2):
            left=add((2,layer[i]))
            right=add((3,layer[i+1]))
            row=(4,halt,left,right)
            if depth==k-1:
                p[root]=row
                parent.append(root)
            else:parent.append(add(row))
        layer=parent
    head=root
    for _ in range(k-1):head=add((0,head))
    p[start]=(0,head)
    assert len(p)==5*N-4+8*k
    init(p)
    return p

def check(k,f,a):
    p=emit(k,f)
    pc=0
    x,y=list(a),[]
    for i in range((1<<k)*(5*k+1)+2*k+1):
        if p[pc][0]==7:break
        pc,x,y=refstep(p,pc,x,y)
    else:raise AssertionError('step limit')
    expected=[d for z in reversed(f) for d in bits(z,k)]+list(a)
    assert not y and x==expected and i==(5*(1<<k)+2)*k
    return tuple(x)
if __name__=='__main__':
    for k in (1,2):
        n=1<<k
        out={check(k,f,a) for f in product(range(n),repeat=n) for a in product(range(2),repeat=3)}
        assert len(out)==n**n*8
        print('lower bound family',k,'address bits',5*n-4+8*k,'rows',len(out),'distinct outputs')
    for k in range(3,9):
        check(k,[(17*i+3)%(1<<k) for i in range(1<<k)],[0,1,1])
    print('counter restoration and output checks through width 8 OK')
