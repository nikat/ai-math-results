"""Serial 2-tag. One byte is one letter ID."""
from collections import deque
from pathlib import Path

def rules():
    r={}
    def put(a,*w):
        assert a not in r
        r[a]=tuple(w)
    e='_'
    put(e)
    put('R','R','X')
    put('T','L','X')
    put('X',e,'D',e)
    put('D','R','L')
    put('L',e,'T',e)
    for i in (0,1):
        x,y=str(i),str(1-i)
        for k,l,h in [('P','wP0','wP1'),('A','a'+x,'b'+x)]:
            put('s'+k+x,'l'+k+x,e)
            put('l'+k+x,*([e]*(i if k=='P' else 0)),l,h)
        put('wP'+x,'sP'+x,'xP'+x)
        put('xP'+x,'dP'+x,'dP'+x)
        put('dP'+x,'lP'+x,'lP'+x)
        put('a'+x,'sA'+x,'xA'+x)
        put('b'+x,'sA'+x,'xB'+x)
        put('xA'+x,*([e]*i),'dA1','dA0')
        put('xB'+x,'dA'+x,'dG'+x)
        put('dG'+x,*(['lA1','lA1',e,'lA1'] if i else [e,'lA0',e,'lA0']))
        put('dA'+x,'lA'+x,'lA'+y)
    assert len(r)==len(set(r.values()))==32 and max(map(len,r.values()))==4
    assert set().union(*r.values())<=r.keys()
    return r
R=rules()
LETTERS=tuple(R)
ID={s:i for i,s in enumerate(R)}
TABLE=[bytes(ID[x] for x in rhs) for rhs in R.values()]

def tsv():
    return 'id\tletter\tappend_names\tappend_ids\n'+''.join(
        f'{i}\t{s}\t{" ".join(R[s])}\t{" ".join(map(str,TABLE[i]))}\n'
        for i,s in enumerate(R))

def T(v):
    # Subset transform on a power-of-two list. Self-inverse.
    n=len(v)
    assert n and n&(n-1)==0
    w=bytearray(v)
    b=1
    while b<n:
        for j in range(0,n,2*b):
            for i in range(j,j+b):
                w[i]^=w[i+b]
        b*=2
    return w

MARK=bytes([ID['L'],ID['X']])

def serial(y,ds,blocks,h=0,phase='L'):
    """Blocks are physical words, one per address, in decreasing d order."""
    assert len(ds)==len(blocks) and list(ds)==sorted(set(ds),reverse=True)
    assert 0<=min(ds) and max(ds)<len(y)
    assert phase in ('L','W')
    w=bytearray([ID['T' if h else 'R'],0 if h else ID['X']])
    def cell(b,v):
        if phase=='L':w.extend((ID['l'+b+str(v)],0))
        elif b=='P':
            if v:w.append(0)
            w.extend((ID['wP0'],ID['wP1']))
        else:w.extend(ID[a+str(v)] for a in 'ab')
    at={d:i for i,d in enumerate(ds)}
    for j,z in enumerate(T(y)):
        cell('P',z)
        i=at.get(len(y)-1-j)
        if i is not None:
            for v in blocks[i]:cell('A',v)
    return bytes(w)

def frame_blocks(w):
    assert w[:2]==MARK and len(w)%2==0
    rings=[]
    prev=False
    for letter in w[2::2]:
        s=LETTERS[letter]
        assert s in ('sA0','sA1','sP0','sP1')
        if s.startswith('sA'):
            if not prev:rings.append([])
            rings[-1].append(int(s[-1]))
            prev=True
        else:prev=False
    return rings

def read_frame(w):
    blocks=frame_blocks(w)
    assert len(blocks)==11
    a,b=T(blocks[3][1:]+blocks[4]),T(blocks[5])
    assert len(a)==len(b)
    return bytearray(x^y for x,y in zip(a,b))+b

def literal(w,limit=2000000):
    q=deque(w)
    reports=[]
    used=[0]*len(R)
    n=0
    while len(q)>=2 and n<limit:
        a=q.popleft()
        b=q.popleft()
        if a==MARK[0] and b==MARK[1]:reports.append((n,bytes([a,b])+bytes(q)))
        q.extend(TABLE[a])
        used[a]+=1
        n+=1
    return n,bytes(q),reports,used

if __name__=='__main__':Path('SerialTag32.tsv').write_text(tsv())
