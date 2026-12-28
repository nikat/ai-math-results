"""Literal checks for the SerialTag-32 manuscript. Run with Python assertions enabled."""
from pathlib import Path
from itertools import product
import sys
HERE=Path(__file__).resolve().parent
BASE=HERE/"rotor"
if not BASE.is_dir():BASE=HERE.parents[2]/"experiments"/"serialtag32"/"rotor"
sys.path.insert(0,str(BASE))
from tag import T,tsv,serial,literal,LETTERS
from codes import KEEP,DROP,tail_mask
from engine import FRONT,size_masks

def physical(B,mask):
    # Force one active W tick with the selected mask. Do all ordinary steps.
    m=len(B)
    a=[1-(mask>>j&1) for j in range(m)]+[0]*(15-m)+[1]
    Y=T([i^j for i,j in zip(a,[0]+a)])
    w=serial(Y,list(range(15,15-m,-1)),B,phase='W')
    for _ in range(4):
        steps,w,reports,counts=literal(w,(len(w)+1)//2)
        assert not reports
    ans=[];new=True
    for s in map(LETTERS.__getitem__,w[2:]):
        if s.startswith('a'):
            if new:ans.append([])
            ans[-1].append(int(s[1]));new=False
        elif not s.startswith('b'):new=True
    q=w[0]==2
    assert len(ans)==m and serial(Y[1:]+Y[:1],list(range(15,15-m,-1)),ans,int(q),'W')==w
    return ans,int(q)

def S(a):return [[1],[1]*(1+a),[1],[1]]

def run(D,x,w):
    b=[[x]]+D
    for i,c in enumerate(w):
        b,q=physical(b,(tail_mask(c)>>6)|(i==0))
        if i and tail_mask(c) in (128,896):assert not q
    return b[1:],b[0][0]

def paper_tables():
    """Check the literal rules, both code columns, size masks and adder in main.tex."""
    import re
    from tag import R
    from model import ADD
    src=(HERE/'main.tex').read_text(encoding='utf-8')
    table=src.split(r'\label{sec:rules}',1)[1].split(r'\end{tabular}',1)[0]
    tokens=re.findall(r'\\tx\{([^}]*)\}',table.split(r'\midrule',1)[1].replace(
        r'\(\varepsilon\)',r'\tx{}'))
    assert len(tokens)==64
    rules={lhs.replace('E','_'):rhs.replace('E','_').split()
           for lhs,rhs in zip(tokens[::2],tokens[1::2])}
    assert rules=={k:list(v) for k,v in R.items()}
    table=src.split(r'\label{sec:acc}',1)[1].split(r'\end{tabular}',1)[0]
    for i in range(8):
        line=next(a for a in table.splitlines() if a.startswith(str(i)+'&'))
        assert re.findall(r'\\tx\{([0-9a-f]+)\}',line)==[KEEP[i],DROP[i],KEEP[i+8],DROP[i+8]]
        assert '&'+str(i+8)+'&' in line
    line=next(a for a in src.splitlines() if a.startswith('Mask&'))
    assert tuple(map(int,re.findall('[0-9]+',line)))==FRONT
    line=next(a for a in src.splitlines() if a.startswith('Bit&'))
    terms=line.rstrip('\\').split('&')[1:]
    for t in (0,1):
        for g,f,u in ((0,0,0),(1,0,0),(0,1,0),(0,0,1)):
            bits={'0':0,'1':1,'g':g,'f':f,'u':u,'z':1^t^g^f^u}
            values=[]
            for expr in terms:
                bit=0
                plain=expr.replace(r'\(','').replace(r'\)','')
                for term in plain.split(r'\oplus'):
                    bit^=bits[term.strip()]
                values.append(bit)
            assert values==size_masks(t,g,f,u)
    table=src.split(r'\label{sec:examples}' ,1)[1].split(r'\end{tabular}',1)[0]
    adder={}
    for line in table.splitlines():
        if not re.match('[0-4]&',line):continue
        fields=line.rstrip('\\').split('&')
        assert len(fields)==9
        for i in (0,3,6):
            idx,op,targets=fields[i:i+3]
            op=op.replace(r'\(','').replace(r'\)','').replace('{+}','+')
            num=['A+0','A+1','B+0','B+1','A?','B?','jump','halt'].index(op)
            adder[int(idx)]=(num,*(map(int,targets.split(',')) if targets else []))
    assert adder==dict(enumerate(ADD))
    print("Paper matches 32 productions, 32 control words, 16 masks with bit expressions and 15 addition rows")


def checked_frame(w):
    """The strict decoder on the supplied examples, independent of their source code."""
    assert w[:2]==bytes([LETTERS.index('L'),LETTERS.index('X')]) and len(w)%2==0
    blocks=[]
    prev=False
    for u,v in zip(w[2::2],w[3::2]):
        a,b=LETTERS[u],LETTERS[v]
        if a in ('sP0','sP1'):
            assert b=='xP'+a[-1]
            prev=False
        else:
            assert a in ('sA0','sA1') and b in ('xA'+a[-1],'xB'+a[-1])
            if not prev:blocks.append([])
            blocks[-1].append(int(a[-1]))
            prev=True
    assert len(blocks)==11 and len(blocks[4])==1
    x=T(blocks[3][1:]+blocks[4])
    y=T(blocks[5])
    assert len(x)==len(y)
    z=[i^j for i,j in zip(x,y)]+list(y)
    assert not any(z[1::2])
    assert len(z)>=32 and len(z)%8==0
    slots=[sum(z[i+2*j]<<(3-j) for j in range(4)) for i in range(0,len(z),8)]
    C=len(slots)
    assert C>=4 and C&(C-1)==0
    assert [a>>3 for a in slots]==[0]*(3*C//4)+[1]*(C//4-1)+[0]
    codes=[a&7 for a in slots]
    assert codes[-2:]==[6,1]
    live=[a for a in codes[:-2] if a]
    assert C//4<len(live)+2<C and codes[:-2]==[0]*(C-2-len(live))+live
    assert all(a in (2,3,4,5) for a in live)
    return tuple(''.join(str(a%2) for a in live if a//2==i) for i in (1,2))


def decode(word):
    """Return the two top-first words or None if there is no well-formed report."""
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    if not isinstance(word,(bytes,bytearray)):
        return None
    if not word.startswith(bytes([LETTERS.index('L'),LETTERS.index('X')])):
        return None
    try:
        return checked_frame(word)
    except (AssertionError,IndexError,ValueError):
        return None



def main():
    if not __debug__:raise SystemExit("Run without -O")
    if len(sys.argv)>1:
        import json
        for arg in sys.argv[1:]:
            print(json.dumps(decode(Path(arg).read_bytes())))
        return
    paper_tables()
    assert decode(b"") is None and decode(b"\x00") is None
    assert decode(bytes([5,3,255,255])) is None
    for name,want in (('add23',('101','')),('both',('',''))):
        file=BASE/'cases'/(name+'.frame')
        if file.is_file():
            assert decode(file.read_bytes())==want
            print(name,'strict frame decoder OK',want)
    assert (BASE/"SerialTag32.tsv").read_text()==tsv()
    for a,x in product(range(2),repeat=2):
        for words,y in [(KEEP,x),(DROP,0)]:
            for j,w in enumerate(words):assert run(S(a),x,w)==(S((j>>(2*a+x))&1),y)
        C,y=run(S(a),0,'3eb')
        assert y==a and C==[[a],[1]*(1+a),[1],[1]]
        assert run(C,0,'65d')==(S(0),a) and run(C,0,'07f')==(S(a),a)
        assert run(S(0),x,'7d')==(S(0),1)
        assert run(S(a),0,'0f')==(S(a),0)
        assert run(S(a),x,'019')==(S(a),1-x)
        t,q=physical(S(a),tail_mask('2')>>7)
        assert q==a
        if not a:assert t==[[1],[0],[1],[1]] and physical(t,tail_mask('a')>>7)==(S(0),0)
    print("Accumulator, pair writes, size, blank, complemented pass and test verified by literal W ticks")
    cnt=0
    for t in range(2):
        for g,f,h in [(0,0,0),(1,0,0),(0,1,0),(0,0,1)]:
            for x in product(range(2),repeat=7):
                A=[0,*x[:3]];B=list(x[3:])
                if h and all(B):continue
                z=[[t],[t],[t],A,[0],B]
                for j,(u,c) in enumerate(zip(FRONT,size_masks(t,g,f,h))):
                    z,q=physical(z+[[c]]+S(0),u|64|tail_mask('7'))
                    if j==3:assert q==g
                    z,q=physical(z,tail_mask('d'))
                    assert z[6:]==[[1]]+S(0) and not q
                    z=z[:6]
                dup=lambda a:[v for v in a for _ in (0,1)]
                assert z==[[t^g^f]]*3+[dup(A) if g else [1]*A.count(0) if f else A,[0],dup(B) if g else [0]*B.count(0) if h else [v^f for v in B]]
                cnt+=1
    print(cnt,'physical size cases verified by literal W ticks')
if __name__=='__main__':main()
