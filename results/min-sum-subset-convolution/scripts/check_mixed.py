"""Rational certificate for the two-part prefix. Python standard library only."""
from fractions import Fraction as R
from math import isqrt
from functools import lru_cache

def require(ok):
    if not ok:
        raise ArithmeticError("A bound failed.")

def vec(s):
    return tuple(map(R,s.split()))
def mul(s,x):
    return tuple(s*a for a in x)
def sub(x,*vs):
    return tuple(a-sum(y) for a,*y in zip(x,*vs))
def mean(*vs):
    return tuple(sum(x)/len(x) for x in zip(*vs))
@lru_cache(None)
def L(x):
    # Argument reduction then atanh with 24 terms. The tail is below 2e-24.
    x=R(x)
    require(x>0)
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x<R(2)**k: k-=1
    y=x/R(2)**k
    require(1<=y<2)
    # Fixed-point 10^26. Error per power <10^-24, final log error <10^-15.
    Q=10**26
    def lg(y):
        t=(y-1)/(y+1)
        z=t.numerator*Q//t.denominator
        a=z; r=0
        for j in range(1,49,2):
            r+=a//j
            a=a*z*z//(Q*Q)
        return r
    return k+R(10**17*lg(y)//lg(R(2)),10**17)
def h(x):
    return sum(a*L(sum(x)/a) for a in x if a)
def tan(x,v):
    return sum(a*L(R(sum(v))/b) for a,b in zip(x,v) if a)
def bin2(x):return (x[0]+x[1],x[2])
def bin1(x):return (x[1],x[0]+x[2])
def root(x):
    return R(isqrt((x.numerator*10**36)//x.denominator),10**18)
def prefix(x,v):
    a,b,c=x
    A,B,C=v
    t=2*A+B+2*C
    j=(t-root(t*t-8*A*C))/2
    u=2*(A-j)/(B+j);w=2*(C-j)/(B+j)
    require(u>0 and w>0)
    hb=tan(bin1(x),bin1(v))
    m=hb+2*tan((a,c),(A,C))-a-c
    ell=sum(x)*L((2+u+w+u*w)/2)-a*L(u)-c*L(w)
    return tan(x,v),hb+a+c,m,ell,hb

U=(R(1,3),)*3; E=vec('0 .5 .5'); F=vec('0 1 0')
def check_disk():
    A,B,C=Z
    x,y,z=X
    u=BATCH+h((A+x,B+C+y+z))+r
    v=h((B+y,A+C+x+z))
    w=BATCH+h((B,A+C))+A+C+h((z,x+y))+MIX+R("1e-9")
    require(z==0 and 0<BATCH<1 and DISK>0)
    require(MIX>R('1e-11') and 0<r<A+C)
    err=R('1e-11')
    require(0<v<u<w and w*w+err<u*u+v*v)
    a=(w+u)**2-v*v
    b=v*v-(w-u)**2
    require(a>err and b>err)
    require((2*u*v*w+err)**2<DISK**2*(a-err)*(b-err))
    if DISK == R('.85348054'):
        # Padded profile used in MSSC.Profile.diskChecked, in whole bits.
        N = 10**15
        U,V,W,P = (n*10**6 for n in (723085349,520818327,849527591,853480540))
        require(u+err < R(U,N) and v+err < R(V,N) and w+err < R(W,N))
        require(P == DISK*N and 0 < V < U < W < U+V and W**2 < U**2+V**2)
        require((2*U*V*W)**2 < P**2*((W+U)**2-V**2)*(V**2-(W-U)**2))
        print('Padded axis bits and budget:', U,V,W,P)
    print('tensor',*map(float,(u,v,w)), 'extra splits',float(MIX))
def parts(p):
    y=p[3:6];t=p[6];s=p[7];x=mul(s,X);z=mul(s,Z)
    g=sub(p[:3],y,x,z)
    require(s<=1 and sum(x)<=sum(g))
    require(min(*g,*x[:2],*y,*z,t,s,g[0]+g[2]-t,h(x[:2])+h(y[:2])-t)>R('1e-7'))
    return g,y,x,z
def costs(p,a):
    g,y,x,z=parts(p)
    G,Y,XX,ZZ=parts(a)
    t=p[6];s=p[7]
    q=tan(tuple(map(sum,(g,y,x,z))),tuple(map(sum,(G,Y,XX,ZZ))))-sum(h(v) for v in zip(g,y,x,z))
    R0,D0,M0,L0,HB=prefix(g,G)
    R1,D1,M1,L1,_=prefix(z,Z)
    K=tan(y[:2],Y[:2])+h(X[:2])*s
    H=tan(y,Y)+h(X)*s
    S=tan(bin2(y),bin2(Y))+s*h(bin2(X))
    m=sum(g)+sum(z);d=sum(y);dd=sum(x)
    # Dense, moving reports, two left-list bounds, second moving bound,
    # initialization, keys, extra scan, right list, output cells.
    T=[HB+s*(DISK-MIX)+d+K+max(0,g[0]+g[2]-t-s*BATCH),
       M0+M1+S+t,L0+L1+H+t,L0+R1+H+t-s*r,M0+R1+S+t-s*r,
       D0+1-sum(g)-s*MIX,m+d+dd+K,m+S+2*(sum(x[:2])+sum(y[:2])),m*L(R(5,2))+tan(bin1(y),bin1(Y))+s*h(bin1(X))+t,
       R0+R1+S]
    return tuple(q+v for v in T)+(R0+R1+S+s*MIX,s*DISK+d+K,m*L(3),m+d+dd+K)
def subdivide(a,b,c,d):
    if not d:
        u=a if a[:3]==U else mean(a,b,c)
        for v in (a,b,c):yield costs(v,u)
        return
    x,y,z=mean(a,b),mean(b,c),mean(c,a)
    for t in ((a,x,z),(b,y,x),(c,z,y),(x,y,z)):
        yield from subdivide(*t,d-1)

def outside(p,y):
    g=sub(p,y);G=sub(anchor,Y)
    require(min(*g,*y)>=0)
    q=tan((sum(g),sum(y)),(sum(G),sum(Y)))-sum(h(v) for v in zip(g,y))
    a,b,c=g;d=sum(y);m=sum(g)
    r,d0,_,ell,_=prefix(g,G);D=d0+d
    S=tan(bin2(y),bin2(Y))
    H=tan(y,Y);K=tan(y[:2],Y[:2]);k=sum(y[:2])
    T=[m*L(3)+d,m+d+k,m+tan(bin2(y),(13,7))+2*k,(D+m*L(R(5,2))+d+K)/2,
       (D+ell+H+K)/2,r+(d+H)/2]
    return tuple(q+v for v in T)+(r+S,d+k,m,m+d+k)


# Three certificates. Numbers in each string are exact decimal rationals.
# X (tensor suffix), Z (tensor prefix), r W Phi;
# values x y z t lambda at U, e, f; time and memory caps and bases.
DATA = [
    ('.08595350 .05830695 0', '.09778338 .13284396 .18878667',
     '.13428149 .07543833 .85348054',
     '.03806275 .02856978 .05246780 .12817424 1',
     '.02529158 .04331520 .06974475 .12156583 .95558245',
     '.04359808 .04558491 .05562060 .13049283 .87720670',
     '1.484513811 1.371616625 2.79822858 2.587604'),
    ('.072759805 .051996061 0', '.095680635 .132939031 .172863293',
     '.127259405 .075211418 .80573680',
     '.054074662 .031765276 .073903129 .122173724 1',
     '.033093128 .050365935 .106097324 .11254625 .918165792',
     '.042692711 .061850072 .069656025 .128556897 .830128348',
     '1.484892 1.3645 2.79897 2.575'),
    ('.065375544 .048797192 0', '.091892601 .130514441 .160817408',
     '.121191596 .079893505 .77102437',
     '.063734508 .033197273 .086060381 .11889272 1',
     '.041278359 .049977343 .118117127 .109847135 .916942836',
     '.05120678 .060149538 .081596483 .125425938 .825263186',
     '1.485383 1.35945 2.79992 2.566')
]

def run(idx,entry):
    global X,Z,r,BATCH,DISK,MIX,anchor,Y
    X,Z,shape,wu,we,wf,limits=map(vec,entry)
    r,BATCH,DISK=shape
    time,space,T,S=limits
    N=10**15
    require(T<R('2.8') and sum(X)+sum(Z)<R('.57'))
    require(all(N%v.denominator==0 for v in X+Z+shape))
    require(30*(L(N+1)+R('1e-11'))/N<R('1e-9'))
    require(R('1e-9')+R(2,2**30)<R('5e-9'))
    MIX=h(tuple(a+b for a,b in zip(X,Z)))-h(X)-h(Z)
    if idx==0:
        e=sub(U,vec('.044 -.022 -.022'))
        f=sub(U,vec('.022 -.044 .022'))
        anchor=sub(U,vec('.033 -.033 0'))
        Y=vec('.10356563 .09402118 .15447237')
        pairs=[(e,vec('.10171214 .09330178 .16518759')),
               (f,vec('.10571655 .09450537 .14369868')),
               (E,vec('0 .16042557 .23984619')),(F,vec('0 .26511467 0'))]
    else:
        e=sub(U,vec('.065 -.0325 -.0325'))
        f=sub(U,vec('.04 -.08 .04'))
        anchor=mean(e,f)
        Y=vec('.097328501 .101003088 .153051896')
        pairs=[(e,vec('.096361208 .097907102 .170961029')),
               (f,vec('.099006309 .103291179 .135429909')),
               (E,vec('0 .155080338 .237731875')),(F,vec('0 .265114672 0'))]
    check_disk()
    for title,rows in [('inner',list(subdivide(U+wu,e+we,f+wf,4))),('outer',[outside(p,y) for p,y in pairs])]:
        peak=tuple(map(max,zip(*rows)))
        print(title,"vertices:",len(rows))
        print("  Time exponents:", *map(float, peak[:-4]))
        print("  Space exponents:", *map(float, peak[-4:]))
        require(max(peak[:-4])+R('1e-11')<time)
        require(max(peak[-4:])+R('1e-11')<space)
    require(time+R('5e-9')+R('1e-11')<L(T))
    require(space+R('5e-9')+R('1e-11')<L(S))
    print("Verified time and space bases:",float(T),float(S))

if __name__=='__main__':
    for i,entry in enumerate(DATA):
        run(i,entry)
