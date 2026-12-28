"""Finite mixed-block certificate. Requires only Python 3.10 or later."""
from fractions import Fraction as R
from math import isqrt,comb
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
e=sub(U,vec('.044 -.022 -.022'))
f=sub(U,vec('.022 -.044 .022'))
wu=vec('.03779419 .02863465 .05215716 .12904864 1')
we=vec('.02516729 .04398886 .07442441 .12198861 .94509239')
wf=vec('.04359808 .04558491 .05562060 .13049283 .87720670')
N=3000
u,v,a,b,c,r,i=258,175,293,399,566,406,226
JSTAR=6400  # optional cap for a fixed number of digits
P=a+b+c
D=u+v
F0=P+D
X=tuple(R(j,N) for j in (u,v,0))
Z=tuple(R(j,N) for j in (a,b,c))
BATCH=R(i,N)
DISK=R('.851991')
# I total mixed colorings, J prefix colorings, K0 suffix colorings.
I=comb(F0,a+u)*comb(F0-a-u,b+v)
J=comb(P,b)*comb(a+c,a)
K0=comb(D,u)
LAMBDA=I//(6*J*K0)
require(LAMBDA>0)
# Union bound with pairwise subtractions for LAMBDA random splits.
GOOD=R(11,12)*LAMBDA*J*K0
LOSS=h(tuple(x+y for x,y in zip(X,Z)))-L(GOOD)/N
# Uniform random local mask. The left list uses an upper bound.
LEFT=R(sum(comb(P,a-j)*comb(b+c+j,b+j)*comb(c,j)*2**(b+j)
           for j in range(min(a,c)+1)),2**P)
MOVE=R(J*comb(a+c,a),2**(a+c))
# Markov for nonzero left values and all right values, Chebyshev for
# nonzero moving values (the images are pairwise independent).
require(R(100,101)+R(1,256)+10000*J/(2**r*MOVE)<1)
ml=L(R(101,100)*MOVE+R(J,2**r))/N
ll=L(R(101,100)*LEFT+R(J,2**r))/N
rl=(8+P*L(R(5,2)))/N
jl=L(J)/N
kl=L(K0)/N
sl=L(LAMBDA)/N
def check_disk():
    x=BATCH+R(r,N)+L(comb(F0,a+u))/N
    y=L(comb(F0,b+v))/N
    z=BATCH+sl+R(a+c,N)+L(comb(P,b))/N
    err=R('1e-11')
    require(0<y<x<z<DISK and z*z+err<x*x+y*y)
    s=(z+x)**2-y*y
    t=y*y-(z-x)**2
    require(s>err and t>err)
    require((2*x*y*z+err)**2<DISK**2*(s-err)*(t-err))
    print('tensor, cover loss, splits',*map(float,(x,y,z,LOSS,sl)))
    print('cells, candidates, left, moving, right',*map(float,(jl,kl,ll,ml,rl)))
def parts(p):
    y=p[3:6];t=p[6];s=p[7];x=mul(s,X);z=mul(s,Z)
    g=sub(p[:3],y,x,z)
    require(s<=1 and sum(x)<=sum(g))
    require(min(*g,*x[:2],*y,*z,t,s,g[0]+g[2]-t,s*kl+h(y[:2])-t)>R('1e-7'))
    return g,y,x,z
def costs(p,a):
    g,y,x,z=parts(p)
    G,Y,XX,ZZ=parts(a)
    t=p[6];s=p[7]
    m=sum(g)+sum(z);d=sum(y);dd=sum(x)
    B=tuple(j+k for j,k in zip(x,z))
    B0=tuple(j+k for j,k in zip(XX,ZZ))
    q=tan(tuple(map(sum,(g,y,B))),tuple(map(sum,(G,Y,B0))))-sum(h(v) for v in zip(g,y,B))+s*LOSS
    R0,D0,M0,L0,HB=prefix(g,G)
    K=tan(y[:2],Y[:2])+s*kl
    H=tan(y,Y)+s*kl
    S=tan(bin2(y),bin2(Y))
    # Dense and filling costs paid once, all other costs per local split.
    dense=HB+s*DISK+d+K+max(0,g[0]+g[2]-t-s*BATCH)
    T=[dense,D0+1-sum(g)]
    per_split=[M0+s*ml+S+t,L0+s*ll+H+t,R0+s*jl+S,
               m+d+dd+K,m+S+2*(sum(x[:2])+sum(y[:2])),
               sum(g)*L(R(5,2))+s*rl+tan(bin1(y),bin1(Y))+s*kl+t]
    T.extend(s*sl+v for v in per_split)
    return tuple(q+v for v in T)+(max(q+v+2*K/JSTAR for v in T),R0+s*(jl+sl)+S,s*DISK+d+K,m*L(3),m+d+dd+K)
def subdivide(a,b,c,d):
    if not d:
        u=a if a[:3]==U else mean(a,b,c)
        for v in (a,b,c):yield costs(v,u)
        return
    x,y,z=mean(a,b),mean(b,c),mean(c,a)
    for t in ((a,x,z),(b,y,x),(c,z,y),(x,y,z)):
        yield from subdivide(*t,d-1)

anchor=sub(U,vec('.033 -.033 0'))
Y=vec('.10356563 .09402118 .15447237')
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
    return tuple(q+v for v in T)+(max(q+v+2*k/JSTAR for v in T),r+S,d+k,m,m+d+k)
pairs=[(e,vec('.10171214 .09330178 .16518759')),(f,vec('.10571655 .09450537 .14369868')),
       (E,vec('0 .16042557 .23984619')),(F,vec('0 .26511467 0'))]
if __name__=='__main__':
    check_disk()
    for title,rows in [('inner',list(subdivide(U+wu,e+we,f+wf,4))),('outer',[outside(p,y)for p,y in pairs])]:
        peak=tuple(map(max,zip(*rows)))
        print(title, "vertices:",len(rows))
        print("  Time exponents:", *map(float, peak[:-5]))
        print("  Optional cap of 6400 digits:",float(peak[-5]))
        print("  Space exponents:", *map(float, peak[-4:]))
        require(max(peak[:-5])+R('1e-11')<R('1.48536'))
        require(peak[-5]+R('1e-11')<R('1.485425'))
        require(max(peak[-4:])+R('1e-11')<R('1.369'))
    require(R('1.485425')+R('1e-11')<L(R('2.8')))
    require(R('1.369')+R('1e-11')<L(R('2.583')))
    require(R('1.48536')+R('1e-11')<L(R('2.79988')))
    print("Verified base <2.79988 with subexponential overhead absorbed,")
    print("base <2.8 with optional capped schedule, space <2.583.")
