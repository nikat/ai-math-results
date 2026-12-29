"""Exact checks of the series transformations and rational exclusions."""
from fractions import Fraction as F
from bound import fixed, M, rounded, order
from collections import defaultdict
from upper import read_interval

def series_checks():
    for N in range(1,70):
        mr=sum((h+1+F(h,M(h-1))-F(h+2,M(h)))/(2<<h) for h in range(1,N+1))
        a=sum(F(1,M(h-1)) for h in range(1,N+1))
        b=sum(F(h,M(h-1)) for h in range(1,N+1))
        assert mr==F(9,2)-a-b/2-F(2*N+7,2<<N)-F(N+2,(2<<N)*M(N))
        for B in (1,5,8):
            if N<=B:
                continue
            d=N-B
            p=sum(F(1+(B-3-j)*2**B,M(j-1)) for j in range(B+2,N+1))
            rest=-F(2*d+7,2**d)+(2-F(d+3,2**d))/M(N)
            assert (2<<B)*fixed(B,N)==5+p+rest
    print('Checked finite series identities through height',N)

def farey(tag,l,h):
    # Adjacent fractions enclose the interval. The first mediant inside it
    # has the smallest possible denominator, since the determinant is one.
    assert 1<l<=h<2
    a,b,c,d=1,1,2,1
    while True:
        assert b*c-a*d==1 and F(a,b)<l and h<F(c,d)
        m=F(a+c,b+d)
        if m<l:
            a,b=a+c,b+d
        elif m>h:
            c,d=a+c,b+d
        else:
            assert m.denominator==b+d
            print(tag,'neighbors',F(a,b),F(c,d),'minimum denominator',b+d,'example',m)
            return m

def word_checks():
    # Evaluate the exact word recipe on small heights and check the
    # lower masses retained by the rounded implementation.
    for r in range(7):
        p={'':F(1)}
        for k in range(8+r,8,-1):
            nxt=defaultdict(F)
            for w,x in p.items():
                route={(a,''):x/2 for a in (False,True)}
                for e in 'L'+w:
                    new=defaultdict(F)
                    stop=F(1,M(k)) if e=='L' else F(1)
                    for (a,u),mass in route.items():
                        new[a,u+'H'*a]+=mass*stop
                        if stop<1:
                            for bit in (False,True):
                                new[bit,u+'L'*a]+=mass*(1-stop)/2
                    route=new
                for (_,u),mass in route.items():
                    nxt[u]+=mass
            p=nxt
        assert sum(p.values())==1
        assert sum(x*len(w) for w,x in p.items())==1-F(1,2**r)
        lower=order(8,8+r,8)
        assert all(0<x<=p[w] for w,x in lower.items())
        assert 1-sum(lower.values())<F(1,10**11)
    print('Exact and rounded word laws checked through',r,'ancestors')

if __name__=='__main__':
    assert __debug__
    series_checks()
    word_checks()
    farey('Long',F('1.519609879019649'),F('1.519609879019654'))
    m=farey('previous',*read_interval('upper'))
    l,h=read_interval('refined')
    assert m<l or m>h
    print('enclosure',rounded(l),rounded(h,True))
    farey('refined',l,h)
    assert h<F(120,79)<F(1519,1000)
