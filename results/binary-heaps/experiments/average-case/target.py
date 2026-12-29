"""Rational endpoint check. See README.md for the full calculation."""
from fractions import Fraction as F
from pathlib import Path

def M(h):
    return (2 << h) - 1

def average_mr(k):
    # Long, Lemma 4. Each omitted summand is positive and below (h+2)/2^(h+1).
    a = sum((h+1 + F(h,M(h-1))-F(h+2,M(h))) / (2 << h) for h in range(1,k+1))
    return a, a+F(k+4,2 << k)

def dec(x,up=False):
    n = 10**17
    z = -(-n*x//1) if up else n*x//1
    return str(z//n)+'.'+str(z%n).zfill(17)

alpha, alpha_up = average_mr(90)
beta, beta_up = map(F,('1.519609879019649','1.519609879019654'))
target = 3*beta-2*alpha_up
target_up = 3*beta_up-2*alpha
label,left,right=Path(__file__).with_name("refined.log").read_text().splitlines()[-1].split()
assert label == 'rho'
r,s = F(left),F(right)
print("alpha",dec(alpha),dec(alpha_up,True))
print("200 percent",dec(target),dec(target_up,True))
print("percent",dec(100*(beta-s)/(alpha_up-beta)),dec(100*(beta_up-r)/(alpha-beta_up),True))
print("remaining",dec(r-target_up),dec(s-target,True))
assert target_up < r < s < F('1.519')
label,x,y=Path(__file__).with_name("base.log").read_text().splitlines()[-1].split()
assert label=='rho'
a,b=F(x),F(y)
_,x,y=Path(__file__).with_name("bound.log").read_text().splitlines()[-1].split()
assert a-F(y)>F(1768,10**8)
print('gain of routing at size 127 per million',dec((a-F(y))*10**6),dec((b-F(x))*10**6,True))
print('gain over Long per million',dec((beta-s)*10**6),dec((beta_up-r)*10**6,True))
print('early test gain holding partner policy fixed',F(16,21)/32*F(1,58))

# Continuation with the same disjoint high-outcome choices only.
finish5 = 8 + 4*5 + 2*7 + 9
assert finish5==51
# For k>=9, mean visits <=1, plus one initial fill for a new pair.
# Frequency bounds 1/M(k-1) for a fresh pair after conditioning on
# its left win and 1/(2 M(k-1)) for the new first-visit option.
k=9
cost = 22+2*(k-5)+2*finish5
ceiling=F(5,4)*F(512,511)*(cost*F(4,3)+2*F(4,9))/4**k
print("extra gain ceiling for the stated continuation",dec(ceiling,True))
print("coefficient floor for the stated continuation",dec(r-ceiling))
print("percent ceiling for the stated continuation",dec(100*(beta_up-r+ceiling)/(alpha-beta_up),True))
assert r-ceiling>2*beta_up-alpha
