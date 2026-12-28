"""Explicit integer decompositions of a five-position mixed tensor.

Run python tensor5.py > tensor5.json to export all three decompositions.
Positions are digits 0..4. Pairs are two-character strings in sorted order.
x[(mu,A)] and y[B] are arbitrary elements of the same ring. Outputs have
keys (D,j,e), with D a suffix pair and j,e distinct digits outside D.
The full address shifts the two available prefix positions into each other.
This is the bilinear step, not a stand-alone min-sum convolution.
"""
import json
from itertools import combinations, permutations

V = "01234"
PAIRS = tuple("".join(a) for a in combinations(V, 2))
CUTS = ("02", "03", "12", "13")
XL = tuple((mu, a) for mu in (0, 1) for a in PAIRS)
YL = PAIRS

def pair(i, j):
    return min(i, j) + max(i, j)

def outside(a):
    return "".join(i for i in V if i not in a)

def outputs(cuts):
    return [(D, j, e) for D in cuts for j, e in permutations(outside(D), 2)]

def third(D, j, e):
    return outside(D + j + e)

def reference(x, y, cuts=PAIRS):
    """Direct four-term formula per nonzero row."""
    z = {}
    for D, j, e in outputs(cuts):
        c = third(D, j, e)
        u, v = D
        z[D,j,e] = (x[0,pair(e,u)]*y[pair(j,v)] + x[1,pair(c,u)]*y[pair(j,v)]
                    + x[0,pair(e,v)]*y[pair(j,u)] + x[1,pair(c,v)]*y[pair(j,u)])
    return z

def full50(x, y):
    """50 products. For each B the pivot is the smallest element outside B."""
    terms = {}
    for B in PAIRS:
        R = outside(B)
        p = R[0]
        base = x[0,outside(B+p)]
        plus = {e: (base+x[1,outside(B+e)])*y[B] for e in R}
        diff = {c: (x[0,outside(B+c)]-base)*y[B] for c in R[1:]}
        for e,c in permutations(R,2):
            terms[B,e,c] = plus[e] if c == p else plus[e]+diff[c]
    z = {}
    for D,j,e in outputs(PAIRS):
        u,v = D
        c = third(D,j,e)
        z[D,j,e] = terms[pair(j,v),e,c]+terms[pair(j,u),e,c]
    return z

def grouped(x,y,skip4):
    """40 products if all outputs are requested, 24 omitting j=4."""
    cache,z = {},{}
    for D,j,e in outputs(CUTS):
        if skip4 and j == '4':
            continue
        c = third(D,j,e)
        def term(u,v):
            A, A1, B = pair(e,u), pair(c,u), pair(j,v)
            key = A,A1,B
            if key not in cache:
                cache[key] = (x[0,A]+x[1,A1])*y[B]
            return cache[key]
        u,v = D
        z[D,j,e] = term(u,v)+term(v,u)
    return z

def cover40(x,y):
    return grouped(x,y,False)

X14 = tuple((mu,A) for mu in (0,1) for A in ('23','13','03','12','02','01'))
Y14 = ('34','24','14','04')
Z14 = (('13','4','0'),('13','4','2'),('03','4','1'),('03','4','2'),
       ('12','4','0'),('12','4','3'),('02','4','1'),('02','4','3'))

def special14(x,y):
    """14 products and 38 additions/subtractions, no divisions."""
    x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12 = (x[i] for i in X14)
    p,q,r,s = (y[i] for i in Y14)
    k = x1-x7
    h,t = k+x10, x4-k
    a1,a3,a5 = x6+x11, x5+x12, x10-x11
    a6,a8,a9 = h-x2, x2+x7, h-x3
    a10,a11,a12,a14 = x4-x5, t-x8, x1+x8, t-x9
    a2,a4,a7,a13 = x6+x8-a14, x2+x12-a9, x3+x7-a5, x1+x9-a10
    pr,qs,qr = p+r,q+s,q+r
    m1,m2,m3,m4 = a1*p,a2*q,a3*p,a4*q
    m5,m6,m7,m8 = a5*pr,a6*qs,a7*r,a8*s
    m9,m10,m11,m12,m13,m14 = a9*qr,a10*pr,a11*qs,a12*s,a13*r,a14*qr
    return dict(zip(Z14, (
        m1+m5+m7, m3+m10+m13, m1+m8, m3+m12,
        m2+m13+m14, m4+m7+m9, m2+m11+m12, m4+m6+m8)))

def cover38(x,y):
    z = grouped(x,y,True)
    z.update(special14(x,y))
    return z

def decomposition(fn):
    """Trace the straight-line program and extract integer CP factors."""
    factors = []
    adds = 0
    class Linear:
        def __init__(self, axis, terms):
            self.axis,self.terms = axis,terms
        def merge(self, other, sign):
            nonlocal adds
            if self.axis != other.axis:
                raise ValueError("incompatible addition")
            adds += 1
            t = dict(self.terms)
            for k,v in other.terms.items():
                t[k] = t.get(k,0) + sign*v
            return Linear(self.axis,{k:v for k,v in t.items() if v})
        def __add__(self,other):
            return self.merge(other,1)
        def __sub__(self,other):
            return self.merge(other,-1)
        def __mul__(self,other):
            if (self.axis,other.axis)!=('x','y'):
                raise ValueError("non-bilinear operation")
            factors.append([self.terms,other.terms,{}])
            return Linear('z',{len(factors)-1:1})
    ix,iy = (X14,Y14) if fn is special14 else (XL,YL)
    x = {label:Linear('x',{i:1}) for i,label in enumerate(ix)}
    y = {label:Linear('y',{i:1}) for i,label in enumerate(iy)}
    z = fn(x,y)
    for j,val in enumerate(z.values()):
        for s,c in val.terms.items():
            factors[s][2][j] = c
    def sparse(v):
        return [[k,v[k]] for k in sorted(v)]
    return dict(X=ix,Y=iy,Z=list(z),products=len(factors),additions=adds,
                terms=[[sparse(a),sparse(b),sparse(c)] for a,b,c in factors])

def tensor_power(fn, k, x, y):
    """Evaluate k Kronecker copies with R**k bilinear products.

    Flat arrays in lexicographic product order using the X,Y,Z labels
    from decomposition(fn), last index fastest. Inputs may be entangled.
    Scalar ring must support +, -, unary negation and multiplication.
    This generic evaluator uses the exported factors, not the shared
    additions of the single-block straight-line program.
    """
    if not isinstance(k,int) or k<1:
        raise ValueError("k must be positive")
    d = decomposition(fn)
    nx,ny,nz = map(len,(d['X'],d['Y'],d['Z']))
    R = d['products']
    if (len(x),len(y)) != (nx**k,ny**k):
        raise ValueError("wrong input length")
    def transform(data,width,rows):
        for axis in range(k):
            stride = width**(k-axis-1)
            new = []
            for start in range(0,len(data),width*stride):
                for row in rows:
                    for tail in range(stride):
                        pos = start+tail
                        j,c = row[0]
                        acc = data[pos+j*stride]
                        if c==-1:
                            acc = -acc
                        for j,c in row[1:]:
                            a = data[pos+j*stride]
                            acc = acc+a if c==1 else acc-a
                        new.append(acc)
            data = new
        return data
    A = transform(x,nx,[u for u,v,w in d['terms']])
    B = transform(y,ny,[v for u,v,w in d['terms']])
    C = [a*b for a,b in zip(A,B)]
    rows = [[] for _ in range(nz)]
    for j,(_,_,w) in enumerate(d['terms']):
        for i,c in w:
            rows[i].append((j,c))
    return transform(C,R,rows)

def export():
    return dict(format="Each term is [left, right, output]. Each vector is a list "
                "of [zero-based axis index, signed coefficient]. Axes are X, Y, Z.",
                schemes={fn.__name__:decomposition(fn) for fn in
                         (full50,cover40,cover38,special14)})

if __name__ == '__main__':
    print(json.dumps(export(),separators=(',',':')))
