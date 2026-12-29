"""Tighter arithmetic on the same algorithm. Run each part in a separate process."""
import sys
from fractions import Fraction as F
from bound import rounded,solve,initial
from upper import compute,read_interval
from first import delta127,extend,vgroup
from adaptive_exact import delta_first

def part(name):
    K,L,digits=50,8,13
    precision=dict(K=K,steps=L,digits=digits,limit=F(1,10**11))
    if name=='base':
        solve(5,K,L)
        return
    if name=='adaptive':
        l,h=delta_first(K,L,digits)
    elif name=='merges':
        l,h=compute(components=True,**precision)
    elif name=='first':
        _,s=initial(5)
        v,g=vgroup(s)
        l,h=delta127(**precision)
        for k in (7,8):
            a,b=extend(k,g,v,**precision)
            l+=a
            h+=b
            print('component',k,rounded(a),rounded(b,True),flush=True)
    elif name=='sum':
        l=h=0
        for tag in ('base','adaptive','merges','first'):
            a,b=read_interval('refined-'+tag)
            assert a<b
            l+=a
            h+=b
        x,y=read_interval('upper')
        assert x<l<h<y
        print('rho',rounded(l),rounded(h,True))
        return
    else:
        raise ValueError(name)
    assert l<h<0
    print('delta',rounded(l),rounded(h,True))

if __name__=='__main__':
    assert __debug__
    part(sys.argv[1])
