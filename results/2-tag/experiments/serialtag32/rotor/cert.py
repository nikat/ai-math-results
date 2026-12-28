"""Compare the 17 reference rows with the factored controller on valid phases."""
from equivalence import BDD
import machine as new
import original as old
from engine import ADD,BOTH
from test import EXPAND
def check(p):
    g=BDD()
    n=len(new.init(p))
    s=tuple(g.var(i) for i in range(n))
    x=tuple(g.var(n+i) for i in range(8))
    ok=new.any1(new.eq(s[:5],i) for i in range(17))
    addr=s[16:] if isinstance(p,list) else s[19+len(p[0]):]
    length=len(p) if isinstance(p,list) else len(p[1])
    ok=ok&new.any1(new.eq(addr,i) for i in range(length))
    assert new.init(p)==old.init(p)
    for f,args in (('outgoing',(s,)),('transition',(p,s,x))):
        a=getattr(old,f)(*args)
        b=getattr(new,f)(*args)
        assert len(a)==len(b)
        for j,(v,w) in enumerate(zip(a,b)):
            assert g.bit(ok&(v^w)).v==0,(f,j)
    print('reference rows OK',length,'ops',n+8,'bits before restricting phases and addresses')
if __name__=='__main__':
    for p in [EXPAND,ADD,BOTH,[(6,0)],[(7,)],([0,1],[1,2,3,4,5,6,7,0],0)]:check(p)
