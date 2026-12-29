"""Python 3.10+. Exact closure checks for constructive witnesses."""
from itertools import product
def check(P,w,start,repeat):
    todo=[(w,0)]
    seen=set()
    stream=start+repeat
    for u,t in todo:
        if (u,t) in seen:continue
        assert len(u)%2==int(stream[t]), (u,t)
        seen.add((u,t))
        for x in range(2):
            v=''.join(P[i] for i in u[x::2])
            todo.append((v,t+1 if t+1<len(stream) else len(start)))
    return len(seen)
def family(P,basis):
    masks=set()
    for bits in product([0,1], repeat=len(basis)):
        w=''.join(x[0] for b,x in zip(bits,basis) if b)
        z=''.join(str(sum(int((s+r*8)[i])*b for b,(_,s,r) in zip(bits,basis))%2)for i in range(8))
        check(P,w,z[:4],z[4:6])
        masks.add(z)
    assert len(masks)==2**len(basis)
    print(P,len(masks),sorted(masks))
    return masks
if __name__=='__main__':
    if not __debug__:raise RuntimeError('use python without -O')
    D=('C','1','0')
    E=('BB','01','0')
    W=('AAC','','1')
    F=family(dict(C=''),[D])
    G=family(dict(C='',B='C'),[D,E])
    H=family(dict(C='',A='AAC'),[D,W])
    I=family(dict(C='',B='C',A='B'),[D,E,('AAAA','001','0')])
    J=family(dict(C='',B='C',A='AAC'),[D,E,W])
    K=family(dict(C='',B='AA',A='BBC'),[D,('AA','','01'),('BBC','','10')])
    assert [len(F),len(G|H),len(I|J|K)]==[2,6,16]
    print('Union sizes: 2, 6, 16')

def incidence():
    from itertools import permutations
    for w, expected in [((1,1,2),(144,28,2)),((1,2,2),(108,22,4)),((1,2,3),(56,6,0)),((1,2,4),(72,6,2)),((2,3,4),(24,2,0))]:
        def rows(d):
            return [v for v in product(*(range(2*d//a+1) for a in w)) if sum(a*b for a,b in zip(v,w))==2*d]
        total=conn=kept=0
        for M in product(*(rows(d) for d in w)):
            total+=1
            if not all(i==j or M[i][j] or any(M[i][k]*M[k][j] for k in range(3)) for i,j in product(range(3),repeat=2)):continue
            conn+=1
            def times(v):
                return [sum(a*b for a,b in zip(row,v))%2 for row in M]
            s=times(times([1]*3))
            if not any(s) or any(times(s)):continue
            kept+=1
            choices=[set(permutations(''.join(c*r for c,r in zip('ABC',row)))) for row in M]
            for P in product(*choices):
                table=dict(zip('ABC',map(''.join,P)))
                def run(v,x,y):
                    a=len(v)%2
                    v=''.join(table[i] for i in v[x::2])
                    c=len(v)%2
                    v=''.join(table[i] for i in v[y::2])
                    return a,c,len(v)%2
                def valid(v,sigma):
                    a,c,e=run(v,0,0)
                    b=c^run(v,1,0)[1]
                    return e^c==a^(sigma*b) and all(run(v,x,y)==(a,c^(b*x),e^(b*x)) for x,y in product([0,1],repeat=2))
                assert not any(all(valid(v,t) for v in table.values()) for t in [0,1])
        assert (total,conn,kept)==expected
        print(w,total,conn,kept)
if __name__=='__main__':incidence()
