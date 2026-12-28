from engine import *
def stress():
    rng=Random(537)
    totals=[0]*17
    cases=[]
    for j in range(32):
        p=[]
        for i in range(rng.randrange(4,16)):
            op=rng.choice([0,1,2,3,4,4,5,5,6])
            p.append((op,)+((i+1,)*3 if op in (4,5) else (i+1,)))
        p.append((7,))
        a,b=[[rng.randrange(2) for i in range(rng.randrange(8))] for k in range(2)]
        cases.append((p,a,b))
    for n in (2,6,14,30):
        p=[(i&1,i+1) for i in range(n)]+[(4,i+1,i+1,i+1) for i in range(n,2*n)]+[(7,)]
        cases.append((p,[],[]))
    for p,a,b in cases:
        a,b,vv=trial(p,a,b)
        totals=[i+j for i,j in zip(totals,vv)]
    for x in range(5):
        for y in range(5):
            a,b,vv=trial(ADD,add_input(x,y),[])
            assert val(a)==x+y and not b
            totals=[i+j for i,j in zip(totals,vv)]
    print('stress',len(cases)+25,'program runs',sum(totals),totals)
    assert all(totals)
if __name__=='__main__':stress()
