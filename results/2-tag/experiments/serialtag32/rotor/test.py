from samples import *
EXPAND=([1],[4,1,5,1,7,1,6,3],3)
def trial(P,a,b,limit=100000):
    s=init(P);m=layout(a,b)
    x=list(a);y=list(b)
    w=list(P[0]);o=list(P[1]);acc=P[2]
    index=0
    length=[len(m[3])//4]
    for j in range(limit):
        s,h=step(P,s,m)
        if dec(s[:5])==EXEC and not s[13] and dec(s[5:9])==1:
            op=o.pop(0);o.append(op)
            d=w.pop(0);end=op==3 and acc&1
            if op==1:acc=(acc+d)%4
            elif op in (2,3):d=acc%2;acc//=2
            elif op>=4:
                u=x if op%2==0 else y
                if op<6:
                    if acc%2:u.insert(0,acc//2)
                    acc=0
                else:acc=2+u.pop(0) if acc%2 and u else 0
            w.append(d)
            assert (x,y)==stacks(queue(*unpack(m)))
            assert (acc%2,acc//2,end)+tuple(w)+v((index+1)%len(o),max(1,(len(o)-1).bit_length()))==s[16:]
            assert h==end
            if length[-1]!=len(m[3])//4:length.append(len(m[3])//4)
            index+=1
            if h:return (x,y),index,j+1,length
        else:assert not h
    raise TimeoutError

if __name__=='__main__':
    Path('cases').mkdir(exist_ok=True)
    # Push 1 onto A and 0 onto B. Pop B then A, testing the returned low bit.
    P=EXPAND
    out=trial(P,[],[])
    print(out,flush=True)
    assert out[0]==([],[]) and out[3]==[4,8,4]
    seed('cases/expand',P,[],[])
    seed("cases/add23",ADD,add_input(2,3),[])
    seed("cases/both",BOTH,[],[])
