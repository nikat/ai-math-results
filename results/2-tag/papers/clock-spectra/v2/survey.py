from sandwich import *
from collections import Counter
def run():
    C=Counter()
    for A,n in [('AB',4),('ABE',3),('ABC',2)]:
        W=[''.join(s) for l in range(n+1) for s in product(A,repeat=l)]
        R=[]
        for t in product(W, repeat=(2 if A!='ABC' else 3)):
            P=dict(zip(A,t+('',)))
            labels,examples=solve(P)
            assert labels
            C[A,len(labels)==1]+=1
            if len(labels)>1:R.append((P,labels))
        print(A, C[A,True], C[A,False], R[:3],flush=True)
if __name__=='__main__':run()
