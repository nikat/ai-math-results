"""Alternative compiler with O(m log(m+1)) clock length for m source rows.
Position arithmetic is entirely at compile time. An input is an ordinary list
of stack instructions. No lookup step runs on the host during simulation.
"""
from build import Compiler,KEEP,DROP,WRITE1,STATE,v,literal_program,ADD,BOTH

class Uniform(Compiler):
    def __init__(self,P):
        if not isinstance(P,list):raise TypeError('direct stack program required')
        super().__init__(P)
        b=len(self.s)-18
        width=8+3*b
        base=self.top
        self.top+=6*width
        X=lambda i:base+6*(i%width)
        for r,row in enumerate(P):
            op=row[0]
            targets=[r]*3 if op==7 else list(row[1:]) if op in (4,5) else [row[1]]*3
            payload=[int(i==op) for i in range(8)]+[bit for addr in targets for bit in v(addr,b)]
            # Read the PC in increasing order, selecting precisely this row.
            for j,value in enumerate(v(r,b)):
                f=(10 if value else 5) if j==0 else (8 if value else 4)
                self.put(STATE+2*(16+j),KEEP[f])
            # Broadcast the predicate into the middle pair at selected columns.
            # At row r physical column i represents bit (i-r) modulo width.
            for i in range(width):
                if payload[(i-r)%width]:
                    self.put(X(i)+2,WRITE1)
                    self.put(X(i)+3,'07f')
            # X xor middle -> right. Clear both operands.
            for i in range(width):
                for k,f in enumerate((10,12,6,12)):self.put(X(i)+k,DROP[f])
                self.write(X(i)+4)
            # Right -> the next X. The last transfer wraps once.
            for i in range(width):
                self.put(X(i)+4,DROP[10])
                self.put(X(i)+5,DROP[12])
                self.write(X(i+1))
        self.lookup=tuple(self.g.fresh() for _ in range(width))
        for j,w in enumerate(self.lookup):self.env[w.n]=X(j+len(P))
        self.lookup_end=len(self.ops)

def check():
    from equivalence import check as replay
    for p in [[(7,)],BOTH,ADD]:
        h=Uniform(p).plan()
        replay(p,h,False)
        codes,test=literal_program(h.program)
        print('uniform BDD OK on valid addresses',len(p),'rows H',h.n,'masks',len(codes))
    for m in (1,2,4,8,16,32,64,128,256,512):
        p=[(6,(j+1)%m) for j in range(m)]
        h=Uniform(p).plan()
        b=max(1,(m-1).bit_length())
        cursor=steps=0
        for d,op,a in h.ops[:h.lookup_end]:
            steps+=(d-cursor)%h.n+1
            cursor=(d+1)%h.n
        assert steps<=4*m*h.n
        print('lookup shifts',m,'rows',b,'address bits H',h.n,'shifts',steps)
if __name__=='__main__':check()
