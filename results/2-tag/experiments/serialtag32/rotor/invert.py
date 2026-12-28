"""Use complemented passes in pairs or absorb the sign on last use."""
from codes import *
def invert(hw):
    plan=[]
    waiting={}
    prev=0
    def flush():
        for skips in waiting.values():
            if len(skips)%2:plan[skips[-1]]=('skip',1)
        waiting.clear()
    for op,arg in hw.program:
        if op=='skip':
            for _ in range(arg):
                waiting.setdefault(prev,[]).append(len(plan))
                plan.append(('code','019'))
                prev=(prev+1)%hw.n
            continue
        if op in ('test','data','size'):flush()
        if op=='code' and arg in DROP:
            if len(waiting.pop(prev,[]))%2:
                j=DROP.index(arg)
                arg=DROP[((j&5)<<1)|((j&10)>>1)]
        elif op=='code' and arg in KEEP:
            seq=waiting.pop(prev,[])
            if len(seq)%2:plan[seq[-1]]=('skip',1)
        elif op=='blank':
            for i in range(arg):
                seq=waiting.pop((prev+i)%hw.n,[])
                if len(seq)%2:plan[seq[-1]]=('skip',1)
        elif op=='code':
            seq=waiting.pop(prev,[])
            if len(seq)%2:plan[seq[-1]]=('skip',1)
        plan.append((op,arg))
        prev=(prev+(arg if op=='blank' else int(op!='test')))%hw.n
    flush()
    assert prev==0
    hw.program=plan
    return hw
