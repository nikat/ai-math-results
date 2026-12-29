"""Compare the reordered tests with the MR control on identical keys."""
from collections import Counter
from random import Random
from check_rotation import nested_functions
import builder as m

assert __debug__
f=nested_functions(vars(m))
a=f['a']
mark=f['mark']
def cost():
    fn=f['gt']
    return fn.__closure__[fn.__code__.co_freevars.index('count')].cell_contents
def control(i):
    w=2*i
    j=f['winner'](w)
    old=a[j-1]
    if f['visit'](j,2,a[w-1],False)==m.HIGH:
        mark[i]=m.A_MARK
    else:
        a[w-1]=old
        mark[w]=0
        mark[i]=1
    f['visit'](i,4,a[i-1],True,True)

rng=Random(20261228)
out=Counter()
for _ in range(16000):
    a[:]=rng.sample(range(31),31)
    mark[:]=bytes(len(mark))
    for i in range(15,3,-1):
        f['merge'](i,1 if i>=8 else 2)
    f['merge'](3,3)
    j=f['winner'](2)
    x,t,b=a[1],a[j-1],a[(j^1)-1]
    if t<a[2]:
        continue
    q=max(a[2*j-1],a[2*j])
    initial=a[:],mark[:]
    c=cost()
    control(1)
    normal=cost()-c
    result=a[:],mark[:]
    a[:],mark[:]=initial
    c=cost()
    state=f['early'](2,x)
    mark[1]=m.A_MARK if state==m.HIGH else 1
    f['visit'](1,4,a[0],True,True)
    new=cost()-c
    assert result==(a,mark)
    assert normal-new==int(q<x<b)-int(x>t)
    out[normal-new]+=1
assert set(out)=={-1,0,1}
print("Identical output and directions. Saved comparisons per case",out)
