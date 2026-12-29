from builder import build_heap, B
import bound
from collections import Counter
from random import Random
rng = Random(238979)
class Key:
    count=0
    def __init__(self,x):
        self.v=x
    def __gt__(self,other):
        Key.count += 1
        return self.v > other.v
stats = Counter()
def check(x,wrapped):
    if wrapped:
        Key.count=0
        a=[Key(z) for z in x]
    else:
        a=x
    c=build_heap(a,stats)
    if wrapped:
        assert Key.count==c
        a=[z.v for z in a]
    assert all(a[(i-1)//2] > a[i] for i in range(1,len(a)))
    assert sorted(a)==list(range(len(a)))
for n in [*range(600),*range(800,6000,113),24047,32767,65535,65536,71344,131071,262143,421591]:
    x=list(range(n))
    rng.shuffle(x)
    check(x,n<100000)
print('Counts',stats)
assert all(stats["choice",q] for q in range(5))
assert all(stats[k,z+'_visit'] for k in (4,5) for z in 'AB')
assert stats['skip']>0 and all(stats['route',k,t] for k in range(5,B+1) for t in (2,5,6))
assert all(stats['first',k,t] for k in range(5,B+1) for t in (5,6))
print('All tests passed.')
