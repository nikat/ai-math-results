"""Check the four-symbol formula by direct sweeps and finite shortest paths."""
from collections import deque
P = dict(I='ezII', D='DDez', z='e', e='')


def step(w, b):
    return ''.join(P[c] for c in w[b::2])


def program(A, a):
    lo, hi = min(A | {0}), max(A | {0})
    walk = 'I'*(-lo) + ''.join(('z' if i in A else '') +
                              ('D' if i < hi else '') for i in range(lo, hi+1)) + 'I'*hi
    return ''.join(c*2 for c in walk[::-1]) + 'e'*a


def series(A, n):
    v = 0
    for i in A:
        row = 1
        for _ in range(abs(i)):
            if i >= 0:
                row ^= row << 1
            else:
                for j in range(1, n):
                    row ^= ((row >> (j-1)) & 1) << j
        v ^= row
    return v & ((1 << n)-1)


def check(w, a, A):
    # For exponents -4 through 4 the suffix repeats with period 4 from time 5.
    m = a + 2*series(A, 9)
    visited, queue = set(), deque([(w, 0)])
    while queue:
        v, t = queue.popleft()
        if (v, t) in visited:
            continue
        visited.add((v, t))
        assert len(v) % 2 == (m >> t) & 1
        for b in (0, 1):
            queue.append((step(v, b), 6 if t == 9 else t+1))
    return len(visited)


def main():
    # A detour outside the interval visits no required lamp and can be deleted.
    dist = {(0,0):0}
    queue = list(dist)
    for x,v in queue:
        for key in ((x-1,v),(x+1,v),(x,v^(1<<(4+x)))):
            if abs(key[0]) <= 4 and key not in dist:
                dist[key] = dist[x,v]+1
                queue.append(key)
    states = 0
    for mask in range(512):
        A = {i-4 for i in range(9) if mask>>i & 1}
        for a in range(2):
            w = program(A,a)
            assert len(w) == a + 2*len(A)+4*(max(A|{0})-min(A|{0}))
            assert len(w) == a + 2*dist[0,mask]
            states += check(w,a,A)
    print('All-input certificates',1024,'reachable pairs',states)
    A = {-1,-2,-3,-4}
    w = program(A,1)
    assert series(A,16)==0x8888
    print('Period four',w,len(w),check(w,1,A))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    main()
