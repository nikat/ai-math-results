"""Complete trees from perfect instances, with every comparison charged.

The input list has distinct keys. The routine returns the comparison count
and puts the complete max-heap in breadth-first order. With levels=None it
uses maximal perfect subtrees. A fixed positive levels argument instead
uses the finite witness construction and plain sifting near the boundary.
"""

from builder import build_heap


def build_complete(a, levels=None):
    if levels is not None and (not isinstance(levels, int) or levels < 1):
        raise ValueError("levels must be a positive integer")
    n = len(a)
    count = 0

    def sift(i):
        nonlocal count
        while 2*i <= n:
            j = 2*i
            if j < n:
                count += 1
                if a[j] > a[j-1]:
                    j += 1
            count += 1
            if a[i-1] > a[j-1]:
                break
            a[i-1], a[j-1] = a[j-1], a[i-1]
            i = j

    def visit(i):
        nonlocal count
        if i > n:
            return
        # Indexing is one-based. A perfect last row ends at (i+1)*2^h-1.
        h = (n // i).bit_length()-1
        if (levels is None or h+1 == levels) and ((i+1) << h)-1 <= n:
            labels = [j-1 for d in range(h+1) for j in range(i << d, (i+1) << d)]
            local = [a[j] for j in labels]
            count += build_heap(local)
            for j, key in zip(labels, local):
                a[j] = key
        else:
            visit(2*i)
            visit(2*i+1)
            sift(i)

    visit(1)
    return count


if __name__ == "__main__":
    import random
    import itertools

    class Key(int):
        charged = 0

        def __gt__(self, other):
            Key.charged += 1
            return int(self) > int(other)

    def test(values, k):
        a = list(map(Key, values))
        Key.charged = 0
        count = build_complete(a, k)
        assert count == Key.charged
        assert sorted(map(int, a)) == list(range(len(a)))
        assert all(a[(i-1)//2] > a[i] for i in range(1, len(a)))

    for n in range(8):
        for perm in itertools.permutations(range(n)):
            test(perm, None)
    rng = random.Random(821)
    for n in [*range(150), 510, 511, 512, 513, 1022, 1023, 1024, 1451, 8191, 8192, 70127]:
        values = list(range(n))
        rng.shuffle(values)
        for k in [1, 3, 9, 12, None]:
            test(values, k)
    print("Complete-tree construction and comparison counts passed.")
