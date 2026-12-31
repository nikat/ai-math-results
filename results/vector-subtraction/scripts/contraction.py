"""Exhaustive reverse checks for the base and the first induction step.

For fixed i,j, bit X + pitch*Y ranges over the offsets. Four masks encode
the values 0,1,2 and legality. Compute the two boards independently from
mex and compare every contraction, merging cuts with the same effect.
Only a few consecutive rows are kept. No Lean data are read.
"""
from collections import defaultdict

from count import insertion_count

if not __debug__:
    raise RuntimeError("Run without -O")


def rows(size, pitch):
    b = 2 * size - 1
    # One lookup per selected row. Entries are (j, X, Y, expected value).
    witnesses = {
        size + 1: (size, b - 3, 0, 1),
        3 * size + 1: (size + 2, b - 3, 0, 3),
        2 * size: (1, b - 1, 2, 2),
        4 * size + 2: (2 * size + 3, b - 1, 2, 3),
        7: (5 * size + 7, b - 1, b - 1, 3),
    }
    if size >= 43:
        witnesses[9] = (5 * size + 9, b - 1, b - 1, 2)
    # x_masks[k] selects X >= k, and likewise for Y.
    x_masks = [(1 << b) - (1 << k) for k in range(b + 1)]
    y_masks = [sum(1 << (pitch * y) for y in range(k, b)) for k in range(b + 1)]
    empty = (0, 0, 0, 0)
    previous = {}
    for i in range(-10, 6 * size + 1):
        row = {-11: empty}
        for j in range(-10, 6 * size + 1):
            x = max(0, -2 * i - b * j)
            y = max(0, -b * i - 2 * j)
            if x >= b or y >= b:
                row[j] = empty
                continue
            assert i > -10 and j > -10
            legal = x_masks[x] * y_masks[y]
            u, v, w = previous[j], row[j-1], previous[j-1]
            zero = legal & ~(u[0] | v[0] | w[0])
            one = legal & ~(zero | u[1] | v[1] | w[1])
            two = legal & ~(zero | one | u[2] | v[2] | w[2])
            row[j] = zero, one, two, legal
        if i in witnesses:
            j, x, y, expected = witnesses[i]
            bit = 1 << (x + pitch * y)
            value = next((k for k, mask in enumerate(row[j]) if mask & bit), 4)
            assert value == expected, (size, x, y, i, j, expected, value)
        yield i, row
        previous = row


def cuts(size):
    pitch = 2 * size - 1
    for c in range(size - 8):
        # The offset drops by four precisely for a mark on the left.
        x_masks, y_masks = defaultdict(int), defaultdict(int)
        for x in range(pitch):
            a = size - x // 2
            if c < a < c + 9:
                continue
            delta = 4 if a <= c else 0
            assert 0 <= x - delta < pitch - 4
            assert size - 2 - (x - delta) // 2 == a - 2 * (a > c)
            x_masks[delta] |= 1 << x
            y_masks[delta] |= 1 << (pitch * x)
        yield c, [(dx + pitch * dy, xs * ys) for dx, xs in x_masks.items()
                  for dy, ys in y_masks.items()]


def plans(size):
    # Only the residues affect the set of eligible cuts. A negative
    # index has residue zero for this test and is never changed.
    masks = list(cuts(size))
    all_offsets = (1 << (2 * size - 1)**2) - 1
    for r in range(size):
        for s in range(size):
            groups = defaultdict(int)
            covered = 0
            for c, offsets in masks:
                if c < r < c + 9 or c < s < c + 9:
                    continue
                for shift, mask in offsets:
                    groups[2 * (r > c), 2 * (s > c), shift] |= mask
                    covered |= mask
            assert covered == all_offsets
            yield (r, s), [(di, dj, shift, mask, mask.bit_count())
                           for (di, dj, shift), mask in groups.items()]


def check(size):
    pitch = 2 * size - 1
    plan = dict(plans(size))
    indices = [(n, n - 2 * (max(n, 0) // size), max(n, 0) % size)
               for n in range(-10, 6 * size + 1)]
    smaller = rows(size - 2, pitch)
    last = -11
    recent = {}
    total = outside = 0
    for (i, base_i, r), (row_i, row) in zip(indices, rows(size, pitch), strict=True):
        assert i == row_i
        # base_i falls by at most one at a wrap. The other possible
        # contracted row is base_i-2, so the last four rows suffice.
        while last < min(base_i, 6 * (size - 2)):
            last, recent_row = next(smaller)
            recent[last] = recent_row
            recent.pop(last - 4, None)
        for j, base_j, s in indices:
            big = row[j]
            for di, dj, shift, mask, count in plan[r, s]:
                u, v = base_i - di, base_j - dj
                assert -10 <= u <= i and -10 <= v <= j and max(u, v) <= 6 * (size - 2)
                small = recent[u][v]
                for a, b in zip(big, small):
                    diff = (a ^ (b << shift)) & mask
                    if diff:
                        y, x = divmod((diff & -diff).bit_length() - 1, pitch)
                        raise AssertionError((size, x, y, i, j, u, v, shift))
                total += count
                outside += count - (big[3] & mask).bit_count()
    assert total == insertion_count(size - 2) and 0 < outside < total
    print(f"{size} -> {size-2}: {total:,} contractions, including {outside:,} outside.")


if __name__ == "__main__":
    check(43)
    check(45)
