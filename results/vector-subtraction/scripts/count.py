"""Count the finite verification domain without evaluating the game or importing Lean.

A cell has four coordinates X, Y, i, j. Legal cells need not be distinct
positions. Distinct positions are counted separately in each game.
This independent check of sizes is not used as a premise of the proof.
"""
from collections import Counter


def count(size):
    b = 2 * size - 1
    stop = max(6 * size, 4 * size + 10)
    width = stop + 10
    pitch = 101 if size == 49 else b
    counts = Counter(cells=(b * width)**2, packed=(pitch * width)**2)
    for i in range(-10, stop):
        for j in range(-10, stop):
            # Independent lower bounds on X and Y for fixed i and j.
            low_x = max(0, -2 * i - b * j)
            low_y = max(0, -b * i - 2 * j)
            if low_x >= b or low_y >= b:
                continue
            valid = (b - low_x) * (b - low_y)
            counts['legal'] += valid
            # Inverting the move matrix bounds both index differences
            # by (b-1)/(b-2) < 2. The only nonzero possibility, up to
            # sign, is (1,-1). Count it once with the positive first step.
            if i + 1 < stop and j > -10:
                counts['duplicates'] += max(0, 2 - low_x) * (b - max(b - 2, low_y))
            if size == 51:
                continue
            if i + 2 * size < stop and j + 2 < stop:
                if i >= j + 2:
                    counts['A'] += valid
                elif i in (j, j + 1):
                    counts['A'] += sum(
                        max(0, b - max(low_y, x + 2 - (b - 2) * (i - j)))
                        for x in range(low_x, b))
            if (2 <= min(i, j) and abs(i - j) < 2 * size and
                    max(i, j) + 2 * size + 2 < stop):
                counts['B'] += valid
    counts['distinct'] = counts['legal'] - counts['duplicates']
    return counts


def insertion_count():
    offsets = [49 - x // 2 for x in range(97)]
    residues = [max(0, i) % 49 for i in range(-10, 294)]

    def free(left, right):
        a = sum(t <= left or right <= t for t in offsets)
        b = sum(t <= left or right <= t for t in residues)
        return a * a * b * b

    # For each partition, take the largest mark on the left, or 0.
    return free(0, 7) + sum(free(c, c + 7) - free(c - 1, c + 7) for c in range(1, 43))


if __name__ == '__main__':
    totals = sum((count(size) for size in range(3, 52, 2)), Counter())
    totals['insertion'] = insertion_count()
    for label, value in totals.items():
        print(f'{label:12s} {value:>15,}')
    assert totals == Counter(
        cells=5773839680, packed=5847033152, legal=5466798640,
        duplicates=3455868, distinct=5463342772,
        A=998079730, B=1406388012, insertion=2453421884)
