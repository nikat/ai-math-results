"""Count the finite verification domain without evaluating the game or importing Lean.

A cell has four coordinates X, Y, i, j. Legal cells need not be distinct
positions. Distinct positions are counted separately in each game.
This independent check of sizes is not used as a premise of the proof.
"""
from collections import Counter


def count(size):
    b = 2 * size - 1
    stop = 6 * size + 1
    width = stop + 10
    pitch = 85 if size == 41 else b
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
            if size == 43:
                continue
            if i <= 4 * size and (j <= 0 or i <= j + 2):
                if i >= j + 2:
                    counts['A'] += valid
                elif i in (j, j + 1):
                    counts['A'] += sum(
                        max(0, b - max(low_y, x + 2 - (b - 2) * (i - j)))
                        for x in range(low_x, b))
            if 0 <= j <= 4:
                radius = 2 if j == 0 else size if j == 1 else 2 * size
                if 0 <= i - j < radius:
                    counts['B'] += valid
                if (j == 0 and 2 <= i < size) or (j == 1 and size < i <= 2 * size):
                    counts['failures'] += 1
    counts['distinct'] = counts['legal'] - counts['duplicates']
    return counts


def insertion_count(size=41):
    offsets = [size - x // 2 for x in range(2 * size - 1)]
    residues = [max(0, i) % size for i in range(-10, 6 * size + 1)]

    def free(left, right):
        a = sum(t <= left or right <= t for t in offsets)
        b = sum(t <= left or right <= t for t in residues)
        return a * a * b * b

    # For each partition, take the largest mark on the left, or 0.
    return free(0, 7) + sum(free(c, c + 7) - free(c - 1, c + 7) for c in range(1, size - 6))


if __name__ == '__main__':
    totals = sum((count(size) for size in range(3, 44, 2)), Counter())
    totals['insertion'] = insertion_count()
    for label, value in totals.items():
        print(f'{label:12s} {value:>15,}')
    assert totals == Counter(
        cells=2550147509, packed=2594004045, legal=2392374929,
        duplicates=2126128, distinct=2390248801, A=33129840,
        B=10631360, failures=840, insertion=1084031709)
