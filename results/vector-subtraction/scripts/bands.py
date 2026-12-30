"""Independent physical-coordinate tests of the threshold for every width
through three full increments and two further steps in six games.

No move-coordinate tables, bit masks or Lean objects are read.
"""

if not __debug__:
    raise RuntimeError("Run without -O")


def direct(b, max_x, max_y):
    grid = [bytearray(max_y + 1) for _ in range(max_x + 1)]
    h = b + 2
    for x, row in enumerate(grid):
        for y in range(max_y + 1):
            options = (grid[x - 2][y - b] if x >= 2 and y >= b else 4,
                       grid[x - b][y - 2] if x >= b and y >= 2 else 4,
                       grid[x - h][y - h] if x >= h and y >= h else 4)
            value = 0
            while value in options:
                value += 1
            row[y] = value
    return grid


def check(m):
    b = 4 * m + 1
    h, s = b + 2, b - 2
    p, r = 4 * b + 2, b * (b + 1) + 4
    q, w = p + r, r - p
    max_d = 3 * w + 2 * s + 1
    max_x = 4 * p + h
    grid = direct(b, max_x + q, max_x + max_d + q)
    z = h * (2 * m + 1) + b - 1
    assert (grid[z][z + 1], grid[z + p][z + 1 + r]) == (1, 3)
    assert (grid[p - 1][r], grid[p - 1 + q][r + q]) == (2, 3)
    observed = 0
    for d in range(max_d + 1):
        for x in range(max_x + 1):
            y = x + d
            if d >= 2:
                assert grid[x][y] == grid[x + p][y + r], (b, x, y)
            if grid[x][y] != grid[x + q][y + q]:
                observed = max(observed, x + 1)
        # Equivalent endpoint convention with remainder in [0,b-2].
        k = max(0, (d - 1) // s)
        n, a = divmod(k, b - 1)
        expected = n * p + 2 * a + h * ((a > 0) + (a >= 2 * m))
        assert observed == expected, (b, d, observed, expected)
        if d > 1 and (d - 1) % s == 0:
            x = expected - 1
            assert grid[x][x + d] != grid[x + q][x + d + q], (b, x, d)
    print(f"b = {b:2d}: all {max_d + 1:,} widths and 0 <= x <= {max_x} passed.")
    return max_d + 1


if __name__ == "__main__":
    total = sum(check(m) for m in range(1, 7))
    print(f"Verified {total:,} finite bands directly.")
