#!/usr/bin/env python3
"""Two consecutive heights give a faster certified tail for the eight prices.

The local prices, the two routing calculations and the independent
height-50 table check come from check_v2. All operations are rational.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
import re

from check_v2 import check_paper, inputs, contributions, route


def extrapolate(k, previous, current):
    """The theorem applies for k >= 9. The inputs are exact S_(k-1), S_k."""
    assert k >= 9
    center = 2*current-previous+F(1, 1 << k)
    bound = F(128*(k+32), 1 << (2*k))
    return center-bound, center+bound


def constant(k, previous, current):
    """Limit of 2^(k+1) (rho-S_k)-k, before finite-batch errors."""
    estimate = (1 << (k+1))*(current-previous)-k+2
    radius = F(128*(3*k+98), 1 << k)
    lo, hi = extrapolate(k, previous, current)
    rest = F(128*(k+34), 1 << k)
    assert estimate-radius == (1 << (k+1))*(lo-current)-k-rest
    assert estimate+radius == (1 << (k+1))*(hi-current)-k+rest
    return estimate-radius, estimate+radius


def run(k):
    data = inputs(k-5)
    # Small heights use just their own lists, without any height-50 input.
    values = {}
    todo = set(range(max(8, k-2), k+1))
    if k >= 50:
        table, lower, upper = check_paper(data)
        values[50] = sum(table)
        todo.add(49)
    for h in sorted(todo-values.keys()):
        print("Computing both routing recurrences and all eight prices at height", h)
        values[h] = sum(contributions(h, data, route(h)))
    left, right = extrapolate(k, values[k-1], values[k])
    if k >= 50:
        lo, hi = extrapolate(50, values[49], values[50])
        assert lower <= lo <= hi <= upper
        assert max(left, lo) <= min(right, hi)
    for h in sorted(values):
        if h-1 not in values:
            continue
        lo, hi = extrapolate(h, values[h-1], values[h])
        assert max(left, lo) <= min(right, hi)
        single = values[h]+F(h-4, 1 << (h+1)), values[h]+F(h+10, 1 << (h+1))
        assert max(single[0], lo) <= min(single[1], hi)
        if h+1 in values:
            # Check the second difference before the geometric tail sum.
            delta = 2*values[h+1]-3*values[h]+values[h-1]-F(1, 1 << (h+1))
            assert abs(delta) <= F(2364+85*h, 1 << (2*h))
    digits = max(19, (3*k)//5)
    scale = 10**digits
    low, high = left*scale//1, -(-right*scale//1)
    expected = {
        26: (15189763059132343814, 15189763059165312998),
        28: (15189763059147754279, 15189763059149885908),
        50: (1518976305914881949016302309314, 1518976305914881949016302325875),
        64: (151897630591488194901630231758787726391,
             151897630591488194901630231758787733615),
    }
    if k in expected:
        assert (low, high) == expected[k]
    if k >= 26:
        assert F("1.518976305912613") <= left and right <= F("1.518976305944523")
    if k >= 28:
        assert right < F("1.518976305915")
    src = Path(__file__).with_name("supplement.tex")
    if src.is_file() and k >= 64:
        tex = src.read_text().split(r"\label{eq:fast}")[1]
        a, b = map(F, re.findall(r"1\.5189763059[0-9]+", tex))
        assert a < F(low, scale) and F(high, scale) < b
    note = Path(__file__).with_name("two-heights.md")
    if note.is_file() and k in expected:
        assert f"| {k} | $10^{{{digits}}}$ | {low} | {high} |" in note.read_text()
    beta_lo, beta_hi = constant(k, values[k-1], values[k])
    # Intersect the enclosures across heights. The signed bound in
    # the manuscript implies -4 <= beta <= 10, including at small k.
    common_lo, common_hi = -4, 10
    for h in sorted(values):
        # Substitute the final rho bounds into each tail.
        rest = F(128*(h+34), 1 << h)
        common_lo = max(common_lo, (1 << (h+1))*(left-values[h])-h-rest)
        common_hi = min(common_hi, (1 << (h+1))*(right-values[h])-h+rest)
        if h-1 in values:
            lo, hi = constant(h, values[h-1], values[h])
            common_lo = max(common_lo, lo)
            common_hi = min(common_hi, hi)
        assert common_lo <= common_hi
    beta_digits = max(3, (3*k)//10-4)
    beta_scale = 10**beta_digits
    bl, bu = beta_lo*beta_scale//1, -(-beta_hi*beta_scale//1)
    if note.is_file() and k in expected:
        assert f"| {k} | $10^{{{beta_digits}}}$ | {bl} | {bu} |" in note.read_text()
    print(f"{bl} <= 10^{beta_digits} beta <= {bu}")
    print(f"Height {k}. Only the final endpoints are rounded.")
    print(f"{low} <= 10^{digits} rho <= {high}")
    return low, high


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--height", type=int, default=50, help="last height, at least 9")
    height = cli.parse_args().height
    if not __debug__ or height < 9:
        cli.error("Run with assertions enabled and --height at least 9.")
    run(height)
