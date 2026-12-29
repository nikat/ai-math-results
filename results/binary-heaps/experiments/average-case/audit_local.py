"""Symbolic comparison-tree check of the lower block recurrences.

Run python3 audit_local.py DIR where DIR contains builder.py and bound.py.
with assertions enabled. The argument defaults to the directory of this script.
Uses only the standard library. No source files are changed.
"""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled")
if len(sys.argv) > 2:
    raise SystemExit("Expected at most one directory argument")
directory = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).parent
if not all((directory / name).is_file() for name in ("builder.py", "bound.py")):
    raise SystemExit("Pass the directory containing both builder.py and bound.py")
sys.path.insert(0, str(directory.resolve()))
import builder as h
import bound as b


@cache
def closures(n):
    """Capture the actual nested functions and reusable arrays from build_heap."""
    result = {}

    def capture(frame, event, arg):
        if event == "return" and frame.f_code is h.build_heap.__code__:
            result.update(frame.f_locals)

    previous = sys.getprofile()
    try:
        sys.setprofile(capture)
        h.build_heap(list(range(n)))
    finally:
        sys.setprofile(previous)
    assert not any(result["pending"])
    return result


class DecisionTree:
    """Run deterministic branches again, replacing every key test by order inference."""

    def __init__(self, initial):
        self.initial = initial
        self.stack = [[]]

    def restart(self):
        self.path = self.stack.pop()
        self.position = self.tests = 0
        self.order = self.initial.copy()

    def compare(self, i, j):
        assert i != j
        self.tests += 1
        order = self.order
        if (order[i] >> j) & 1:
            return True
        if (order[j] >> i) & 1:
            return False
        if self.position == len(self.path):
            self.stack.append(self.path + [False])
            self.path.append(True)
        answer = self.path[self.position]
        self.position += 1
        if not answer:
            i, j = j, i
        # Add i > j and all new consequences of that edge.
        below = order[j] | (1 << j)
        for u, old in enumerate(order):
            if u == i or (old >> i) & 1:
                order[u] |= below
        return answer


class Key(int):
    def __gt__(self, other):
        return self.tree.compare(self, other)


def physical_marks(s):
    """Use the left direction for D and the left G position for Q."""
    marks = bytearray(1 << b.height[s])

    def visit(z, i):
        assert len(b.S[z]) == 1
        tag, x, y, _ = b.S[z][0]
        marks[i] = (0, 1, 3, h.A_MARK, h.B_MARK)[tag]
        if tag == b.B:
            x, y = y, x
        if x:
            visit(x, 2 * i)
            visit(y, 2 * i + 1)

    visit(s, 1)
    return marks


def closure(a, marks, free, external):
    """Reconstruct the strict descendant sets described by a physical state."""
    order = [0] * (len(a) + int(external is not None))

    def visit(i, loose):
        key = a[i - 1]
        if 2 * i > len(a):
            return 1 << key
        tag = marks[i]
        left = visit(2 * i, tag == 3)
        right = visit(2 * i + 1, tag == 4)
        if tag == 1:
            order[a[2 * i - 1]] |= right
        if tag == 2:
            order[a[2 * i]] |= left
        if tag in (h.A_MARK, h.B_MARK):
            side = 2 * i + int(tag == h.B_MARK)
            assert marks[side] in (1, 2, h.A_MARK, h.B_MARK)
            under = 2 * side + int(marks[side] in (2, h.B_MARK))
            sibling = a[(side ^ 1) - 1]
            guard = a[side - 1]
            p = a[under - 1]
            order[guard] |= left if tag == h.B_MARK else right
            if tag == h.A_MARK:
                order[p] |= right
            else:
                order[sibling] |= right ^ (1 << guard)
        if not loose:
            order[key] = left | right
        return (1 << key) | left | right

    inside = visit(1, free)
    if external is not None:
        order[external] = inside
    return order


def hook_product(order):
    """For a forest on N keys the number of extensions is N! / hook_product."""
    result = 1
    for descendants in order:
        result *= 1 + descendants.bit_count()
    return result


def replay(k, marks, action):
    n = b.M(k)
    keys = list(map(Key, range(n)))
    x = Key(n)
    if action == "rotate":
        # The 31st and 15th slots hold two separately free keys.
        initial = closure(keys, marks, True, None)
        initial[keys[1]] = 0
    elif action == "finish":
        initial = closure(keys, marks, False, None)
    else:
        initial = closure(keys, marks, False, x)
        if action == "L":
            initial[x] = 0
            initial[0] |= 1 << x
    old = hook_product(initial)
    events = defaultdict(Fraction)
    price = Fraction(0)
    leaves = 0
    f = closures(n)
    tree = Key.tree = DecisionTree(initial)
    while tree.stack:
        tree.restart()
        f["a"][:] = keys
        f["mark"][:] = marks
        external = None
        free = False
        if action == "rotate":
            f["rotated"](1)
        elif action == "finish":
            f["finish"](1, k)
        else:
            state = f["visit"](1, k, x, True)
            assert (state == h.HIGH) == (action == "H")
            free = state == h.ISSUE
            external = x if action == "H" else Key(0)
        all_keys = f["a"] + ([] if external is None else [external])
        assert sorted(all_keys) == list(range(len(initial)))
        assert tree.position == len(tree.path)
        final = closure(f["a"], f["mark"], free, external)
        if action == "finish":
            # At completion some known order relations can be forgotten.
            assert all(u & v == v for u, v in zip(tree.order, final))
        else:
            assert final == tree.order, (action, k, marks, tree.path)
        mass = Fraction(old, hook_product(tree.order))
        events[free, f["string"](1, k)] += mass
        price += tree.tests * mass
        leaves += 1
    assert sum(events.values()) == 1
    return price, events, leaves


def add_law(events, state, free, weight):
    if state:
        for z, p in b.flat(state).items():
            events[free, b.fmt(z)] += weight * p


def predicted(s, action):
    if action == "finish":
        return b.finish(s), None
    events = defaultdict(Fraction)
    if b.height[s] == 5:
        c, z = b.visit(s, action)
        add_law(events, z, False, 1)
    elif action == "H":
        c, z = b.high(s, True)
        add_law(events, z, False, 1)
    else:
        c, p, z, g = b.low(s, True)
        add_law(events, z, False, p)
        add_law(events, g, True, 1 - p)
    return c, events


def check_family(name, states, finish=False):
    total = 0
    for s in states:
        for action in (("L", "H", "finish") if finish else ("L", "H")):
            cost, outputs, leaves = replay(b.height[s], physical_marks(s), action)
            price, law = predicted(s, action)
            assert cost == price, (b.fmt(s), action, cost, price)
            if law is not None:
                assert law == outputs, (b.fmt(s), action)
            total += leaves
    print(name, "states", len(states), "paths", total, flush=True)
    return total


def children(k, pool):
    return [b.node(k, tag, x, y)
            for x in pool for y in pool for tag in (b.U, b.D, b.Q)
            if tag == b.D or (tag == b.U and x <= y)
            or (tag == b.Q and b.S[x][0][0] == b.D)]


def rotations():
    types = b.initialize()
    w = b.node(3, b.D, types[2], types[2])
    pairs = [(tag, x, y) for x in types for y in types for tag in (b.U, b.D)
             if tag == b.D or x <= y]
    total = 0
    for tag, x, y in pairs:
        u = b.node(3, tag, x, y)
        state = b.node(4, b.U, w, u)
        v, events, leaves = replay(4, physical_marks(state), "rotate")
        c, z = b.step4(w, u, types)
        law = defaultdict(Fraction)
        add_law(law, z, False, 1)
        assert v == c and law == events, (b.fmt(u), v, c)
        total += leaves
    print("Held rotations", "states", len(pairs), "paths", total, flush=True)
    return total



def inventory():
    """Check the rational intermediate values reported for the lower inventory."""
    types = b.initialize()
    codes = defaultdict(Fraction)
    nonheld = [(0, 3, 7992), (0, 0, 4), (1, 1, 2000),
               (3, 3, 12004), (4, 4, 4000)]
    for i, j, count in nonheld:
        for x, y in ((i, j), (j, i)):
            state = b.node(3, b.D, types[x], types[y])
            _, out = b.fill(state, False)
            for case, p in b.flat(out).items():
                t, u, v, _ = b.S[case][0]
                first, second = types.index(u), types.index(v)
                assert t in (b.D, b.U)
                if t == b.U:
                    first, second = sorted((first, second))
                code = 25 * int(t == b.D) + 5 * first + second
                codes[code] += p * Fraction(count, 42000)
    assert sum(codes.values()) == Fraction(26, 21)
    assert codes[13] == Fraction(9998, 39375)
    assert codes[18] == Fraction(3667, 13125)
    left18 = sum(codes.values()) - codes[13] - Fraction(16, 21)
    assert left18 == Fraction(8752, 39375)
    assert (codes[13] - left18) / 2 == Fraction(623, 39375)

    def check_costs(z, expected):
        price, state = z
        tags = [0] * 5
        for t, _, _, p in b.S[state]:
            tags[t] += p
        row = [price] + tags
        assert row == list(map(Fraction, expected.split()))
        print("Charge and U D Q A B fractions", *row, flush=True)
        return state

    initial = check_costs(b.initial4(),
        "8679843293/212388750 614/651 77/1395 0 32/40455 16/18879")
    left = right = 0
    for s, p in b.flat(initial).items():
        code = b.fmt(s)
        if code.startswith("DUUuuUuu"):
            left += p
        if code.startswith(("DDDd", "ADDd", "BDDd")):
            right += p
    assert left == Fraction(64, 9765)
    assert right == Fraction(2, 315)
    check_costs(b.initial(5),
        "10169638651601/116601423750 19406/19845 29/1323 0 8/80703 124/1210545")


def main():
    s1 = [b.node(1, t) for t in (b.U, b.D)]
    s2 = children(2, s1)
    s3 = children(3, s2)
    total = check_family("Heights 1 to 3", s1 + s2 + s3, True)
    q3 = [s for s in s3 if b.S[s][0][0] == b.Q]
    d3 = [s for s in s3 if b.S[s][0][0] == b.D]
    q4 = [b.node(4, b.Q, d, q) for d, q in zip(d3, q3)]
    total += check_family("Nested Q4", q4, True)
    d4 = [b.node(4, b.D, q, q) for q in q3]
    q5 = [b.node(5, b.Q, d, q) for d, q in zip(d4, q4)]
    total += check_family("Nested Q5", q5)
    _, law = b.initial4()
    all4 = list(b.flat(law))
    total += check_family("Initial 31", all4)
    left = [i for i in all4 if b.fmt(i).startswith("DUUuuUuu")]
    right = [i for i in all4 if b.fmt(i).startswith(("DDDd", "ADDd", "BDDd"))]
    open_left = [b.node(5, t, a, c) for a in left for c in right for t in (b.A, b.B)]
    open_right = [b.node(5, b.B, c, a) for a in left for c in right]
    total += check_family("First group open", open_left)
    total += check_family("Second group open", open_right)
    total += rotations()
    inventory()
    print("All checks passed. Terminal comparison paths", total)


if __name__ == "__main__":
    main()
