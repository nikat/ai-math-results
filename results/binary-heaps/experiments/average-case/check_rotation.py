"""Exercise the actual 14+15 merge and both guarded states. Run without -O."""
from collections import Counter
from pathlib import Path
from random import Random
import runpy
import sys


def nested_functions(module):
    """Retain the builder's own closures and buffers after a 31-key run."""
    build = module['build_heap']
    context = {}

    def capture(frame, event, arg):
        if event == 'return' and frame.f_code is build.__code__:
            context.update(frame.f_locals)

    previous = sys.getprofile()
    try:
        sys.setprofile(capture)
        build(list(range(31)))
    finally:
        sys.setprofile(previous)
    return context


def ranks(keys):
    """One value in each gap of the sorted keys, including both extremes."""
    s = sorted(keys)
    yield s[0] - 1024
    for x, y in zip(s, s[1:]):
        assert y - x >= 2
        yield (x + y) // 2
    yield s[-1] + 1024


def test(path):
    module = runpy.run_path(str(path))
    A, B = module['A_MARK'], module['B_MARK']
    f = nested_functions(module)
    a, mark = f['a'], f['mark']
    merge, winner, kind7 = f['merge'], f['winner'], f['kind7']
    rng = Random(20261228)
    samples = {}
    # t = 14-maximum, u = 15-maximum, v = maximum underneath u.
    # Cover t>u>v, u>t>v and u>v>t, with both orientations of each pair.
    for _ in range(100000):
        a[:] = [-2, -1] + rng.sample(range(1024, 30*1024, 1024), 29)
        mark[:] = bytes(len(mark))
        for i in range(15, 3, -1):
            merge(i, 1 if i >= 8 else 2)
        w = winner(2)
        if (kind7(w), kind7(w ^ 1)) != (2, 2):
            continue
        merge(3, 3)
        if mark[3] not in (1, 2):
            continue
        t, u, v = a[w-1], a[2], a[winner(3)-1]
        samples[t > u, t > v, mark[2], mark[3]] = a[:], mark[:], t, u, v
        if len(samples) == 12:
            break
    assert len(samples) == 12

    def check(expected):
        assert a[0] == max(expected)
        if mark[1] in (A, B):
            side = 2 if mark[1] == A else 3
            assert mark[side] in (1, 2)
            p, q = a[winner(side)-1], a[(side ^ 1)-1]
            assert (p > q) == (mark[1] == A)
            assert a[0] > a[side-1] > max(p, q)
        f['finish'](1, 4)
        assert sorted(a) == sorted(expected)
        assert all(a[(j-1)//2] > a[j] for j in range(1, 31))

    counts = Counter()
    visits = Counter()

    def revisit(depth):
        """Try all ranks again whenever the first visit preserves A or B."""
        old, flags = a[:], mark[:]
        tag = flags[1]
        third = sorted(old)[-3]
        for z in ranks(old):
            a[:], mark[:] = old, flags
            state = f['visit'](1, 4, z, True)
            assert state == module['HIGH' if z > old[0] else 'LOW']
            assert mark[1] == (tag if z > third else 1)
            expected = old if z > old[0] else old[1:] + [z]
            visits[tag, depth] += 1
            saved = a[:], mark[:]
            check(expected)
            if depth == 1 and z > third:
                a[:], mark[:] = saved
                revisit(2)

    for base, flags, t, u, v in samples.values():
        for x in ranks(base[2:]):
            if t > u:
                branch = 'x<t' if x < t else 'x>t'
            else:
                branch = 'x<v' if x < v else 'v<x<u' if x < u else 'x>u'
            for y in ranks(base[2:] + [x]):
                a[:], mark[:] = [y, x] + base[2:], flags
                expected = a[:]
                f['rotated'](1)
                counts[branch] += 1
                tag = (A if t > u else B) if min(x, y) > max(t, u) else None
                if tag is None:
                    assert mark[1] not in (A, B)
                else:
                    assert mark[1] == tag
                saved = a[:], mark[:]
                check(expected)
                if tag is not None:
                    a[:], mark[:] = saved
                    revisit(1)
    assert len(counts) == 5 and sum(counts.values()) == 12*30*31
    for tag in A, B:
        assert visits[tag, 2] == 3*visits[tag, 1] > 0
    print('Rotations', sum(counts.values()), dict(counts))
    for label, tag in [('A', A), ('B', B)]:
        print(label, 'visits', visits[tag, 1], 'repeat visits', visits[tag, 2])
    print('All checks passed')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable assertions')
    path = Path(__file__).resolve().with_name('builder.py')
    test(Path(sys.argv[1]) if len(sys.argv) > 1 else path)
