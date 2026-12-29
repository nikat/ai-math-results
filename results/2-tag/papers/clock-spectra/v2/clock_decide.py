"""Bounded XOR clock classification for tables on up to three letters."""
from argparse import ArgumentParser
from collections import Counter
from itertools import permutations, product
import json

import eraser
import irr_classify
import ps_pair
import recognizer
import singleton_source
import sink_closed
import sink_four


def _pair(table):
    """Handle an irreducible critical pair feeding a copying singleton."""
    for a, b, c in permutations(table):
        if table[c] != c:
            continue
        code = str.maketrans(a+b+c, 'ABC')
        x, y = table[a].translate(code), table[b].translate(code)
        counts = x.count('A'), x.count('B'), y.count('A'), y.count('B')
        if counts in ((1, 1, 2, 0), (1, 2, 1, 0)):
            return 'I', 'odd trace pair'
        if counts == (0, 1, 4, 0):
            return sink_four.four_pair(x, y), 'four copies'
        if counts == (0, 2, 2, 0):
            return ps_pair.double_pair(x, y), 'double pair'
        if counts == (1, 1, 1, 1):
            return ps_pair.equal_pair(x, y), 'equal pair'
    return None


def decide(table):
    """Return the spectrum label and the route used. The early recognizer is completed by the critical cases."""
    early = recognizer.classify(table)
    if early != '?':
        return early, 'structural'
    p, _ = recognizer.reduce_table(table)
    if '' in p.values():
        return eraser.decide(p)[0], 'eraser'
    closed = sink_closed.closed(p)
    if closed is not None:
        return closed, 'closed component'
    single = singleton_source.decide(p)
    if single is not None:
        return single, 'singleton'
    pair = _pair(p)
    if pair is not None:
        return pair
    return irr_classify.decide(p)[0], 'irreducible'


def classify(table):
    """Return the label alone. Keys must be single characters."""
    return decide(table)[0]


def contains(table, prefix, period):
    """Test prefix followed by period repeated forever, in chronological order.

    Both arguments are binary strings. The period must be nonempty.
    Neither the prefix nor the period has to be minimal.
    """
    if not (isinstance(prefix, str) and isinstance(period, str)):
        raise TypeError('prefix and period must be strings')
    if not period or (set(prefix) | set(period)) - {'0', '1'}:
        raise ValueError('expected a binary prefix and a nonempty binary period')

    # Nonzero coefficients of q in the classification theorem, over F_2.
    offsets = {'I': (0,), 'II': (1,), 'III': (2,), 'IV': (1, 2),
               'V': (3,), 'VI': (2, 3), 'VII': (1, 3)}[classify(table)]
    n, p = len(prefix), len(period)

    def bit(i):
        return int(prefix[i] if i < n else period[(i - n) % p])

    # Every summand, hence q(S)m itself, is p-periodic from n on.
    return all(sum(bit(i + j) for j in offsets) % 2 == 0 for i in range(n + p))


def census(cap, renamings=False):
    """Run every triple of rules of lengths zero through cap, including erasers."""
    if cap < 0:
        raise ValueError('negative cap')
    alphabet = 'ABC'
    names = [str.maketrans(alphabet, ''.join(p)) for p in permutations(alphabet)]
    words = [''.join(w) for j in range(cap+1) for w in product(alphabet, repeat=j)]
    labels, routes = Counter(), Counter()
    for rules in product(words, repeat=3):
        table = dict(zip(alphabet, rules))
        label, route = decide(table)
        if renamings:
            # Together with the original input this checks all six permutations.
            for code in names[1:]:
                other = {c.translate(code): w.translate(code) for c, w in table.items()}
                actual = classify(other)
                if actual != label:
                    raise AssertionError((table, label, other, actual))
        labels[label] += 1
        routes[route] += 1
    return {'cap': cap, 'renamings': renamings, 'tables': sum(labels.values()),
            'classes': dict(sorted(labels.items())), 'routes': dict(sorted(routes.items()))}


def main():
    parser = ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('table', nargs='?', type=json.loads, help='JSON rule dictionary')
    group.add_argument('--census', type=int, metavar='CAP', help='maximum rule length')
    parser.add_argument('--renamings', action='store_true', help='check all renamings during a census')
    options = parser.parse_args()
    if options.census is not None:
        result = census(options.census, options.renamings)
    else:
        if options.renamings:
            parser.error('--renamings requires --census')
        label, route = decide(options.table)
        result = {'class': label, 'route': route}
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main()
