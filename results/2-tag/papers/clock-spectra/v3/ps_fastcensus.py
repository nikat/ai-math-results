"""Exhaustive census by grouping nonempty structural cases by incidence."""
from collections import Counter, defaultdict
from itertools import product
import json
import sys

import clock_decide
import recognizer


def census(cap):
    """Only the early recognizer on nonempty rules is invariant under row shuffles."""
    alphabet = 'ABC'
    blocks = defaultdict(list)
    for n in range(cap+1):
        for letters in product(alphabet, repeat=n):
            w = ''.join(letters)
            blocks[''.join(sorted(w))].append(w)
    labels, routes = Counter(), Counter()
    for profiles in product(blocks, repeat=3):
        if '' not in profiles:
            early = recognizer.classify(dict(zip(alphabet,profiles)))
            if early != '?':
                weight = 1
                for x in profiles:
                    weight *= len(blocks[x])
                labels[early] += weight
                routes['structural'] += weight
                continue
        for rows in product(*(blocks[x] for x in profiles)):
            cls, route = clock_decide.decide(dict(zip(alphabet, rows)))
            labels[cls] += 1
            routes[route] += 1
    total = sum(labels.values())
    assert total == ((3**(cap+1)-1)//2)**3
    return {'cap':cap, 'renamings':False, 'tables':total, 'classes':dict(sorted(labels.items())),
            'routes':dict(sorted(routes.items()))}


if __name__=='__main__':
    print(json.dumps(census(int(sys.argv[1])), indent=2))
