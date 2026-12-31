"""Three synchronized walks for the sum recurrence in ClockSpectra.md §9."""
from collections import defaultdict
from itertools import product


def access(parents, targets):
    """A shortest word to one of the targets, without regard to other paths."""
    queue = list(targets)
    paths = {t: ((), t) for t in queue}
    for t in queue:
        w, end = paths[t]
        for x, s in parents[t]:
            if s not in paths:
                paths[s] = (x,) + w, end
                queue.append(s)
    return paths


def block(rows, p, q, back_p, back_q):
    """A nonempty block from p to p and q, and from q to q, if one exists.

    Choose different first occurrences from p. After that, ordinary
    reachability on triples suffices. Omit vertices that cannot reach
    their respective targets even without synchronization.
    """
    target = p, q, q
    queue, paths = [], {}

    def add(triples, w):
        for t in triples:
            if t[0] in back_p and t[1] in back_q and t[2] in back_q and t not in paths:
                paths[t] = w
                queue.append(t)

    for x, row in enumerate(rows):
        add(((a, b, c) for i, a in enumerate(row[p]) for j, b in enumerate(row[p])
             if i != j for c in row[q]), (x,))
    for t in queue:
        if t == target:
            return paths[t]
        for x, row in enumerate(rows):
            add(product(*(row[s] for s in t)), paths[t] + (x,))
    return None


def witnesses(states, rows, terminal):
    """Map every unbounded state i to (u,p,v,q,w) with value(u v^k w,i) ≥ k.

    Each of rows[0] and rows[1] maps a state to a sequence of child states.
    Terminal states have positive empty-input value. Each list element is
    an occurrence, so removing duplicate children is generally incorrect.
    """
    parents = defaultdict(list)
    for x, row in enumerate(rows):
        for i in states:
            for j in row[i]:
                parents[j].append((x, i))
    live = access(parents, terminal)
    if not any(sum(t in live for t in row[i]) >= 2 for i in live for row in rows):
        return {}
    # Both p and q lie on cycles. Any choice of q must be reachable from p.
    back = {}
    for i in live:
        ancestors = access(parents, [i])
        if any(t in ancestors for row in rows for t in row[i]):
            back[i] = ancestors
    loops = {}
    covered = set()
    for p in back:
        if p in covered or all(len(row[p]) < 2 for row in rows):
            continue
        for q in back:
            if p in back[q]:
                v = block(rows, p, q, back[p], back[q])
                if v is not None:
                    loops[p] = v, q, live[q][0]
                    covered.update(back[p])  # all ancestors can reach this block
                    break
    return {i: (u, p, *loops[p]) for i, (u, p) in access(parents, loops).items()}
