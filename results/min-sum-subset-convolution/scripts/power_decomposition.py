"""Exact, uniform power decompositions for integer three-tensors.

Dense toy implementation. All indices are row major. A factor term is a
triple of integer vectors, with all signs and weights on the last axis.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import gcd, prod


def mixed_entry(prefix, suffix, mask, counts, left, right, output):
    """Entry for a selected split of the mixed tensor, using integer bitsets.

    The caller supplies its prefix and suffix, and the prefix mask at the
    selected local address. Counts are (a,b,u,v). The split is implicit
    in output = (row, shifted first prefix, second prefix).
    """
    a, b, u, v = counts
    row, first = left
    row_out, shifted, second = output
    x, y = first & suffix, right & suffix
    return int(row == row_out and second == (right & prefix)
               and not (shifted & (second | ~prefix))
               and (first & prefix).bit_count() == a and second.bit_count() == b
               and shifted == ((first & prefix) ^ (mask & prefix & ~second))
               and x.bit_count() == u and y.bit_count() == v
               and not (x & y) and (x | y) == suffix)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def bezout(a, b):
    """Return g, x, y with g = gcd(a,b) = ax + by for a,b >= 0."""
    x, y, u, v = 1, 0, 0, 1
    while b:
        q = a // b
        a, b = b, a - q * b
        x, u, y, v = u, x - q * u, v, y - q * v
    return a, x, y


def congruence(columns, target, modulus):
    """Solve a system over Z/modulus, allowing non-unit pivots."""
    cols = [[v % modulus for v in col] for col in columns]
    rhs = [v % modulus for v in target]
    history = []
    for i in range(len(rhs)):
        changes = []
        for j in range(1, len(cols)):
            x, y = cols[0][i], cols[j][i]
            if y == 0:
                continue
            g, a, b = bezout(x, y)
            c, d = -y // g, x // g
            pairs = list(zip(cols[0], cols[j]))
            cols[0] = [(a*p + b*q) % modulus for p, q in pairs]
            cols[j] = [(c*p + d*q) % modulus for p, q in pairs]
            changes.append((j, a, b, c, d))
        p = cols[0][i]
        common = gcd(p, modulus)
        if rhs[i] % common:
            return None
        step = modulus // common
        z = (rhs[i] // common * pow(p // common, -1, step)) % step if step > 1 else 0
        rhs = [(x-z*y) % modulus for x, y in zip(rhs, cols[0])]
        cols[0] = [(step*y) % modulus for y in cols[0]]
        history.append((changes, z, step))
    result = [0] * len(cols)
    for changes, z, step in reversed(history):
        result[0] = (z + step * result[0]) % modulus
        for j, a, b, c, d in reversed(changes):
            x, y = result[0], result[j]
            result[0], result[j] = (a*x+c*y) % modulus, (b*x+d*y) % modulus
    return result


def independent_minor(columns):
    """Select independent columns with matching pivot rows over Q."""
    rows, basis, vectors = [], [], []
    for j, col in enumerate(columns):
        v = list(map(Fraction, col))
        for i, u in zip(rows, vectors):
            if v[i]:
                v = [a - v[i]*b for a, b in zip(v, u)]
        if any(v):
            i = next(i for i, value in enumerate(v) if value)
            rows.append(i)
            basis.append(j)
            vectors.append([x / v[i] for x in v])
            if len(rows) == len(col):
                break
    return rows, basis


def scaled_inverse(mat):
    """Return H = |det(mat)| and the integer matrix H times the inverse."""
    n = len(mat)
    work = [list(map(Fraction, row)) + [Fraction(i == j) for j in range(n)]
            for i, row in enumerate(mat)]
    det = Fraction(1)
    for i in range(n):
        pivot = next(j for j in range(i, n) if work[j][i])
        work[i], work[pivot] = work[pivot], work[i]
        det *= work[i][i]
        work[i] = [x / work[i][i] for x in work[i]]
        for j in range(n):
            if j != i and work[j][i]:
                work[j] = [x - work[j][i]*y for x, y in zip(work[j], work[i])]
    h = abs(int(det))
    return h, [[int(h*x) for x in row[n:]] for row in work]


def integer_span(columns, target):
    """Find c with columns @ c = target over Z, or return None."""
    if not any(target):
        return [0] * len(columns)
    rows, basis = independent_minor(columns)
    if not rows:
        return None
    h, inverse = scaled_inverse([[columns[j][i] for j in basis] for i in rows])

    def project(col):
        part = [col[i] for i in rows]
        return [dot(row, part) for row in inverse]

    u = project(target)
    if any(sum(columns[j][i]*v for j, v in zip(basis, u)) != h * y
           for i, y in enumerate(target)):
        return None
    result = [0] * len(columns)
    if any(v % h for v in u):
        images = [project(col) for col in columns]
        result = congruence(images, u, h)
        if result is None:
            return None
        u = [x - dot(row, result) for x, row in zip(u, zip(*images))]
    for j, x in zip(basis, u):
        if x % h:
            raise ArithmeticError("nonintegral lift")
        result[j] += x // h
    if any(dot(row, result) != y for row, y in zip(zip(*columns), target)):
        raise ArithmeticError("integer span verification failed")
    return result


def evaluate(shape, terms):
    return tuple(sum(x[i] * y[j] * z[l] for x, y, z in terms)
                 for i, j, l in product(*map(range, shape)))


def kron(vectors):
    return tuple(map(prod, product(*vectors)))


def tensor_power(shape, data, k):
    """Kronecker power with like axes grouped together."""
    _, b, c = shape
    return tuple(prod(data[(i*b+j)*c+l] for i, j, l in zip(*words))
                 for words in product(*(product(range(d), repeat=k) for d in shape)))


def unit_vector(size, index):
    return tuple(int(i == index) for i in range(size))


def direct(shape, data):
    a, b, c = shape
    for i, j in product(range(a), range(b)):
        start = (i*b + j)*c
        z = tuple(data[start:start+c])
        if any(z):
            yield unit_vector(a, i), unit_vector(b, j), z


def partitions(t, r):
    """Unlabelled partitions into exactly r nonempty classes."""
    if not 1 <= r <= t:
        return
    stack = [((), 0)]
    while stack:
        word, used = stack.pop()
        if len(word) == t:
            yield word
            continue
        if used < r:
            stack.append((word + (used,), used+1))
        if used + t - len(word) > r:
            for j in reversed(range(used)):
                stack.append((word + (j,), used))


def cells(words, partition):
    """Indices of words with identical per-class histograms."""
    groups = {}
    for i, w in enumerate(words):
        key = tuple(sorted(zip(partition, w)))
        groups.setdefault(key, []).append(i)
    return list(map(tuple, groups.values()))


def rectangles(xs, ys, t, r):
    seen = set()
    for size in range(1, r+1):
        for partition in partitions(t, size):
            for x, y in product(cells(xs, partition), cells(ys, partition)):
                if (x, y) not in seen:
                    seen.add((x, y))
                    yield x, y


def sector(xs, ys, t, r, fibers):
    """Solve all nonzero output slices for one pair of total histograms."""
    blocks = list(rectangles(xs, ys, t, r))
    cols = []
    for x, y in blocks:
        v = [0] * (len(xs)*len(ys))
        for i, j in product(x, y):
            v[i*len(ys)+j] = 1
        cols.append(v)
    coeffs = {}
    for z, f in fibers.items():
        c = integer_span(cols, f)
        if c is None:
            return None
        for idx, coeff in enumerate(c):
            if coeff:
                coeffs.setdefault(idx, {})[z] = coeff
    return [(blocks[idx], cs) for idx, cs in coeffs.items()]


def histogram_groups(d, t):
    words = list(product(range(d), repeat=t))
    return [(ids, [words[i] for i in ids]) for ids in cells(words, (0,)*t)]


@dataclass
class Group:
    k: int
    t: int
    r: int
    terms: tuple


def build_group(shape, data, k, t, r):
    """Return a decomposition of T^(k*t), or None if a slice fails."""
    if (len(shape) != 3 or min(*shape, k, t, r) < 1
            or len(data) != prod(shape) or r > min(t, (shape[0]*shape[1])**k)):
        raise ValueError("bad shape, parameters or data length")
    a, b, c = (d**k for d in shape)
    power = tensor_power(shape, data, k*t)
    if r == t:
        return Group(k, t, r, tuple(direct((a**t, b**t, c**t), power)))
    result = []
    for (ix, xs), (iy, ys) in product(histogram_groups(a, t), histogram_groups(b, t)):
        fibers = {}
        for pos, (i, j) in enumerate(product(ix, iy)):
            base = (i*b**t+j)*c**t
            for z, w in enumerate(power[base:base+c**t]):
                if w:
                    if z not in fibers:
                        fibers[z] = [0] * (len(ix)*len(iy))
                    fibers[z][pos] = w
        if not fibers:
            continue
        sol = sector(xs, ys, t, r, fibers)
        if sol is None:
            return None
        for (x, y), coeffs in sol:
            bitx, bity = [0]*(a**t), [0]*(b**t)
            for i in x:
                bitx[ix[i]] = 1
            for j in y:
                bity[iy[j]] = 1
            result.append((tuple(bitx), tuple(bity),
                           tuple(coeffs.get(z, 0) for z in range(c**t))))
    return Group(k, t, r, tuple(result))


def choose_group(shape, data, s):
    """Minimize the emitted length among a finite set of successful formulas."""
    if s < 1:
        raise ValueError("need a positive group length")
    best = None
    for k in range(1, s+1):
        t, rest = divmod(s, k)
        tail = tuple(direct(tuple(d**rest for d in shape), tensor_power(shape, data, rest)))
        for r in range(1, min(t, (shape[0]*shape[1])**k)+1):
            group = build_group(shape, data, k, t, r)
            if group is None:
                continue
            if best is None or len(group.terms)*len(tail) < len(best.terms):
                terms = tuple(tuple(kron(pair) for pair in zip(x, y))
                              for x, y in product(group.terms, tail))
                best = Group(k, t, r, terms)
    return best


@dataclass
class Plan:
    shape: tuple
    group: Group
    width: int
    copies: int
    tail: tuple

    @property
    def length(self):
        return len(self.group.terms)**self.copies * len(self.tail)

    def coefficient(self, term, axis, index):
        """One entry of one factor, without expanding the whole power."""
        h = self.width
        if not 0 <= term < self.length or not 0 <= axis < 3 or index < 0:
            raise IndexError
        term, last = divmod(term, len(self.tail))
        index, pos = divmod(index, len(self.tail[last][axis]))
        value = self.tail[last][axis][pos]
        for _ in range(self.copies):
            term, digit = divmod(term, len(self.group.terms))
            index, pos = divmod(index, self.shape[axis]**h)
            value *= self.group.terms[digit][axis][pos]
        if index:
            raise IndexError
        return value


def plan(shape, data, m):
    """Specify all factors of T^m via polynomial-size local tables for fixed T."""
    if m < 1:
        raise ValueError("need a positive power")
    s = m.bit_length()
    copies, rest = divmod(m, s)
    group = choose_group(shape, data, s)
    tail = tuple(direct(tuple(d**rest for d in shape), tensor_power(shape, data, rest)))
    return Plan(shape, group, s, copies, tail)
