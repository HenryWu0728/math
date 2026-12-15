"""Independent exact verifier for quadratic-dyadic.tex, Appendix B. Python 3.9+.

Residues use ordinary coefficient pairs in the basis (1, sqrt(3)).
Local energies are certified by pointwise constant potentials, computed
from norm valuations and exact linear equations. No other project imports.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial

if not __debug__:
    raise RuntimeError("Assertions required")

M = 16
R = tuple(product(range(M), repeat=2))
DIFF = {(x, y) for x, y in R if y % 2 == 0 and (x % 4 or y % 4)}
TYPES = ((0, 0), (1, 0), (0, 1), (1, 1))


def square(t, h=0):
    a, b = t
    a += h
    return ((a*a+3*b*b) % M, (2*a*b) % M)


def sub(x, y):
    return ((x[0]-y[0]) % M, (x[1]-y[1]) % M)


def label(t):
    return t[0] % 2 + 2*(t[1] % 2)


def residue(x):
    return x[0] % 4, x[1] % 4


def sum_squares(roots):
    return tuple(sum(square(x)[j] for x in roots) % 4 for j in range(2))


def local_tables():
    squares = {square(x) for x in R}
    assert len(DIFF) == 112
    assert all(residue(square(x)) == residue(square(TYPES[label(x)])) for x in R)
    pairs = {sum_squares(pair) for pair in product(TYPES, repeat=2)}
    assert set(product(range(4), (0, 2))) - pairs == {(2, 2)}
    for a, b in product(squares, repeat=2):
        assert sub(sub((6, 2), a), b) in DIFF

    triple_sets = [set() for _ in TYPES]
    for x in R:
        a, b = square(x)
        target = residue((a+6, b+2))
        for roots in product(TYPES, repeat=3):
            if sum_squares(roots) != target:
                continue
            labels = tuple(sorted(label(y) for y in roots))
            triple_sets[label(x)].add(labels)
            assert label(x) not in labels
            total = tuple(sum(y[j] for y in roots) % 2 for j in range(2))
            assert total == ((3*x[1]+1) % 2, (x[0]+1) % 2)
            if 0 in labels:
                data = (label(x),) + labels[1:]
                assert 0 not in data and data.count(3) == 1
    assert triple_sets == [{(1, 1, 3), (2, 2, 3)}, {(0, 2, 3)},
                           {(0, 1, 3)}, {(0, 1, 1), (0, 2, 2)}]

    forbidden = [set() for _ in TYPES]
    for i, j in product(range(1, 4), repeat=2):
        a, b = square(TYPES[i], 1)
        c, d = square(TYPES[j])
        for w in R:
            miss = residue(sub((a+c+2, b+d), square(w)))
            if miss not in pairs:
                assert miss == (2, 2)
                forbidden[label(w)].add((i, j))
    assert forbidden == [{(1, 3)}, {(2, 1)}, {(2, 2), (3, 3)}, {(2, 3), (3, 1)}]
    print("Triple and pair tables passed")

    # Construct all allowed sets by finding the implied square difference
    # for each possible output, separately at each shift.
    U = [{d: set() for d in DIFF} for _ in (0, 1)]
    for h, t, target in product((0, 1), R, squares):
        d = sub(target, square(t, h))
        if d in DIFF:
            U[h][d].add(t)
    return tuple({frozenset(s) for s in side.values()} for side in U)


def kernel(x, y):
    if x == y:
        # Eight common digits, then the expected uniform-tail length 1.
        return 9
    a, b = sub(x, y)
    n = abs(a*a-3*b*b)
    assert n > 0
    depth = (n & -n).bit_length()-1
    assert depth < 8
    return depth


KERNEL = {(x, y): kernel(x, y) for x, y in product(R, repeat=2)}


def solve(rows):
    # Exact elimination on a compressed constant-potential system.
    n = len(rows)
    a = [list(map(Q, row))+[Q(1)] for row in rows]
    for i in range(n):
        p = a[i][i]
        assert p != 0
        a[i] = [v/p for v in a[i]]
        for j in range(n):
            if i != j and a[j][i]:
                a[j] = [u-a[j][i]*v for u, v in zip(a[j], a[i])]
    return [row[-1] for row in a]


@lru_cache(None)
def energy(s):
    if not s:
        return Q(4)
    # Group residues with equal kernel sums toward each group.
    # The subsequent pointwise identity verifies the grouping directly.
    groups = [sorted(s)]
    while True:
        refined = []
        for group in groups:
            buckets = {}
            for x in group:
                row = tuple(sum(KERNEL[x, y] for y in g) for g in groups)
                buckets.setdefault(row, []).append(x)
            refined.extend(buckets.values())
        if len(groups) == len(refined):
            break
        groups = refined
    mat = [[sum(KERNEL[g[0], y] for y in h) for h in groups] for g in groups]
    solution = solve(mat)
    weights = {x: w for g, w in zip(groups, solution) for x in g}
    assert set(weights) == s and min(solution) > 0
    assert all(sum(KERNEL[x, y]*w for y, w in weights.items()) == 1 for x in s)
    return min(Q(4), 1/sum(weights.values()))


def above(e, target, weighted=True):
    # A(p/q)^(2q) = ((2/3)*exp(1))^q * 4^p.
    elow = sum(Q(1, factorial(j)) for j in range(10))
    assert elow > Q(2718, 1000)
    p, q = e.numerator, e.denominator
    base = Q(2, 3)*elow if weighted else elow
    return base**q * 4**p > target**(2*q)


def check():
    left, right = local_tables()
    assert energy(frozenset(R)) == 1
    # The three nonzero labels have minimum 6/5. The same holds if any
    # one of the other labels is instead singled out for exclusion.
    for excluded in range(4):
        assert energy(frozenset(t for t in R if label(t) != excluded)) == Q(6, 5)
    for kept in [(1, 2), (1, 3), (2, 3)]:
        expected = Q(2) if kept == (1, 2) else Q(3, 2)
        assert energy(frozenset(t for t in R if label(t) in kept)) == expected

    single = min(map(energy, left))
    paired = min(energy(s & t) for s, t in product(left, right))
    assert (single, paired) == (Q(60, 31), Q(11, 4))
    assert above(single, Q(6304, 1000), False)
    assert above(paired, Q(11086, 1000), False)
    for u, bound in ((Q(1), Q(269, 100)), (single, 5), (paired, 6),
                     (Q(6, 5), Q(309, 100)), (Q(3, 2), Q(38, 10)), (Q(5, 3), 4)):
        assert above(u, bound)
    print("Minimum energies", single, paired)
    print("All weighted comparisons passed")


if __name__ == "__main__":
    check()
