"""Independent finite checks for quadratic-dyadic.tex, Appendix B, Python 3.9+.

This program reads no data or routines from the author's verification.
Run with python3 -B verification/split_sqrt2_crosscheck.py.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("Assertions required")

O = tuple(product(range(16), repeat=2))
SIGNS = (1, -1)
SHIFTS = (-1, 0, 1)


def square(x):
    a, b = x
    return ((a*a+2*b*b) % 16, 2*a*b % 16)


def plus(x, y):
    return ((x[0]+y[0]) % 16, (x[1]+y[1]) % 16)


def minus(x, y):
    return ((x[0]-y[0]) % 16, (x[1]-y[1]) % 16)


def c(s):
    return (6, 2*s % 16)


SQUARES = {square(t) for t in O}
PAIRS = {plus(x, y) for x, y in product(SQUARES, repeat=2)}
DIFF = {(a, b) for a, b in O if b % 2 == 0 and (a % 4 or b % 4)}
assert (len(SQUARES), len(PAIRS), len(DIFF)) == (24, 97, 112)


def supports():
    # For each t, record all D and all w^2 admitted by actual output
    # residues, without searching over t separately for each constraint.
    unary = {(h, d): set() for h, d in product(SHIFTS, DIFF)}
    binary = {(h, s, b): set() for h, s, b in product(SHIFTS, SIGNS, SQUARES)}
    for h, t in product(SHIFTS, O):
        input_sq = square(plus(t, (h, 0)))
        for y in SQUARES:
            d = minus(y, input_sq)
            if d in DIFF:
                unary[h, d].add(t)
        for s, pair in product(SIGNS, PAIRS):
            b = minus(plus(input_sq, c(s)), pair)
            if b in SQUARES:
                binary[h, s, b].add(t)
    return ({k: frozenset(v) for k, v in unary.items()},
            {k: frozenset(v) for k, v in binary.items()})


U, B = supports()


def ord2(z):
    if not z:
        return 100
    return (z & -z).bit_length()-1


def val(x, y):
    # pi-adic valuation of a difference, since the terms have opposite parity.
    return min(2*ord2(x[0]-y[0]), 2*ord2(x[1]-y[1])+1)


def reduce_pi(x, j):
    return (x[0] % (1 << ((j+1)//2)), x[1] % (1 << (j//2)))


def cylinders(support):
    # Partition a support into disjoint maximal full residue classes.
    pending = set(support)
    blocks = []
    for j in range(9):
        buckets = {}
        for x in pending:
            buckets.setdefault(reduce_pi(x, j), set()).add(x)
        for x, block in sorted(buckets.items()):
            if len(block) == 1 << (8-j):
                blocks.append((x, j))
                pending.difference_update(block)
    assert not pending
    return blocks


@lru_cache(None)
def energy(support):
    if not support:
        return Q(4)
    blocks = cylinders(support)
    # Expected ord_pi(X-Y) for independent uniform samples from two
    # specified cylinders. Diagonal includes the full uniform tail.
    matrix = [[i+1 if x == y else val(x, y) for y, _ in blocks]
              for x, i in blocks]
    n = len(matrix)
    assert len({x for x, _ in blocks}) == n
    for k, (x, i) in enumerate(blocks):
        for l, (y, j) in enumerate(blocks):
            if k != l:
                assert matrix[k][l] < min(i, j)
    # Solve C u = 1 by exact elimination, then check the certificate
    # directly on the original matrix before normalizing the masses.
    rows = [[Q(v) for v in row+[1]] for row in matrix]
    for k in range(n):
        p = rows[k][k]
        assert p > 0
        rows[k] = [v/p for v in rows[k]]
        for j in range(n):
            if j != k and rows[j][k]:
                rows[j] = [v-rows[j][k]*w for v, w in zip(rows[j], rows[k])]
    u = [row[-1] for row in rows]
    assert min(u) > 0
    assert all(sum(z*x for z, x in zip(row, u)) == 1 for row in matrix)
    return min(Q(4), 1/sum(u))


def congruences():
    labels = ((0, 0), (1, 0), (0, 1), (1, 1))
    expected = ({(1, 2, 3)}, {(0, 0, 3), (2, 2, 3)},
                {(0, 1, 3)}, {(0, 0, 1), (1, 2, 2)})
    assert all(minus(c(s), p) in DIFF for s, p in product(SIGNS, PAIRS))
    for s, t in product(SIGNS, O):
        target = plus(square(t), c(s))
        got = set()
        for i, j, k in product(range(4), repeat=3):
            x, y, z = labels[i], labels[j], labels[k]
            total = plus(plus(square(x), square(y)), square(z))
            if reduce_pi(total, 4) != reduce_pi(target, 4):
                continue
            a, b = t
            assert reduce_pi(plus(plus(x, y), z), 2) == (a % 2, (a+b) % 2)
            got.add(tuple(sorted((i, j, k))))
        assert got == expected[labels.index(reduce_pi(t, 2))]
    print("Nonbinary constants and all ternary labels modulo four passed")


def odd_exp_lower(t):
    # Odd Taylor truncation at degree 11, with positive even-order remainder.
    total = Q(1)
    for k in range(11, 0, -1):
        total = 1+t*total/k
    return total


E_LO = odd_exp_lower(Q(1))
LOG2_LO = sum(Q(1, k*2**k) for k in range(1, 21))
assert LOG2_LO > Q(693, 1000)
assert E_LO**3 * Q(693, 1000)**2 > 9
assert 4*E_LO > Q(329, 100)**2


def above(e, bound):
    # A(e)^2 = exp(1) * 4^e. Clear a rational exponent without logs.
    assert e >= 0 and bound > 0
    p, q = e.numerator, e.denominator
    return E_LO**q * 4**p > bound**(2*q)


def below(e, bound):
    # exp(1) < 3 by summing a geometric majorant.
    p, q = e.numerator, e.denominator
    return 3**q * 4**p < bound**(2*q)


def test_supports():
    for h, d in product(SHIFTS, DIFF):
        assert U[h, d] == frozenset(plus(t, (-h, 0)) for t in U[0, d])
    assert energy(frozenset(O)) == 1
    first = min(energy(U[0, d]) for d in DIFF)
    paired = min(energy(U[0, d] & U[1, e]) for d, e in product(DIFF, repeat=2))
    mixed = min(energy(U[0, d] & B[1, 1, (0, 0)]) for d in DIFF)
    one_b = min(energy(B[0, 1, u]) for u in SQUARES)
    two_b = min(energy(B[0, 1, u] & B[1, 1, v]) for u, v in product(SQUARES, repeat=2))
    assert above(first, Q(63, 10))
    assert above(min(paired, mixed), Q(81, 10))
    assert above(one_b, Q(38, 10))
    assert above(two_b, Q(42, 10))
    print("Minimum energies for U, UU, UB, B, BB:", first, paired, mixed, one_b, two_b)


WEIGHTS = ((55, 175, 25, 19), (150, 35, 40, 32))
NODES = ((1665141, 18088747, 26866536, 40779575),
         (6312130, 14193785, 24979658, 40214427))
FLOORS = (Q(111, 100), Q(125, 100))


def real_test(i):
    weights = WEIGHTS[i]
    bound = (Q(1121, 1000), Q(1258, 1000))[i]
    assert bound > FLOORS[i] + Q(6, 10000)

    def derivative(x):
        return 1 - sum(Q(w, 100)/(x-k) for k, w in enumerate(weights))

    assert derivative(Q(6)) > 0
    for j, n in enumerate(NODES[i]):
        lo, x, hi = [Q(n+v, 10**7) for v in (-1, 0, 1)]
        assert j < lo < hi < (j+1 if j < 3 else 6)
        assert abs(derivative(x)) < Q(1, 10000)
        assert derivative(lo) < 0 < derivative(hi)
        # Product of distances bounded above on the derivative bracket.
        # Compare to exp(100*(lo-bound)) from below with range reduction.
        left = prod(max(abs(lo-k), abs(hi-k))**w for k, w in enumerate(weights))
        t = 100*(lo-bound)/512
        low = odd_exp_lower(t)
        assert low > 0
        # Round down to shorten the denominators before powering.
        assert left < Q((low * 2**60)//1, 2**60)**512
    print("i =", i, "real lower bound", bound)


def final_tests(i, z):
    real_test(i)
    complete = min(energy(z & B[-1, 1, (a, 0)] & B[-1, -1, (b, 0)])
                   for a, b in product(range(3), repeat=2))
    assert above(complete, Q(65, 10))
    # Direct valuation by parity of the two pi-adic terms. Check every
    # sign and every local residue, including zero differences mod 16.
    best = []
    for s in SIGNS:
        values = []
        for w in O:
            b = square(w)
            support = z & B[-1, s, b]
            logs = sum(Q(a, 200)*min(8, val(b, (k, 0)))
                       for k, a in enumerate(WEIGHTS[i]))
            combined = FLOORS[i] + 3*energy(support) + Q(693, 1000)*logs
            assert combined > Q(78, 10)
            values.append(combined)
        best.append(min(values))
    print("i =", i, "final minimum E", complete, "combined:", *best)


def patterns():
    kept = []
    for i, j, k, l in product(range(2), range(2), range(3), range(3)):
        z = B[0, 1, (i, 0)] & B[0, -1, (j, 0)] & B[1, 1, (k, 0)] & B[1, -1, (l, 0)]
        cap = min(6-i, 6-j, 7-k, 7-l)
        e = energy(z)
        if above(e, cap):
            assert above(e, cap+Q(544, 1000))
            continue
        assert below(e, cap) and e == Q(10, 7)
        kept.append((i, j, k, l))
        final_tests(i, z)
    assert kept == [(0, 0, 1, 1), (1, 1, 0, 0)]
    print("Surviving patterns:", kept)


if __name__ == "__main__":
    congruences()
    test_supports()
    patterns()
