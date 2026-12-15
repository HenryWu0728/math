"""Independent arithmetic for quadratic-dyadic.tex, Appendix B.

Each nonempty support is certified by an exact linear system on its
individual residues, without a tree routine or project imports.
Run with python3 -B verification/quadratic_density_crosscheck.py.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial

if not __debug__:
    raise RuntimeError("Assertions required")

R = tuple(product(range(16), repeat=2))
DIFF = tuple((a, b) for a, b in R if b % 2 == 0 and (a % 4 or b % 4))


def square(t, h=0):
    x, b = t
    a = x+h
    return (a*a+2*b*b) % 16, 2*a*b % 16


def supports(h):
    squares = {square(r) for r in R}
    out = {d: set() for d in DIFF}
    for t in R:
        a, b = square(t, h)
        for x, y in squares:
            d = ((x-a) % 16, (y-b) % 16)
            if d in out:
                out[d].add(t)
    return {d: frozenset(t) for d, t in out.items()}


def collision(x, y):
    if x == y:
        # Eight equal digits, plus the expected length one of the
        # common suffix of two independent uniform tails.
        return 9
    a, b = x[0]-y[0], x[1]-y[1]
    norm = abs(a*a-2*b*b)
    assert norm
    v = (norm & -norm).bit_length()-1
    assert 0 <= v < 8
    return v


def constant_potential(C):
    # Fraction-free forward elimination on the augmented matrix [C | 1].
    n = len(C)
    rows = [row+[1] for row in C]
    last = 1
    for k in range(n):
        pivot = rows[k][k]
        assert pivot > 0
        for j in range(k+1, n):
            factor = rows[j][k]
            for i in range(k+1, n+1):
                a, r = divmod(pivot*rows[j][i]-factor*rows[k][i], last)
                assert not r
                rows[j][i] = a
            rows[j][k] = 0
        last = pivot
    sol = [Q(0)]*n
    for k in range(n-1, -1, -1):
        total = sum(rows[k][j]*sol[j] for j in range(k+1, n))
        sol[k] = (Q(rows[k][n])-total)/rows[k][k]
    assert min(sol) > 0
    assert all(sum(c*u for c, u in zip(row, sol)) == 1 for row in C)
    return sol


def energy(s):
    if not s:
        return Q(4)
    points = sorted(s)
    C = [[collision(x, y) for y in points] for x in points]
    # The kernel is positive definite by the collision-sum description.
    # A positive mass vector with potential one attains the minimum after
    # dividing by its total, by expansion along zero-total perturbations.
    masses = constant_potential(C)
    return min(Q(4), 1/sum(masses))


def above(u, target, weight=Q(1)):
    # Square-root scale is sqrt(weight). Clear the exponent rationally.
    lo = sum(Q(1, factorial(j)) for j in range(10))
    p, q = u.numerator, u.denominator
    return (weight*lo)**q * 4**p > target**(2*q)


def main():
    assert len(DIFF) == 112 and (6, 2) in DIFF
    first, second, third = (supports(h) for h in (0, 1, -1))
    all_sets = set()
    total = 0
    for s, t in product(first.values(), second.values()):
        pair = s & t
        if not pair:
            all_sets.add(frozenset())
            total += len(third)
            continue
        for u in third.values():
            all_sets.add(pair & u)
            total += 1
    assert total == 112**3
    assert len(all_sets) == 557 and frozenset() in all_sets
    best = min(map(energy, all_sets))
    assert best == Q(66, 23) and above(best, Q(12044, 1000))
    print("Triples", total, "distinct intersections", len(all_sets), "minimum", best)
    for U in (first, second, third):
        e = energy(U[6, 2])
        assert e == 3 and above(e, Q(13183, 1000))
    print("No-correction energies equal 3 for all three shifts")
    # Imported paired bounds in the ranges needed by this proof.
    assert above(Q(44, 19), Q(81, 10))
    assert above(Q(60, 31), Q(5), Q(2, 3))
    assert above(Q(11, 4), Q(17, 2), Q(2, 3))
    print("All transition comparisons passed")


if __name__ == "__main__":
    main()
