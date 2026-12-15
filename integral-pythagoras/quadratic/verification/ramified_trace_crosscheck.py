"""Independent exact checks for quadratic-dyadic.tex, Appendix B.

Uses no project imports or logarithm routine. Bound exp from below by an
odd Taylor polynomial and certify the minima by derivative brackets.
Run with python3 -B verification/ramified_trace_crosscheck.py.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("Assertions required")

# (A, B, C, weight in thousandths) for A*x^2 + B*x + C.
P = ((0, 1, 0, 755), (0, 1, -1, 803), (0, 1, -2, 235),
     (0, 1, -3, 73), (1, -4, 1, 139), (1, -4, 2, 24),
     (1, -3, 1, 119))
nodes = (1741609, 3263630, 4970424, 6063824, 16457716,
         23608744, 28363513, 32262734, 34688419, 42879389)
den = 10**7


def values(x):
    return tuple(a*x*x + b*x + c for a, b, c, _ in P)


def slope(x):
    return 1 - sum(Q(w, 1000)*(2*a*x + b)/v
                   for (a, b, _, w), v in zip(P, values(x)))


def exp_lower(x):
    # Taylor's remainder after degree 11 is positive at every nonzero
    # real t. Round down on a binary grid before raising to a power.
    k = 4096
    t = x/k
    s = Q(1)
    for j in range(11, 0, -1):
        s = 1 + t*s/j
    u = 2**64
    v = (s*u)//1
    assert v > 0 and Q(v, u) <= s
    return Q(v, u)**k


def trace():
    # We certify a slightly stronger comparison so that no choice of a
    # tangent outside a bracket can affect the result.
    bound = Q(16553, 10000)
    assert len(nodes) == sum(1+a for a, _, _, _ in P) == 10
    assert values(0).count(0) == 1
    prev = None
    for n in nodes:
        x, lo, hi = Q(n, den), Q(n-1, den), Q(n+1, den)
        assert 0 < lo < x < hi < 6
        if prev is not None:
            assert prev < lo and prod(values(prev))*prod(values(lo)) < 0
        prev = hi
        assert slope(lo) < 0 < slope(hi)
        assert abs(slope(x)) < Q(1, 10000)
        # Separate intervals for x and x^2. These overestimate the
        # absolute polynomial values, which is in the safe direction.
        upper = Q(1)
        for a, b, c, w in P:
            l = a*lo**2 + min(b*lo, b*hi) + c
            h = a*hi**2 + max(b*lo, b*hi) + c
            assert l*h > 0
            upper *= max(abs(l), abs(h))**w
        assert upper < exp_lower(1000*(lo-bound))
    assert slope(Q(6)) > 0
    print("10 root intervals and derivative brackets passed, g > 1.6553")


def arithmetic():
    # Exact residue counts and valuation guarantees modulo p^2.
    scores = [sum(q[-1] for q, v in zip(P, values(digit)) if not v % 2)
              for digit in (0, 1)]
    assert scores == [1014, 1015]
    # log(2) = sum 1/(j*2^j), so the finite sum is a lower bound.
    assert sum(Q(1, j*2**j) for j in range(1, 21)) > Q(693, 1000)
    lower = Q(16544, 10000) + Q(min(scores), 2000)*Q(693, 1000)
    assert lower == Q(2005751, 1000000)
    assert [i for i, t in enumerate(values(2)) if not t % 4] == [2]
    assert all((a*a + b*b + c*c) % 8 != 7
               for a, b, c in product(range(8), repeat=3))
    print("Digit scores", scores, "and lower threshold > 2.005751")
    for d in (2, 6, 10, 14, 3, 7):
        # Work with every lift of each residue to Z/4[pi], pi^2 = d.
        elems = tuple(product(range(4), repeat=2))
        squares = {(i, j): ((i*i + d*j*j) % 4, (2*i*j) % 4)
                   for i, j in elems}
        targets = {((p+3) % 4, q) for (i, j), (p, q) in squares.items()
                   if i % 2 and j % 2}
        assert targets == {(d % 4, 2)}
        triples = []
        for roots in product(elems, repeat=3):
            pair = tuple(sum(squares[r][i] for r in roots) % 4
                         for i in (0, 1))
            if pair in targets:
                triples.append(tuple(sorted((u % 2, v % 2) for u, v in roots)))
        expected = tuple(sorted(((1, 1), (0, 1), (1-d % 2, 0))))
        assert set(triples) == {expected} and len(triples) == 6*4**3
        if d % 2 == 0:
            assert {value for (i, j), value in squares.items()
                    if i % 2 == 0 and j % 2} == {(2, 0)}
            if d != 2:
                assert d//2 % 8 not in {u*u % 8 for u in range(8)}
        print("d =", d, "ordered lifted triples", len(triples), "classes", expected)


if __name__ == "__main__":
    trace()
    arithmetic()
