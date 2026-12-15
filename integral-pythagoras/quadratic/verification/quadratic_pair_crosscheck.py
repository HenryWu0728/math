"""Independent check of paired square tests for the quadratic dyadic draft.

Use ordinary coefficient pairs, induced compatibility graphs, all
maximal cliques by pivoting, and constant potentials from exact linear
algebra. Run with python3 -B verification/quadratic_pair_crosscheck.py.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial

if not __debug__:
    raise RuntimeError("Assertions required")

# The vertices are classes modulo 8, in ordinary lexicographic order.
# All square values and compatibility comparisons are modulo 16.
V = tuple(product(range(8), repeat=2))
I = tuple(range(len(V)))


def square(point, shift=0):
    a, b = point
    a += shift
    return ((a*a+2*b*b) % 16, 2*a*b % 16)


base = tuple(square(x) for x in V)
shifted = tuple(square(x, 1) for x in V)
SQUARES = sorted(set(base))
assert len(SQUARES) == 24
for x in product(range(16), repeat=2):
    i = (x[0] % 8)*8 + x[1] % 8
    assert (square(x), square(x, 1)) == (base[i], shifted[i])

PAIRS = {((x+a) % 16, (y+b) % 16)
         for (x, y), (a, b) in product(SQUARES, repeat=2)}
assert len(PAIRS) == 97


def initial(a):
    p, q = a
    return {i for i, (r, s) in enumerate(base)
            if ((r+6-p) % 16, (s+2-q) % 16) in PAIRS}


def graph(b):
    # Keep both ordered comparisons and require all diagonal pairs.
    p, q = b
    allowed = []
    for x, y in shifted:
        allowed.append({i for i, (r, s) in enumerate(base)
                        if ((x+r+3-p) % 16, (y+s-q) % 16) in PAIRS})
    eligible = {i for i in I if i in allowed[i]}
    return {i: {j for j in eligible
                if i != j and j in allowed[i] and i in allowed[j]}
            for i in eligible}


def maximal_cliques(adjacency, initial_support):
    # Bron-Kerbosch with pivoting on the graph induced by initial_support.
    def visit(chosen, candidates, excluded):
        if not candidates and not excluded:
            yield frozenset(chosen)
            return
        pivot = max(candidates | excluded,
                    key=lambda i: len(candidates & adjacency[i]))
        for i in sorted(candidates - adjacency[pivot]):
            yield from visit(chosen | {i}, candidates & adjacency[i],
                             excluded & adjacency[i])
            candidates.remove(i)
            excluded.add(i)

    active = set(adjacency) & initial_support
    for clique in visit(set(), set(active), set()):
        assert clique <= active
        assert all(clique-{i} <= adjacency[i] for i in clique)
        assert not any(clique <= adjacency[i] for i in active-clique)
        yield clique


def depth(i, j):
    # Valuation of a difference in the uniformizer sqrt(2).
    if i == j:
        # Six common digits and one expected additional uniform digit.
        return 7
    x, y = V[i]
    a, b = V[j]
    norm = abs((x-a)**2 - 2*(y-b)**2)
    assert norm
    v = (norm & -norm).bit_length()-1
    assert 0 <= v < 6
    return v


KERNEL = [[depth(i, j) for j in I] for i in I]


@lru_cache(None)
def energy(clique):
    if not clique:
        return Q(4)
    pts = sorted(clique)
    C = [[KERNEL[i][j] for j in pts] for i in pts]
    # Solve C*u = 1 by fraction-free elimination.
    rows = [row+[1] for row in C]
    n = len(pts)
    previous = 1
    for k in range(n):
        pivot = rows[k][k]
        assert pivot > 0
        for i in range(k+1, n):
            for j in range(k+1, n+1):
                q, r = divmod(pivot*rows[i][j]-rows[i][k]*rows[k][j], previous)
                assert not r
                rows[i][j] = q
            rows[i][k] = 0
        previous = pivot
    sol = [Q(0)]*n
    for k in range(n-1, -1, -1):
        residual = Q(rows[k][-1])-sum(rows[k][j]*sol[j] for j in range(k+1, n))
        sol[k] = residual/rows[k][k]
    # The positive normalized vector has a common potential, hence
    # minimizes the quadratic form by the collision-sum identity.
    assert min(sol) > 0
    assert all(sum(x*y for x, y in zip(row, sol)) == 1 for row in C)
    return min(Q(4), 1/sum(sol))


def verify():
    all_cases = []
    for b in SQUARES:
        adj = graph(b)
        for a in SQUARES:
            cliques = list(maximal_cliques(adj, initial(a)))
            assert cliques and len(cliques) == len(set(cliques))
            all_cases.extend((energy(s), a, b, tuple(sorted(s))) for s in cliques)
    print("Initial and final square pairs", len(SQUARES)**2)
    print("Maximal cliques with multiplicity", len(all_cases),
          "distinct supports", energy.cache_info().currsize)

    lower_e = sum(Q(1, factorial(j)) for j in range(10))
    for zero, target, floor in ((False, Q(21, 13), Q(5050, 1000)),
                                (True, Q(117, 62), Q(6096, 1000))):
        selected = [v for v in all_cases if not zero or v[1] == (0, 0)]
        e, a, b, pts = min(selected)
        assert e == target
        assert lower_e**e.denominator * 4**e.numerator > floor**(2*e.denominator)
        print("Zero required" if zero else "All squares", "minimum E", e,
              "witness a", a, "b", b, "points", pts)


if __name__ == "__main__":
    verify()
