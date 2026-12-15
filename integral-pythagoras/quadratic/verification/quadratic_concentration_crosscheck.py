"""Independent exact checks for quadratic-dyadic.tex, Appendix B.

Only the four literal data tables are read from the supplied computation.
Uses derivative brackets, a log(1-z) series, uniformizer coordinates, direct
tests over Z and recursive monic division. Run with Python 3.9+ and -B.
"""
from ast import Assign, literal_eval, parse
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")


def read_tables():
    path = Path(__file__).resolve().parents[1] / "computations" / "quadratic_concentration.py"
    keys = {"EVEN", "ODD", "EVEN_NODES", "ODD_NODES"}
    tables = {}
    for stmt in parse(path.read_text()).body:
        if isinstance(stmt, Assign):
            name = stmt.targets[0].id
            if name in keys:
                assert name not in tables
                tables[name] = literal_eval(stmt.value)
    assert set(tables) == keys
    return tables


def log_mantissa(x):
    # log(x) = -log(1-z) with z = 1-1/x in [0, 1/2].
    # After the first 40 terms, the tail is at most 2^-40 / 41.
    assert 1 <= x <= 2
    z = 1 - 1/x
    p = Q(0)
    for k in range(40, 0, -1):
        p = z*(Q(1, k) + p)
    return p, p + Q(1, 41*2**40)


LOG2 = log_mantissa(Q(2))
assert LOG2[0] > Q(69314, 100000)


def log_upper(x):
    assert x > 0
    s = 0
    while x < 1:
        s -= 1
        x *= 2
    while x >= 2:
        s += 1
        x /= 2
    value = log_mantissa(x)[1] + s*LOG2[int(s >= 0)]
    # Shorten the denominator for the weighted sum, rounding up.
    return Q(-((-value * 2**60)//1), 2**60)


def poly(p, x):
    return sum(c*x**j for j, c in enumerate(reversed(p)))


def derivative(data, x):
    total = Q(1)
    for p, w in data:
        d = sum(j*c*x**(j-1) for j, c in enumerate(reversed(p)) if j)
        total -= Q(w, 100000)*d/poly(p, x)
    return total


def real_test(data, nodes, bound):
    assert all(p[0] == 1 and 2 <= len(p) <= 5 and w > 0 for p, w in data)
    assert len(nodes) == sum(len(p)-1 for p, _ in data)
    assert sum(p[-1] == 0 for p, _ in data) == 1
    last = None
    for n in nodes:
        lo, x, hi = [Q(n+i, 10**10) for i in (-1, 0, 1)]
        assert 0 < lo < hi < 18
        if last is not None:
            assert last < lo
            assert prod(poly(p, last)*poly(p, lo) for p, _ in data) < 0
        last = hi
        assert derivative(data, lo) < 0 < derivative(data, hi)
        assert abs(derivative(data, x)) < Q(2, 10**6)
        g = lo
        for p, w in data:
            # Bound every monomial separately to cover the entire bracket.
            endpoints = [(c*lo**j, c*hi**j) for j, c in enumerate(reversed(p))]
            a = sum(min(pair) for pair in endpoints)
            b = sum(max(pair) for pair in endpoints)
            assert a*b > 0
            g -= Q(w, 100000)*log_upper(max(abs(a), abs(b)))
        assert g > bound
    assert derivative(data, Q(18)) > 0
    print(len(nodes), "derivative brackets, g >", bound)


def order2(x):
    return (x & -x).bit_length()-1 if x else 100


def local_test(data, d):
    # Uniformizer u = sqrt(2) or 1+sqrt(d), u^2 = B*u + C.
    B, C = (0, 2) if d == 2 else (2, d-1)
    # In (Z/32)[u] enumerate every y and its even powers.
    scores = []
    factors = set()
    for a, b in product(range(32), repeat=2):
        r, s = 1, 0
        even = [(r, s)]
        for j in range(1, 9):
            r, s = (a*r + C*b*s) % 32, (b*r + (a+B*b)*s) % 32
            if j % 2 == 0:
                even.append((r, s))
        score = 0
        for p, w in data:
            u, v = [sum(c*even[j][k] for j, c in enumerate(reversed(p))) % 32
                    for k in range(2)]
            # Two terms have distinct valuation parity.
            score += w*min(10, 2*order2(u), 2*order2(v)+1)
        scores.append(score)

        # q = y^2 = r+s*u. Build an overestimate of linear and quadratic
        # local factors in ascending order, with all coefficients mod 16.
        r, s = even[1]
        if s == 0:
            factors.add((-r % 16, 1))
        trace = 2*r + B*s
        norm = r*r + B*r*s - C*s*s
        factors.add((norm % 16, -trace % 16, 1))
    low = min(scores)
    print("d =", d, "score >=", low, "/ 200000, minimizers", scores.count(low))
    return low, factors


def irreducible_over_Q(p):
    # Monic integral polynomial, degree at most 4. Gauss's lemma.
    n = len(p)-1
    if n == 1:
        return True
    v = abs(p[-1])
    if any(poly(p, i) == 0 for i in range(-v, v+1)):
        return False
    if n < 4:
        return True
    # Try quadratic factors X^2+aX+b and X^2+cX+e. For fixed b,e the
    # sum and product of a,c are forced by the leading coefficients.
    for b in range(-v, v+1):
        if not b or p[4] % b:
            continue
        e = p[4]//b
        disc = p[1]**2 - 4*(p[2]-b-e)
        if disc < 0 or isqrt(disc)**2 != disc:
            continue
        for root in (isqrt(disc), -isqrt(disc)):
            if (p[1]+root) % 2 == 0:
                a = (p[1]+root)//2
                if a*e + b*(p[1]-a) == p[3]:
                    return False
    return True


def can_split(p, factors):
    # Monic division over Z/16 in ascending coefficient order.
    if p == (1,):
        return True
    for f in factors:
        if len(f) > len(p):
            continue
        r = list(p)
        q = [0]*(len(p)-len(f)+1)
        for j in range(len(q)-1, -1, -1):
            q[j] = r[j+len(f)-1]
            for k, a in enumerate(f):
                r[j+k] = (r[j+k]-a*q[j]) % 16
        if not any(r) and can_split(tuple(q), factors):
            return True
    return False


def verify(tag, tables, real, expected, types, local):
    data = tables[tag]
    real_test(data, tables[tag+"_NODES"], real)
    assert all(irreducible_over_Q(p) for p, _ in data)
    cases = {d: local_test(data, d) for d in sorted({d for ds in types for d in ds})}
    assert min(v[0] for v in cases.values()) == local
    old_g = Q(885764 if tag == "EVEN" else 860264, 10**6)
    assert real > old_g
    bound = old_g + Q(49, 50)*Q(69314, 100000)*Q(local, 200000)
    assert bound == expected and bound > Q(3001, 1000)
    print(tag, "trace bound as stated", bound)
    for ds, wanted in types.items():
        allowed = set().union(*(cases[d][1] for d in ds))
        got = {p for p, _ in data if -1000*p[1] <= 3001*(len(p)-1)
               and can_split(tuple(c % 16 for c in reversed(p)), allowed)}
        assert got == wanted
        print(ds, "survivors", sorted(got))


if __name__ == "__main__":
    tables = read_tables()
    common = {(1, 0), (1, -1)}
    cubic = (1, -9, 20, -4)
    even = {(2,): common | {(1, -2), (1, -6, 1)}}
    odd = {(3,): common | {(1, -3)}, (3, 7): common | {(1, -3), cubic}}
    assert poly(cubic, 3) == 2
    verify("EVEN", tables, Q(88584, 100000), Q(192168376273, 62500000000), even, 644488)
    verify("ODD", tables, Q(86031, 100000), Q(1500711925639, 500000000000), odd, 630423)
