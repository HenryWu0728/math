"""Independent checks for the quartic tests in Section 3, CPython >=3.9.
Run python3 -B verification/quartic_place_crosscheck.py with assertions.
No floating point, external packages or random tests.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import prod

if not __debug__:
    raise RuntimeError("Assertions required")


def irreducible(poly, p):
    # Check against every monic potential factor up to half the degree.
    assert poly[0] == 1 and p in (2, 3)
    for d in range(1, (len(poly)-1)//2+1):
        for tail in product(range(p), repeat=d):
            r = list(poly)
            while len(r) > d:
                a = r.pop(0)
                for j, v in enumerate(tail):
                    r[j] -= a*v
            assert any(x % p for x in r)


def residue_check():
    # Use the unramified order modulo 4, with r^4 = -1-r.
    irreducible((1, 0, 0, 1, 1), 2)
    def square(z):
        v = [(z >> i) & 1 for i in range(4)]
        c = [0]*7
        for i, x in enumerate(v):
            for j, y in enumerate(v):
                c[i+j] += x*y
        for j in reversed(range(4, 7)):
            c[j-4] -= c[j]
            c[j-3] -= c[j]
        return tuple(w % 4 for w in c[:4])
    sq = [square(i) for i in range(16)]
    frob = [sum((w % 2) << j for j, w in enumerate(s)) for s in sq]
    assert set(frob) == set(range(16))
    def value(*roots):
        return tuple(sum(sq[t][j] for t in roots) % 4 for j in range(4))
    tri = {}
    for v in combinations_with_replacement(range(16), 3):
        tri.setdefault(value(*v), set()).add(v)
    for t, orbit in [(2, {2, 3, 4, 5}), (10, {8, 10, 12, 15}),
                     (9, {9, 11, 13, 14}), (6, {6, 7})]:
        seen = set()
        for _ in range(len(orbit)):
            seen.add(t)
            t = frob[t]
        assert seen == orbit
    assert {u for u in range(16) if frob[u] == u ^ 1} == {6, 7}
    table = [
        (2, 1, {(2, 6, 7), (3, 4, 4), (5, 9, 15)}),
        (2, 7, {(2, 8, 15), (5, 12, 12), (6, 9, 10)}),
        (10, 6, {(3, 4, 11), (10, 10, 12), (13, 14, 15)}),
        (9, 6, {(4, 6, 13), (5, 5, 15), (9, 10, 12)})]
    for t, u, triples in table:
        for _ in range(4):
            assert tri[value(t, u, 1, 1)] == triples
            t, u = frob[t], frob[u]
            triples = {tuple(sorted(frob[v] for v in row)) for row in triples}
    print("All 16 rows agree by direct squaring modulo 4")


def log_unit(x):
    # A fixed-point enclosure of -log(1-z), with z = 1-1/x <= 1/2.
    assert Q(1) <= x <= 2
    z = 1-Q(1)/x
    D = 10**12
    r, s = z.numerator, z.denominator
    lo = hi = D
    left = right = 0
    for j in range(1, 33):
        lo = lo*r//s
        hi = -((-hi*r)//s)
        left += lo//j
        right += -((-hi)//j)
    # Tail <= 2^-32 / 33 < 8 * 10^-12.
    assert D < 8*(1 << 32)*33
    return Q(left, D), Q(right+8, D)


LOG2 = log_unit(Q(2))


@lru_cache(None)
def upper_log(x):
    x = Q(x)
    assert x > 0
    j = 0
    while x >= 2:
        x /= 2
        j += 1
    while x < 1:
        x *= 2
        j -= 1
    return log_unit(x)[1] + max(k*j for k in LOG2)


def tangent_check(data, nodes, scale, first, end, node_cost, slope):
    # Evaluate by direct powers. Adjacent sign changes count every simple root.
    points = [Q(w, scale) for w in nodes]
    assert sorted(points) == points and points[-1] < end
    d = sum(len(p)-1 for w, p in data)
    if first == 0:
        assert d == len(nodes) and min(points) > 0 and any(p[-1] == 0 for _, p in data)
    else:
        assert d+1 == len(nodes) and min(points) == first
    signs = []
    for x in points + [Q(end)]:
        g, gp, values = x, 1, []
        for w, poly in data:
            p = tuple(reversed(poly))
            v = sum(c*x**j for j, c in enumerate(p))
            vp = sum(c*j*x**(j-1) for j, c in enumerate(p) if j)
            assert v and w > 0
            values.append(v)
            g -= Q(w, 1000)*upper_log(abs(v))
            gp -= Q(w, 1000)*vp/v
        if x == end:
            assert gp > 0
            continue
        signs.append(prod(values))
        assert g > node_cost
        assert gp > 0 if x == first else abs(gp) < slope
    assert all(x*y < 0 for x, y in zip(signs, signs[1:]))
    return node_cost-(end-first)*slope


def trace_checks():
    short = [(649,(1,0)),(704,(1,-1)),(225,(1,-3,1)),(75,(1,-2)),
             (90,(1,-5,6,-1))]
    positive = [(616,(1,0)),(522,(1,-1)),(84,(1,-2)),(188,(1,-3,1)),(24,(1,-4,2)),
                (134,(1,-5,6,-1)),(13,(1,-6,9,-1)),(24,(1,-6,9,-3)),
                (40,(1,-7,13,-7,1)),(42,(1,-7,14,-8,1))]
    signed = [(870,(1,0)),(308,(1,-1)),(67,(1,-2)),(116,(1,-3,1)),
              (117,(1,-4,3,1)),(129,(1,-6,9,-2,-1)),(36,(1,-6,10,-3,-1))]
    pts = [141741,258303,545037,1454470,1820923,2186159,3013973,3727392]
    assert tangent_check(short, pts, 10**6, 0, 5, Q(1712,1000), Q(1,5000)) > Q(5,3)
    pts = [10314279,12907989,17865162,22111162,29002705,45349940,
           50568963,56891878,61757174,70915059,137416559,163588228,
           175674814,189782847,212644334,229300003,238000910,293788447,
           338351961,350797408,369443437,390744372,417673911,463808459]
    assert tangent_check(positive, pts, 10**8, 0, 6, Q(1762,1000), Q(1,1000)) == Q(1756,1000)
    pts = [-25000000,-24017684,-20673352,-17906617,29005292,
           49755681,68800381,78581750,128452295,161238419,
           193055796,217346121,237001128,270783549,309313186,
           338347052,429717001]
    h = tangent_check(signed, pts, 10**8, -Q(1,4), 5, Q(151,100), Q(1,1000))
    assert h == Q(6019,4000)
    loss = sum(w*(len(p)-1) for w,p in signed)/Q(1000)
    assert loss == Q(2488,1000)
    assert h-loss*LOG2[1]/7 > Q(12583,10000)
    irreducible((1,-1,-3,1,1), 2)
    for w, p in positive[5:8]:
        irreducible(p, 2)
    for (w, poly), p in zip(signed[3:], [2, 2, 3, 2]):
        irreducible(poly, p)
        assert Q(-poly[1],len(poly)-1) > Q(5,4)
    # Nine values suffice to check identities of degree at most eight.
    for x in range(-4,5):
        assert x**8-7*x**6+13*x**4-7*x*x+1 == (
            (x**4-x**3-3*x*x+x+1)*(x**4+x**3-3*x*x-x+1))
        assert x**8-7*x**6+14*x**4-8*x*x+1 == (
            (x**4-2*x*x-1)**2-3*(x**3-2*x)**2)
    print("Trace certificates, irreducibilities and both quartic identities pass")
    print("At rho <= 1/7 the off-root mean of (k^2-1)/4 exceeds 1.2583")


def archimedean():
    rows = [(1,1233,[(-2,1,600),(0,-1,906),(0,0,357),(0,1,8),
                      (1,-1,719),(1,0,1463),(2,-1,226),(2,0,113)]),
            (5,2823,[(-2,1,1439),(-1,0,1721),(-1,1,3010),(-1,2,645),
                      (0,1,933),(0,2,181)])]
    s0, s1 = Q(223606797,10**8), Q(223606798,10**8)
    assert s0*s0 < 5 < s1*s1
    assert 25-3-8*upper_log(9) > 4
    for k2, constant, terms in rows:
        assert sum(w for i,j,w in terms) < 8000 and constant < 3000
        for sign in (-1, 1):
            us = [(1+sign*z)/2 for z in (s0,s1)]
            assert all(abs(i+j*u)<4 for i,j,w in terms for u in us)
            # Split [-5,5] into 970 intervals. The feasibility expression is
            # convex in x and affine in u after substituting k^2 exactly.
            def feasible(x, u):
                k = 1 if k2 == 1 else 2*u-1
                return x*x-2*k*x-k2+2+4*u
            bounds = []
            for n in range(-485, 485):
                points = [Q(n,97), Q(n+1,97)]
                if max(feasible(x,u) for x,u in product(points,us)) < 0:
                    continue
                g = min(x*x for x in points) + Q(sign*constant,1000)
                # Every cell lies entirely on one side of the origin.
                assert points[0]*points[1] >= 0
                for i,j,w in terms:
                    d = max(abs(x+i+j*u) for x,u in product(points,us))
                    assert d > 0 and w > 0
                    g -= Q(w,1000)*upper_log(d)
                bounds.append(g)
            h = min(bounds)
            assert h > 2
            print("k^2 =", k2, "sign", sign, "on [-5,5] lower bound in thousandths", 1000*h//1)


if __name__ == "__main__":
    residue_check()
    trace_checks()
    archimedean()
