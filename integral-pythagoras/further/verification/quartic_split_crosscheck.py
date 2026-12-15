"""Independent rational checks of the quartic tests in Section 3.
Run python3 -B verification/quartic_split_crosscheck.py from the project.
The log and finite polynomial routines come from the prior independent audit.
"""
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from math import isqrt
from quartic_place_crosscheck import upper_log, irreducible

if not __debug__:
    raise RuntimeError("Assertions required.")


def reduction():
    f = (1, -1, -3, 1, 1)
    irreducible(f, 2)
    # In residue notation of the note v=r^3. The four basis vectors
    # 1,v,v^2,v^3 map to labels 1,8,12,10 using r^4=r+1.
    rpows = [1, 2, 4, 8]
    for j in range(4,13):
        rpows.append(rpows[j-3] ^ rpows[j-4])
    assert rpows[::3] == [1,8,12,10,15]
    assert 8 ^ 15 == 7 and 1 ^ 7 == 6 and 12 ^ 10 == 6 and 10 ^ 15 == 5

    # Work directly in (Z/4)[v]/(f) with the bit representatives in the v basis.
    squares = {}
    for bits in product(range(2), repeat=4):
        label = 0
        for b, p in zip(bits, rpows[::3]):
            label ^= b*p
        assert label not in squares
        terms = [0]*7
        for i,j in product(range(4), repeat=2):
            terms[i+j] += bits[i]*bits[j]
        while len(terms) > 4:
            top = terms.pop()
            for j in range(1,5):
                terms[-j] -= f[j]*top
        squares[label] = tuple(x % 4 for x in terms)
    assert sorted(squares) == list(range(16))
    def sqsum(row):
        return tuple(sum(squares[i][j] for i in row) % 4 for j in range(4))
    target = sqsum((5,6,1,1))
    rows = [a for a in combinations_with_replacement(range(16),3) if sqsum(a) == target]
    assert rows == [(3,8,8), (5,10,12), (7,11,15)]
    assert all({0,1,6}.isdisjoint(a) for a in rows)
    print("Direct enumeration of sums of squares in the v basis passed")


def radicals(sign_u, sign_t, a):
    def root_bounds(x):
        d = 10**13
        n = isqrt((x*d*d)//1)
        return Q(n, d), Q(n+1, d)
    us = [(1+sign_u*y)/2 for y in root_bounds(Q(5))]
    # u^2=1+u, t^2+t=u^2, v=t/u.
    ts = [(-1+sign_t*y)/2 for u in us for y in root_bounds(5+4*u)]
    assert min(us)*max(us)>0
    for u,t in product(us, ts):
        assert a < 10**7*t/u < a+1
    return list(product(us, [min(ts), max(ts)]))


def quadmax(l, h, u, b, d):
    # X^2-(3+b*u)X+1+d*u. The dependence on u is affine.
    k = 3+b*u
    center = max(l, min(h, k/2))
    return max(abs(x*x-k*x+1+d*u) for x in (l, h, center))


def verify_row(sign_u, sign_t, a, r, bound):
    box = radicals(sign_u, sign_t, a)
    us = sorted({u for u,t in box})
    assert min(4+2*u-t for u,t in box)>0
    qmax = max(4+2*u-t for u,t in box)
    def shifts(u,t):
        return 0, 1, 1+u-t, 1+u, 2+u+t
    ranges = [tuple({Q(y) for y in col}) for col in zip(*(shifts(u,t) for u,t in box))]
    def aux(l, h):
        # Bound all five linear and four quadratic absolute values from above.
        penalty = sum(m*upper_log(max(abs(l-min(s)),abs(h-max(s)),
                                      abs(h-min(s)),abs(l-max(s))))
                      for m,s in zip((118,109,20,84,20), ranges))
        for b,d,m in ((0,0,10),(1,0,16),(1,1,19),(2,1,9)):
            penalty += m*upper_log(max(quadmax(l,h,u,b,d) for u in us))
        return (r*l/qmax-penalty)/1000

    # Adaptive bisection on X, starting at [0, max Q].
    work = [(Q(0), qmax, 0)]
    num = 0
    while work:
        l,h,depth = work.pop()
        if aux(l,h) > Q(bound, 10**6):
            num += 1
        else:
            assert depth < 30
            m = (l+h)/2
            work.extend(((l,m,depth+1),(m,h,depth+1)))
    print("v*10^7 floor", a, "bound in millionths", bound, "cells", num)
    return tuple(Q(r,1000)*min(values)/qmax for values in zip(
        *((1+u-t, 2+u+t, 2-u) for u,t in box)))


def real_test():
    rows = [(-1,-1,20952939,1232,535428),
            (1,-1,-13556743,1230,144188),
            (1,1,7376403,788,145346),
            (-1,1,-4772600,750,535978)]
    assert sum(row[-2] for row in rows)==4000
    assert 3*sum(row[-1] for row in rows)>4*10**6
    values = [verify_row(*row) for row in rows]
    means = [sum(entries)/4 for entries in zip(*values)]
    assert all(y>Q(k,10**6) for y,k in zip(means,(337204,337273,422392)))
    print("Exceptional J lower bounds in millionths", [y*10**6//1 for y in means])


if __name__=="__main__":
    reduction()
    real_test()
