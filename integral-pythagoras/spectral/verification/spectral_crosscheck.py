"""Independent rational checks for Short lists of algebraic integers and the different.
Run from the spectral directory using python3 -B verification/spectral_crosscheck.py.
"""

from fractions import Fraction as Q
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def log_small(x):
    # For x in [1,2], log x = -log(1-z) where 0 <= z <= 1/2.
    # Bound the tail with a geometric series and round the interval outwards.
    assert 1 <= x <= 2
    z = 1-Q(1)/x
    y = sum(z**j/j for j in range(1, 43))
    u = y + z**43/(43*(1-z))
    d = 10**13
    return Q((d*y)//1, d), Q(-((-d*u)//1), d)


LOG2 = log_small(2)


@lru_cache(None)
def log_interval(x):
    x = Q(x)
    assert x > 0
    j = 0
    while x >= 2:
        j += 1
        x /= 2
    while x < 1:
        j -= 1
        x *= 2
    lo, hi = log_small(x)
    l2, h2 = sorted(j*w for w in LOG2)
    return lo+l2, hi+h2


def upper(x):
    return log_interval(x)[1]


def lower(x):
    return log_interval(x)[0]


def gamma():
    def angle(q):
        # arctan(q), even number of terms is a lower bound.
        return sum((-1)**j*q**(2*j+1)/(2*j+1) for j in range(12))
    # arctan(1/2)+arctan(1/3) = pi/4.
    pi_lo = 4*(angle(Q(1, 2))+angle(Q(1, 3)))
    h = sum(Q(1, j) for j in range(1, 257))
    # Lower bound for H_256 - log(256) minus the trapezoid remainder bound.
    value = h-8*LOG2[1]-Q(1, 512)+lower(2*pi_lo)
    assert value > Q(241509, 100000)
    return value


def spectral_bound():
    a, b, c, d = Q(79, 250), Q(1, 3), Q(237, 250), Q(1)
    # Sum the indicator of the outer interval and of the inner interval.
    inner = b, c
    outer = a, d
    mass = (d-a)+(c-b)
    assert 2*(c-b)/mass == Q(922, 974)
    g = gamma()

    def big(t):
        return t*upper(t)

    def small(t):
        return t*lower(t)

    def phi(l, r):
        return big(r)-small(l)-small(r-l)-g*(r-l)

    def adjacent(y, z):
        return small(y+z)-big(y)-big(z)

    def pos(i, j):
        l, r = i
        m, n = j
        return small(l+m)+small(r+n)-big(r+m)-big(l+n)

    # The common interval in both indicators contributes one further phi.
    same = (phi(*outer)+3*phi(*inner)
            -adjacent(b-a, c-b)-adjacent(c-b, d-c))/2
    reflected = -(pos(outer, outer)+2*pos(inner, outer)+pos(inner, inner))/4
    # The smaller scaled endpoints determine the only nonzero contacts.
    assert a < b < c/2 < d/2 < c < d
    assert b/2 < a and d/4 < a and d/3 == b and c/3 == a
    contacts = (d+c-2*a-2*b)*upper(2)+(b-a)*upper(3)
    neg_cost = -(same+reflected+contacts)
    assert neg_cost/mass > Q(140159, 100000)
    assert Q(922, 974) < Q(947, 1000)
    print("Negative normalized cost > 1.40159, multiplier = 461/487")


def potential_bound():
    law = [(Q(19*i, 25), Q(w, 1000)) for i, w in
           zip(range(-2, 3), (221, 178, 202, 178, 221))]
    assert sum(w for x, w in law) == 1
    q = Q(407, 1000)
    # Use the four nonzero distances for the lower bound on E(nu).
    e = sum(2*v*w*lower(1+(x-y)**2)
            for x, v in law for y, w in law if y > x)
    # Even function, decreasing past 5/2. On [0,5/2] use Taylor bounds
    # centered on each subinterval with half-width 1/100.
    assert 5*q > 2
    r = Q(1, 100)
    for i in range(125):
        x = (2*i+1)*r
        top = 2*sum(w*upper(1+(x-y)**2) for y, w in law)-e-q*x*x
        slope = 4*sum(w*(x-y)/(1+(x-y)**2) for y, w in law)-2*q*x
        assert top+r*abs(slope)+(2-q)*r*r < Q(4429, 10000)
    assert Q(943, 1000)+upper(2*q)/2 < Q(8402, 10000)
    print("Majorant intercept < 0.4429, rounded list intercept < 0.8402")


def thresholds():
    target = Q(14015, 10000)
    loss = Q(947, 1000)
    offset = Q(8402, 10000)
    assert upper(Q(412, 100))/2 + upper(2) < target
    assert loss*Q(382, 1000) + upper(8)/2 < target
    assert offset + upper(Q(307, 100))/2 < target
    gap = target-offset-loss/100-upper(Q(3005, 1000))/2
    assert gap > Q(943, 1000*558)
    assert offset+upper(3)/2+loss/80+Q(943,1000*6100) < target
    print("At V <= 3 and D_* <= 1/80 the list length is at most 6100")
    print("Projected variances > 4.12, 3.07, 3.005 in the indicated regimes")
    print("H <= 2 for a nonrational integer forces D > 0.382")
    print("At V <= 3.005 and D_* <= 0.01 the list length is at most 558")


if __name__ == "__main__":
    spectral_bound()
    potential_bound()
    thresholds()
