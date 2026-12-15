"""Rational checks for Short lists of algebraic integers and the different.

Run with python3 -B computations/spectral_certificate.py, assertions enabled.
The only external mathematical input to the implication is a stated
inequality of the OpenAI preprint. This script does not verify that input.
"""
from fractions import Fraction as Q
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def log_series(t):
    # 1 <= t <= 2. Integral of 2/(1-r^2), r between 0 and z.
    assert 1 <= t <= 2
    z = (t - 1) / (t + 1)
    s = 2 * sum(z ** j / j for j in range(1, 30, 2))
    return s, s + 2 * z ** 31 / (31 * (1 - z*z))


LOG2 = log_series(Q(2))


@lru_cache(None)
def logs(t):
    t = Q(t)
    assert t > 0
    if t < 1:
        l, r = logs(1/t)
        return -r, -l
    k = 0
    while t > 2:
        t /= 2
        k += 1
    l, r = log_series(t)
    return l+k*LOG2[0], r+k*LOG2[1]


def gamma_bound():
    # gamma >= H_n - log n - 1/(2n) by the trapezoid rule on [n,m].
    n = 128
    g = sum(Q(1,j) for j in range(1,n+1))-logs(n)[1]-Q(1,2*n)
    # Machin identity. Lower and upper estimates by alternating terms.
    def arc(x,m):
        return sum((-1)**j * x**(2*j+1)/(2*j+1) for j in range(m))
    pi = 16*arc(Q(1,5),6) - 4*arc(Q(1,239),3)
    assert pi > Q(314159,100000)
    g0 = g + logs(2*pi)[0]
    assert g0 > Q(241508,100000)
    return g0


def spectral():
    # Reciprocal frequencies. A term of either sign checked separately.
    a, b, c = Q(79,250), Q(1,3), Q(237,250)
    windows = [(a,b,1), (b,c,2), (c,Q(1),1)]
    assert 4*a>1
    def f(t,sign):
        assert t>=0
        return sign*t*logs(t)[int(sign>0)] if t else Q()
    gamma = gamma_bound()
    cost = mass = Q()
    for i,(l,r,m) in enumerate(windows):
        mass += m*(r-l)
        cost += m*m*(f(r,1)+f(l,-1)+f(r-l,-1)-gamma*(r-l))/2
        for j,(h,k,z) in enumerate(windows):
            if i<j:
                cost += m*z*(f(k-l,-1)+f(h-l,1)+f(k-r,1)+f(h-r,-1))/2
            cost += m*z*(f(k+r,-1)+f(h+r,1)+f(k+l,1)+f(h+l,-1))/4
            for p in (2,3):
                length = max(Q(),min(r,k/p)-max(l,h/p))
                cost += m*z*length*logs(p)[1]
    assert -cost/mass > Q(14015,10000)
    assert 2*(c-b)/mass < Q(947,1000)
    print("Spectral constant > 1.4015 and loss multiplier < 0.947")


def energy():
    # A five-point probability distribution and the slope of a global majorant.
    step = Q(19,25)
    weights = [Q(i,1000) for i in (221,178,202,178,221)]
    marks = [k*step for k in range(-2,3)]
    assert sum(weights)==1
    m = Q(407,1000)
    def potential(x,upper):
        return sum(w*logs(1+(x-y)**2)[upper] for w,y in zip(weights,marks))
    e = sum(w*potential(x,0) for w,x in zip(weights,marks))
    n = 50
    samples = (Q(i,n) for i in range(3*n+1))
    top = max(2*potential(x,1)-e-m*x*x for x in samples)
    # d/dx of twice the potential <= 2, |second derivative of
    # (twice the potential - m*x^2)| <= 4+2m < 5.
    assert 2-2*m*3<0 and 4+2*m<5
    assert top + Q(5,8*n*n) < Q(443,1000)
    assert Q(443,1000)+Q(1,2)+logs(2*m)[1]/2 < Q(8402,10000)
    print("Difference potential < 0.443 + 0.407*x^2, optimized constant < 0.8402")


def thresholds():
    k = Q(14015,10000)
    assert k-Q(8402,10000)>logs(Q(307,100))[1]/2
    assert k-logs(2)[1]>logs(Q(412,100))[1]/2
    assert k-logs(2)[1]-logs(2)[1]/2>Q(947,1000)*Q(382,1000)
    # Up to a common ideal of normalized log norm 0.01 may be discarded.
    assert k-Q(8402,10000)-Q(947,100000)>logs(Q(3005,1000))[1]/2
    assert k-Q(8402,10000)-Q(947,80000)-logs(3)[1]/2 > Q(943,1000*6100)
    print("Length bound 6100 for variance at most 3 and mean loss at most 1/80")
    print("Variance thresholds > 3.07, 4.12, 3.005 (erasing 0.01)")
    print("For H <= 2 the normalized log norm is > 0.382")


if __name__ == "__main__":
    spectral()
    energy()
    thresholds()
