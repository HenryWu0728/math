"""Exact checks of the local comparison and both sharpness constructions.

All finite examples are separate from the proof. Python 3.13 and python-flint.
"""
from fractions import Fraction
from math import comb
import json
import platform

import flint
from flint import fmpz_poly, nmod_poly


def v3(n):
    if not n:
        return float("inf")
    if isinstance(n, Fraction):
        return v3(n.numerator) - v3(n.denominator)
    s = 0
    while n % 3 == 0:
        n //= 3
        s += 1
    return s


def comparison():
    a = nmod_poly([0, 1], 3)
    b = -1-a
    d = a*b
    w = a**3-a
    wp = a**9-a
    # Constant, linear and quadratic coefficients of the cross product
    # Z (W' - t) + D^6 (W - t) for Q=3.
    z = [d**4, d**3*(a-b), d**3]
    c = [z[0]*wp+d**6*w, z[1]*wp-z[0]-d**6, z[2]*wp-z[1]]
    assert c[2] == d**3*(a-1)**9
    g = c[0].gcd(c[1])
    assert g.gcd(c[2]) == (a*(a+1))**3
    cubic = a**3+a**2+a+2
    assert all(cubic(i) != 0 for i in range(3))
    assert (a**13-1) % cubic == 0 and (b**13-1) % cubic == 0
    assert c[0] % cubic == 0 and c[1] % cubic == 0 and c[2] % cubic != 0
    # Eliminate y from the triple 2,84,119 with U=x^2 and V=y^2=-1-U.
    u = fmpz_poly([0, 1])
    v = -1-u
    f = 1+u**42+v**42
    g119 = (1-u**119-v**119)**2-4*(u*v)**119
    r = f.resultant(g119)
    assert v3(r) == 76
    return dict(gcd_first_two=str(g), gcd_all=str(g.gcd(c[2])),
                cubic=str(cubic), quadratic_remainder=str(c[2] % cubic),
                v3_integer_resultant_2_84_119=v3(r))


def binomial():
    """Check rational positive exponents and negative values of r-1."""
    count = 0
    for s in range(1, 7):
        for den in (1, 2, 5, 7, 13, 97, 1009):
            for num in (-7, -2, -1, 1, 2, 4, 13):
                u = Fraction(3**s*num, den)
                if 1+u <= 0:
                    continue
                r, c = 1+u, Fraction(1)
                for j in range(1, 2*3**s+2):
                    c *= (r-j+1)/j
                    if j < 2:
                        continue
                    count += 1
                    i = min(s, v3(j*(j-1)))
                    assert v3(c) >= s-i
                    if j == 2:
                        assert v3(c) == s
                    if i and j in (3**i, 3**i+1):
                        assert v3(c/3**(s-i) - u/3**s) >= 1
    return count


def ring(precision, modulus):
    """Quotient by i^2+1 and a monic polynomial in T over Z/3^precision[i].
    Each entry is a pair (a,b) for a+b*i. The given coefficients are the
    constant through penultimate coefficients of the monic polynomial.
    """
    p = 3**precision
    n = len(modulus)
    zero = (0, 0)

    def constant(a, b=0):
        return [(a % p, b % p)] + [zero]*(n-1)

    t = [zero, (1, 0)] + [zero]*(n-2)

    def add(*args):
        return [(sum(a for a, _ in z) % p, sum(b for _, b in z) % p)
                for z in zip(*args, strict=True)]

    def multiply(x, y):
        terms = [[0, 0] for _ in range(2*n-1)]
        for j, (a, b) in enumerate(x):
            for k, (c, d) in enumerate(y):
                terms[j+k][0] += a*c - b*d
                terms[j+k][1] += a*d + b*c
        for j in range(2*n-2, n-1, -1):
            a, b = terms[j]
            for k, (c, d) in enumerate(modulus):
                terms[j-n+k][0] -= a*c - b*d
                terms[j-n+k][1] -= a*d + b*c
        return [(a % p, b % p) for a, b in terms[:n]]

    def power(x, e):
        ans = constant(1)
        while e:
            if e & 1:
                ans = multiply(ans, x)
            e >>= 1
            if e:
                x = multiply(x, x)
        return ans

    def valuation(z):
        # Both moduli used here are Eisenstein over the unramified base.
        # Terms in different T-degrees have distinct valuations modulo Z.
        v = min(min(v3(a), v3(b))+Fraction(j, n)
                for j, (a, b) in enumerate(z))
        return None if v >= precision else str(v)

    def value(x, y, exponent):
        return valuation(add(constant(1), power(x, exponent), power(y, exponent)))

    return constant, t, add, multiply, power, value


def sharp_zero():
    # precision 3 means modulo 27. The uniformizer T satisfies T^3=3(i-T).
    c, t, add, mul, power, value = ring(3, [(0, -3), (3, 0), (0, 0)])
    # A principal unit of depth at least 1/3 raised to 27 is 1 mod 27.
    # Raising to 81=9^2 gives the Teichmuller lifts of 1+i and 1-i.
    r = pow(8, -1, 27)
    x = mul(power(c(1, 1), 81), power(add(c(1), t), r))
    y = mul(power(c(1, -1), 81), power(add(c(-2), mul(c(-1), t)), r))
    assert power(x, 8) == add(c(1), t)
    assert power(y, 8) == add(c(-2), mul(c(-1), t))
    values = [value(x, y, j) for j in (3, 8, 33)]
    assert values[1] is None and '5/3' in values
    assert all(a is None or Fraction(a) >= Fraction(5, 3) for a in values)
    return values


def sharp_positive(limit):
    # T=x-1. The monic polynomial is (1+(1+T)^6+(2+T)^6)/2.
    mod = []
    for j in range(6):
        a = comb(6, j)*(1+2**(6-j)) + int(j == 0)
        # The leading coefficient 2 is invertible in the coefficient ring.
        mod.append((a * pow(2, -1, 3**(limit+3)) % 3**(limit+3), 0))
    assert v3(mod[0][0]) == 1 and all(v3(a) >= 1 for a, _ in mod)
    c, t, add, mul, power, value = ring(limit+3, mod)
    x, y = add(c(1), t), add(c(-2), mul(c(-1), t))
    assert value(x, y, 1) is None and value(x, y, 6) is None
    ans = [value(x, y, 3*(2+3**s)) for s in range(1, limit+1)]
    assert ans == [str(s+1) for s in range(1, limit+1)]
    return ans


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    report = dict(python=platform.python_version(), platform=platform.platform(),
                  machine=platform.machine(), python_flint=flint.__version__,
                  flint=flint.__FLINT_VERSION__, comparison=comparison(),
                  binomial_coefficients=binomial(),
                  valuations_3_8_33_mod_27=sharp_zero(),
                  last_valuation_s_1_through_30=sharp_positive(30))
    print(json.dumps(report, indent=2))

