"""Exact small-index experiment for Theorems 1.1 and 1.2.

Run with Python 3.13 and python-flint 0.9.0. The test uses only univariate
polynomial gcds over Q. It is separate from the proof in the paper.
"""
from functools import lru_cache
from math import gcd
from collections import Counter
from flint import fmpz_poly

bound=36
X=fmpz_poly([0,1])
phi3=1+X+X**2


@lru_cache(None)
def eliminant(m,n):
    # m<n, n positive. Eliminate y from y^j=-(1+x^j).
    assert m and m<n and n>0
    sign=1 if (m+n)%2==0 else -1
    if m>0:
        return (1+X**m)**n-sign*(1+X**n)**m
    return (1+X**(-m))**n*(1+X**n)**(-m)-sign*X**(-m*n)


def run():
    if not __debug__:
        raise RuntimeError("This test requires enabled assertions.")
    counts=Counter()
    for b in range(1,bound):
        for a in range(-bound,b):
            if a==0:
                continue
            ab=eliminant(a,b)
            for c in range(b+1,bound+1):
                if gcd(gcd(abs(a),b),c)>1:
                    continue
                poly=ab.gcd(eliminant(a,c)).gcd(eliminant(b,c))
                # In the positive all-odd case elimination also detects
                # the two coordinate points on this affine chart.
                if a>0 and (a*b*c)%2:
                    poly,r=divmod(poly,(X*(1+X))**a)
                    assert not r
                # A root at either primitive cube root is simple unless
                # all three signed indices are congruent modulo three.
                if (a*b*c)%3:
                    multiplicity=1+int(a%3==b%3==c%3)
                    poly,r=divmod(poly,phi3**multiplicity)
                    assert not r
                assert poly.degree()==0,(a,b,c,poly)
                counts["positive" if a>0 else "mixed signs"]+=1
    print("Exact gcd of three eliminants for all primitive a<b<c, a!=0, b>0, |n| <=",bound)
    print("No residual factors:",sorted(counts.items()))


if __name__=="__main__":
    run()
