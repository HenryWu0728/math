"""Exact finite checks for quadratic-dyadic.tex, Appendix B. No numerical sampling."""
from itertools import product, combinations_with_replacement
from fractions import Fraction as Q
from split_sqrt2 import energy, lower, floor1000

if not __debug__:
    raise RuntimeError("Enable assertions")

# Basis 1,pi with pi^2=3, and uniformizer 1+pi. The first digit is
# the constant digit in the uniformizer expansion.
def lift(index):
    a,b = 0,0
    for i in range(7,-1,-1):
        a,b = (a+3*b+((index >> i)&1))%16,(a+b)%16
    return a,b

digits = [lift(i) for i in range(256)]
assert len(set(digits)) == 256


def sq(a,b):
    return (a*a+3*b*b)%16,(2*a*b)%16


squares = {sq(a,b) for a,b in digits}


def U(h,x,y):
    result = 0
    for i,(a,b) in enumerate(digits):
        c,d = sq(a+h,b)
        if ((c+x)%16,(d+y)%16) in squares:
            result |= 1 << i
    return result


def check_square():
    D = [(x,y) for x,y in product(range(16),range(0,16,2)) if (x%4,y%4)!=(0,0)]
    left = {U(0,x,y) for x,y in D}
    right = {U(1,x,y) for x,y in D}
    E = min(energy(t) for t in left)
    F = min(energy(t & u) for t,u in product(left,right))
    A = min(lower(t) for t in left)
    B = min(lower(t & u) for t,u in product(left,right))
    assert A > Q(63,10) and B > 10
    print("Minimum energies",E,F,"lower bounds in thousandths",floor1000(A),floor1000(B))


def check_mod4():
    # Labels 0,1,2,3 stand for 0,1,pi,1+pi respectively.
    s = [(0,0),(1,0),(3,0),(0,2)]
    def sumsq(L):
        return tuple(sum(s[x][j] for x in L)%4 for j in (0,1))
    binary = {sumsq(u) for u in product(range(4),repeat=2)}
    assert len(binary) == 7 and (2,2) not in binary
    for i,expected in enumerate([[(1,1,3),(2,2,3)],[(0,2,3)],
                                 [(0,1,3)],[(0,1,1),(0,2,2)]]):
        a,b = s[i]
        triples = [u for u in combinations_with_replacement(range(4),3)
                   if sumsq(u) == ((a+2)%4,(b+2)%4)]
        assert triples == expected
        for x,y,z in triples:
            assert i not in (x,y,z)
            assert x^y^z == (3 ^ ((i&1)<<1) ^ (i>>1))
            if x==0:
                assert 0 not in (i,y,z)
                assert (i,y,z).count(3) == 1
    for w,expected in enumerate([[(1,3)],[(2,1)],[(2,2),(3,3)],[(2,3),(3,1)]]):
        a,b = s[w]
        pairs = []
        for i,j in product((1,2,3),repeat=2):
            c,d = sumsq((i^1,j))
            if ((c+2-a)%4,(d-b)%4) not in binary:
                pairs.append((i,j))
        assert pairs == expected
        print("w =",w,"forbidden",pairs)


def check_constants():
    # Lower comparisons use e > 2.718 and powers after clearing denominators.
    a = Q(2,3)*Q(2718,1000)
    assert a*4 > Q(269,100)**2
    assert a**5*2**12 > Q(309,100)**10
    assert a*8 > Q(38,10)**2
    assert a**3*2**10 > 4**6
    assert Q(2,3)*Q(63,10)**2 > 5**2
    assert Q(2,3)*10**2 > 6**2


if __name__ == "__main__":
    check_square()
    check_mod4()
    check_constants()
