"""Exact finite checks for quadratic-dyadic.tex, Appendix B. Standard library only."""
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from functools import lru_cache
from math import factorial
from pair_certificate import loghi, L2, R as SCALE

if not __debug__:
    raise RuntimeError("Enable assertions")

# Digit j is the coefficient of pi^j, pi^2=2, for 0 <= j < 8.
# These 256 representatives cover the integers modulo 16.
M = 16
digits = [(sum(((x >> (2*j)) & 1) << j for j in range(4)),
           sum(((x >> (2*j+1)) & 1) << j for j in range(4)))
          for x in range(256)]
assert len(set(digits)) == 256


def sq(a,b):
    return (a*a+2*b*b) % M, (2*a*b) % M


def add(x,y):
    return tuple((a+b)%M for a,b in zip(x,y))


def neg(x):
    return tuple(-a%M for a in x)


def target(s):
    return 6, (2*s)%M


squares = {sq(a,b) for a,b in digits}
binary = {add(x,y) for x,y in product(squares,repeat=2)}
signs = (1,-1)
assert all(target(s) not in binary for s in signs)
all_bits = (1 << 256)-1


@lru_cache(None)
def support(h,d,unary=False):
    allowed = squares if unary else binary
    return sum(1 << i for i,(a,b) in enumerate(digits)
               if add(sq(a+h,b),d) in allowed)


def B(h,s,w2):
    return support(h,add(target(s),neg(w2)))


# A class modulo pi^8, with total probability 1, contributes 1 for
# this digit and 1 for all higher digits. Zero conductance means empty.
@lru_cache(None)
def conduct(bits,depth):
    if not bits:
        return Q(0)
    if depth == 0:
        return Q(1,2)
    k = 1 << (depth-1)
    a = conduct(bits & ((1 << k)-1),depth-1)
    b = conduct(bits >> k,depth-1)
    return (a+b)/(1+a+b)


def reverse(i):
    return int(format(i,'08b')[::-1],2)


@lru_cache(None)
def energy(mask):
    # The cap 4 gives a convenient finite lower bound for the empty case.
    if not mask:
        return Q(4)
    bits = 0
    while mask:
        once = mask & -mask
        bits |= 1 << reverse(once.bit_length()-1)
        mask -= once
    return min(Q(4), 1/conduct(bits,8)-1)


@lru_cache(None)
def cost(E):
    x = Q(1,2)+Q(693,1000)*E
    return sum(x**i/factorial(i) for i in range(13))


def lower(mask):
    return cost(energy(mask))


def floor1000(x):
    return (1000*x.numerator)//x.denominator


def check_residues():
    residues = list(product(range(2),repeat=2))
    for s in signs:
        for t in residues:
            goal = add(sq(*t),target(s))
            for rs in combinations_with_replacement(residues,3):
                val = (0,0)
                for r in rs:
                    val = add(val,sq(*r))
                if all((a-b)%4 == 0 for a,b in zip(goal,val)):
                    a,b = t
                    # Sum of the three roots = (1+pi)t modulo 2.
                    assert (sum(r[0] for r in rs)-a) % 2 == 0
                    assert (sum(r[1] for r in rs)-a-b) % 2 == 0
        for x in binary:
            d = add(target(s),neg(x))
            assert d[1]%2 == 0 and (d[0]%4,d[1]%4) != (0,0)


def check_one():
    differences = [(x,y) for x,y in product(range(16),range(0,16,2))
                   if (x%4,y%4) != (0,0)]
    one = {support(0,d,True) for d in differences}
    two = {support(1,d,True) for d in differences} | {B(1,1,(0,0))}
    alone = min(map(lower,one))
    together = min(lower(x & y) for x,y in product(one,two))
    assert alone > Q(63,10) and together > Q(81,10)
    print("Single and paired square bounds, thousandths",floor1000(alone),
          floor1000(together))


def check_start():
    # w in the first two tests can be an arbitrary local integer.
    left = {B(0,1,w) for w in squares}
    right = {B(1,1,w) for w in squares}
    first = min(map(lower,left))
    both = min(lower(x & y) for x,y in product(left,right))
    assert first > Q(38,10) and both > Q(42,10)
    print("Arbitrary binary bounds, thousandths",floor1000(first),floor1000(both))


def check_patterns():
    feasible = {}
    blocked = []
    for i,j in product(range(2),repeat=2):
        for k,l in product(range(3),repeat=2):
            z = B(0,1,(i,0)) & B(0,-1,(j,0)) & B(1,1,(k,0)) & B(1,-1,(l,0))
            cap = min(6-i,6-j,7-k,7-l)
            if lower(z) <= cap:
                feasible[i,j,k,l] = z
            else:
                blocked.append(lower(z)-cap)
    assert set(feasible) == {(0,0,1,1),(1,1,0,0)}
    print("Patterns",list(feasible),"excluded gaps in thousandths >=",floor1000(min(blocked)))
    for (i,j,k,l),z in feasible.items():
        assert energy(z) == Q(10,7)
        complete = min(lower(z & B(-1,1,(a,0)) & B(-1,-1,(b,0)))
                       for a,b in product(range(3),repeat=2))
        assert complete > Q(65,10)
        print("i =",i,"final bound in thousandths",floor1000(complete))
        check_exception(i,z)


weights = ((55,175,25,19), (150,35,40,32))
nodes = ((1665141,18088747,26866536,40779575),
         (6312130,14193785,24979658,40214427))


def check_real(i):
    limit = (Q(111,100), Q(125,100))[i]
    for j,n in enumerate(nodes[i]):
        t = Q(n,10**7)
        assert j < t < j+1 or (j == 3 and 3 < t < 6)
        g,slope = t,Q(1)
        for k,w in enumerate(weights[i]):
            x = t-k
            g -= Q(w,100)*Q(loghi(abs(x.numerator),x.denominator),SCALE)
            slope -= Q(w,100)/x
        assert abs(slope) < Q(1,10000) and g > limit+Q(6,10000)
    assert sum(Q(w,100*(6-k)) for k,w in enumerate(weights[i])) < 1
    return limit


def check_exception(i,z):
    real = check_real(i)
    best = 100
    for (a,b),s in product(digits,signs):
        x,y = sq(a,b)
        E = energy(z & B(-1,s,(x,y)))
        val = Q(0)
        for k,w in enumerate(weights[i]):
            norm = (x-k)**2-2*y*y
            val += Q(w,200)*sum(norm % (1 << j) == 0 for j in range(1,9))
        best = min(best, 3*E+Q(693,1000)*val)
    assert real+best > Q(78,10)
    print("i =",i,"auxiliary bound in thousandths",floor1000(real+best))


if __name__ == "__main__":
    assert Q(L2,SCALE) > Q(693,1000)
    assert sum(Q(3,2)**i/factorial(i) for i in range(6))*Q(693,1000)>3
    check_residues()
    check_one()
    check_start()
    check_patterns()
