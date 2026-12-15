"""Independent exact checks for the quartic tests in Section 3.
Run python3 -B verification/quartic_obstruction_crosscheck.py, assertions enabled.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import prod, isqrt
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions")


def residue():
    # Work in (Z/4)[v]/(v^4-v^3-3v^2+v+1), where v reduces to r^3.
    # The basis 1,v,v^2,v^3 has labels 1,8,12,10 in the r basis.
    bits = {}
    for t in product(range(2), repeat=4):
        label = t[0] ^ (8*t[1]) ^ (12*t[2]) ^ (10*t[3])
        bits[label] = t
    assert sorted(bits) == list(range(16))
    def mult(a,b):
        c = [0]*7
        for i,j in product(range(4), repeat=2):
            c[i+j] += bits[a][i]*bits[b][j]
        for k in reversed(range(4,7)):
            c[k-1] += c[k]
            c[k-2] += 3*c[k]
            c[k-3] -= c[k]
            c[k-4] -= c[k]
        return tuple(x%4 for x in c[:4])
    def quadratic(x,b):
        return all((a+c+d)%2==0 for a,c,d in zip(mult(x,x), mult(x,b), bits[1]))
    assert {x for x in bits if quadratic(x,7)} == {8,15}
    assert {x for x in bits if quadratic(x,6)} == {10,12}
    assert {8^10,8^12} == {2,4}
    for b in (8,10,12,2,4):
        assert not any(quadratic(x,b) for x in bits)
    squares = {x:mult(x,x) for x in bits}
    def sqsum(row):
        return tuple(sum(squares[i][k] for i in row)%4 for k in range(4))
    target = sqsum((8,10,1,1))
    rows = [a for a in combinations_with_replacement(range(16),3) if sqsum(a)==target]
    assert rows == [(1,5,6),(2,13,13),(7,9,12)]
    assert not any({0,8,10}.intersection(a) for a in rows)
    print("Mod-4 square table and all five F16 quadratic exclusions pass")


def identity():
    # Both sides have degree <=8 in each variable. Nine distinct values suffice.
    signs = list(product((-1,1), repeat=3))
    for g,x,y,z in product(range(9), repeat=4):
        a,b,c = x*x,y*y,z*z
        target = prod(g+i*x+j*y+k*z for i,j,k in signs)
        assert target == ((g*g-a-b-c)**2-4*(a*b+b*c+c*a))**2-64*g*g*a*b*c
    print("The eight-factor identity holds by exact polynomial interpolation")


class Interval:
    def __init__(self, lo, hi=None):
        self.lo, self.hi = Q(lo), Q(lo if hi is None else hi)
        assert self.lo <= self.hi

    def __add__(self, y):
        y = box(y)
        return Interval(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi,-self.lo)

    def __sub__(self,y):
        return self+(-y)

    def __rsub__(self,y):
        return (-self)+y

    def __mul__(self,y):
        y=box(y)
        a=[i*j for i,j in product((self.lo,self.hi),(y.lo,y.hi))]
        return Interval(min(a),max(a))

    __rmul__ = __mul__

    def __truediv__(self,y):
        assert y>0
        return Interval(self.lo/y,self.hi/y)

    def mag(self):
        return max(-self.lo,self.hi)

    def sq(self):
        return Interval(max(0,self.lo,-self.hi)**2,self.mag()**2)

    def root(self):
        assert self.lo>0
        m=10**14
        return Interval(Q(isqrt((self.lo*m*m)//1),m),Q(1+isqrt((self.hi*m*m)//1),m))


def box(y):
    return y if isinstance(y, Interval) else Interval(y)


def fields():
    y = box(5).root()
    pairs=[]
    for h, expected in (((1-y)/2,[7376403,-13556743]),((1+y)/2,[20952939,-4772600])):
        roots=[]
        for sign,a in zip((1,-1), expected):
            v = (h+sign*(5+h).root())/2
            assert a < 10**7*v.lo <= 10**7*v.hi < a+1
            roots.append(v)
        pairs.append(roots)
    return list(product(*pairs))


def candidates(left,right,critical):
    assert left.hi < right.lo
    yield left
    yield right
    for y in critical:
        if y.hi >= left.lo and y.lo <= right.hi:
            yield y


def cubic(v,w,s):
    b = s*w
    g = v+b
    p = v*b
    d = g.sq()-3*(p-1)
    center = g*(9*(p-1)-2*g.sq())/27
    rad = 2*d*d.root()/27
    # Nonzero stationary values of |W| occur at
    # 14 t^2 + 9 g t + 4 p = 0.
    root = (81*g.sq()-224*p).root()
    critical = [(-9*g+sgn*root)/28 for sgn in (-1,1)]
    return max(t.mag()**4*(t+v).mag()**5*(t+b).mag()**5
               for t in candidates(center-rad,center+rad,critical))


def joint(v,w):
    p = v*w
    q = v.sq()+w.sq()+2
    right = (1-p).sq()/4
    left = right-q.sq()/16
    # A nonzero stationary value of |x(x+p)^2| requires 3x+p=0.
    return max(x.mag()*(x+p).mag()**2 for x in candidates(left,right,[-p/3]))


def single(v):
    y = v.sq().hi
    return max(Q(1,4),y*(y+4)/16)


def ceiling(q):
    return -((-q)//1)


def one_variable(data):
    for s,k in ((-1,184),(1,276)):
        p = prod(cubic(v,w,s) for v,w in data)
        assert p < Q(k,1000)
        print("Cubic sign",s,"upper bound in millionths",ceiling(10**6*p))
    a=prod(single(y) for pair in data for y in pair)
    b=prod(joint(v,w) for v,w in data)
    assert a < Q(9310,10**6) and b < Q(28708,10**6)
    assert 2**16*a**7<1 and 2**24*b**7<1
    print("Binary bounds in millionths",ceiling(10**6*a),ceiling(10**6*b))


def sign_product(v,w,e):
    # For ordered nonnegative normalized squared coordinates a<=b<=c
    # set i/D = 3a and j/D = 1 - (c-b)^2/(1-3a)^2.
    # The second parameter may be set to zero if a=b=c=1/3.
    q = v.sq()+w.sq()+2
    q2, q3 = q.sq(), q.sq()*q
    pairs = []
    for s in (1,-1):
        u = (1-s*v*w).sq()
        h = 4*(v+s*w).sq()
        pairs.append((u.lo,u.hi,h.lo,h.hi))
    threshold = Q(2)**(52+e)

    @lru_cache(None)
    def corner(i,j,D):
        L = Q(4*D*i*(2*D-i)+3*(D-i)**2*j,12*D**3)
        T = Q(4*D*i*i*(3*D-2*i)+9*i*(D-i)**2*j,108*D**4)
        return (L*q2.lo,L*q2.hi,T*q3.lo,T*q3.hi)

    work = [(0,0,1)]
    depth = leaves = 0
    while work:
        i,j,D=work.pop()
        l,_,t,_=corner(i,j,D)
        _,r,_,u=corner(i+1,j+1,D)
        assert 0<=l<=r and 0<=t<=u
        mags = []
        # 16 B_s = ((1-s*v*w)^2-L)^2 - 4*(v+s*w)^2*T.
        for a,b,c,d in pairs:
            low = max(0,a-r,l-b)**2-d*u
            high = max(b-l,r-a)**2-c*t
            assert low<=high
            mags.append(max(-low,high))
        if mags[0]**5*mags[1]**8*u**2 < threshold:
            leaves+=1
            depth=max(depth,D.bit_length()-1)
        else:
            assert D<2**25
            work.extend((2*i+k,2*j+h,2*D) for k,h in product(range(2), repeat=2))
    print("Power-of-two exponent",e,"certified with leaves",leaves,"depth",depth)


if __name__ == "__main__":
    residue()
    identity()
    data=fields()
    one_variable(data)
    exponents=[21,-76,52,-30]
    assert 7*sum(exponents) < -4*52
    for pair,e in zip(data,exponents):
        sign_product(*pair,e)
