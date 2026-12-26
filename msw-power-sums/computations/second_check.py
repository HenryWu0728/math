"""Auxiliary independent consistency checks, not used as hypotheses.

Run with Python 3.13, python-flint 0.9.0, sympy 1.14.0.
No data or code are imported from the primary checker.
"""
from collections import Counter
from fractions import Fraction
from math import comb
from flint import nmod_poly as poly
import sympy as sy


def critical():
    # A different field model. Scan all 60 possible F64 parameters
    # before the second-digit obstruction, both orderings at each.
    bits = 12
    m = 1 << bits
    T = poly([0,1],2)
    Q = T**12+T**6+T**4+T+1
    assert Q.factor()[1] == [(Q, 1)]
    residues = [pow(T, j, Q) for j in range(4095)]
    def key(y):
        return tuple(int(c) for c in y)
    logarithm = {key(x):i for i,x in enumerate(residues)}
    assert len(logarithm)==4095
    R = residues[1365]
    S = residues[2730]
    Z = poly([0,1],m)
    F = Z**12+Z**6+Z**4+Z+1
    root = pow(Z,4096**2,F)
    def lift(x):
        return pow(root,logarithm[key(x)] % 4095,F)
    def v(y):
        return min([bits]+[(int(c)&-int(c)).bit_length()-1 for c in y if int(c)])
    def inverse(x):
        return pow(x,4094,Q)
    # Precompute all paired solutions of a^2 + s*a + t = 0
    # using the map b -> b^2+b, before the second-digit test.
    pairs = {}
    for a in residues:
        pairs.setdefault(key((a*a+a)%Q),[]).append(a)
    ds = Counter()
    valid = Counter()
    for ii in range(63):
        z = residues[65*ii]
        if pow(z,3,Q)==1:
            continue
        s = (R+z*z)*inverse(z+z*z)%Q
        t = (z+R)*inverse(1+z)%Q
        assert (t*(t+s)+R*(s+1))%Q==0
        a_values = [b*s%Q for b in pairs[key(t*inverse(s*s)%Q)]]
        assert len(a_values)==2
        for a in a_values:
            p = s+a
            A = a*a%Q
            B = A+1
            E = p*p%Q
            D = E+1
            for j in range(1,16,2):
                h1=lift((E*inverse(pow(A,j,Q)))%Q)
                h2=lift((D*inverse(pow(B,j,Q)))%Q)
                x=lift(A)
                # Solve 1+h1*x^j+h2*(-1-x)^j=0, keeping x+y=-1 exact.
                for l in range(1,bits):
                    err=(1+h1*pow(x,j,F)+h2*pow(-1-x,j,F))%F
                    assert v(err)>=l
                    digit=poly([int(y)>>l & 1 for y in err],2)
                    invder=inverse((E*inverse(A)+D*inverse(B))%Q)
                    cor=(digit*invder)%Q
                    x+=poly([int(c)<<l for c in cor],m)
                assert (1+h1*pow(x,j,F)+h2*pow(-1-x,j,F))%F==0
                for n in range(2,17,2):
                    b1=lift(R*inverse(pow(A,n,Q))%Q)
                    b2=lift(S*inverse(pow(B,n,Q))%Q)
                    raw=(1+b1*pow(x,n,F)+b2*pow(-1-x,n,F))%F
                    order=v(raw)-((2*n)&-(2*n)).bit_length()+1
                    ds[order]+=1
                    assert order in (1,2,3)
                    if order>=2:
                        valid[(j%4,n%4)]+=1
                        assert order==2+(j%8==5 and n%8==0)
    assert ds == Counter({1:7200,2:432,3:48})
    print("Critical equations in alternate field, all pairs before digit 2:",sorted(ds.items()))
    print("Cases surviving the second digit:",sorted(valid.items()))


def cubic_remainders():
    # Compute every power sum by the coefficient formula from the
    # generating function. Evaluate the remainder by matrix powers.
    D=sy.Symbol("D")
    w=sy.Matrix([[1,-6-12*D],[1,-1+16*D]])
    cols=[sy.Matrix([1,0])]
    for k in range(1,38):
        cols.append((w*cols[-1]).applyfunc(sy.expand))
    def trace(n):
        u=sy.zeros(2,1)
        for j in range(n//2+1):
            if (n-2*j)%3:
                continue
            h=(n+j)//3
            c=Fraction(n*comb(h,j),h)
            assert c.denominator==1
            u+=((-1)**j*c.numerator)*cols[j]
        return u
    A,B,C,G,H=map(trace,(18,46,74,29,57))
    def zero(m,n):
        return all(sy.Poly(co,D,modulus=n).is_zero for co in m)
    assert zero(A-sy.Matrix([16*D**2-4*D,8*D]),32)
    assert zero(B-A-sy.Matrix([8*D+12,-8]),32)
    assert zero(C-2*B+A-sy.Matrix([16,0]),32)
    # After doubling, this is zero as an integer-valued function mod 64.
    assert zero(2*A+2*D*(B-A)+D*(D-1)*(C-2*B+A)
                -sy.Matrix([32*D*(D+1),0]),64)
    assert zero(2*G-sy.Matrix([32*(1+D**2)-48*D,-32*(1+D**2)]),128)
    assert zero(H-2*G-sy.Matrix([64*D*(1+D)-48,64*(D**2+1)]),128)
    print("Five remainder identities checked via the logarithmic trace formula.")


def projection():
    # Direct calculations for the specialization e1=1, p5=1+5h, p7=1+7k.
    X=sy.Symbol("X")
    q,r,h,k=sy.symbols('q r h k')
    p=[3,1,1-2*q]
    for i in range(3,8):
        p.append(sy.expand(p[-1]-q*p[-2]+r*p[-3]))
    assert sy.expand(p[5]-1-5*(1-q)*(r-q))==0
    assert sy.expand(p[7]-1-7*(r-q)*(1-q+q*q+r-q))==0
    eliminated=sy.factor(sy.resultant(p[5]-1-5*h,p[7]-1-7*k,r))
    print("Resultant in q for (1,5,7):", eliminated)
    # One reduced fiber certifying generic separability and three distinct cubics.
    p5=(p[5]-6)
    p7=(p[7]-8)
    R=sy.Poly(sy.resultant(p5,p7,r),q)
    assert R.degree()==3 and R.sqf_part().degree()==3 and R.eval(1)!=0
    disc=sy.discriminant(X**3-X**2+q*X-r,X)
    assert R.gcd(sy.Poly(sy.resultant(p5,disc,r),q)).degree()==0
    assert R.monic().as_expr()==q**3-q**2-1
    assert sy.rem(p5.subs(r,q-q**2),R.as_expr(),q)==0
    assert sy.rem(p7.subs(r,q-q**2),R.as_expr(),q)==0
    assert sy.rem(disc.subs(r,q-q**2),R.as_expr(),q)==q**2-31*q+5
    print("Three separable cubics for (p1,p5,p7)=(1,6,8), h=k=1.")
    # A further arithmetic sanity check for the claimed generic degree:
    # forced divisibility by six for all primitive triples in range.
    from math import gcd
    from itertools import combinations
    cnt=0
    for a,b,c in combinations(range(1,121),3):
        if gcd(gcd(a,b),c)!=1:
            continue
        mu=0
        if (a*b*c)%3:
            if a%3==b%3==c%3:
                mu=2*a
            elif a%3==b%3 or a%3==c%3:
                mu=a
            else:
                mu=min(2*a,b)
        degree=a*b*c-3*a*b*((a*b*c)%2)-2*mu
        assert degree>0 and degree%6==0
        cnt+=1
    assert cnt==235258
    print("Degree is positive and divisible by 6 in",cnt,"primitive cases up to c=120.")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("The auxiliary checks need enabled assertions.")
    critical()
    cubic_remainders()
    projection()

