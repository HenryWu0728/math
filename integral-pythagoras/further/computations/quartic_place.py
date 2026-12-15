"""Rational certificates for the unramified quartic dyadic place.
Run with python3 -B computations/quartic_place.py. Assertions required."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement
import residue_flow as R

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

R.init(4)
F = {0,1,6,7}
S = {2,3,4,5}
A = {8,10,12,15}
B = {9,11,13,14}
assert R.orb(2)==S and R.orb(8)==A and R.orb(9)==B
assert R.orb(6)=={6,7}

def triples(t,u):
    return sorted(tuple(sorted(r)) for r in combinations_with_replacement(range(16),3)
                  if (r[0]^r[1]^r[2])==t^u
                  and (R.mul(r[0],r[1])^R.mul(r[0]^r[1],r[2]))==R.mul(t,u)^1)
for t,u,l in [
    (2,7,[(2,8,15),(5,12,12),(6,9,10)]),
    (10,6,[(3,4,11),(10,10,12),(13,14,15)]),
    (9,6,[(4,6,13),(5,5,15),(9,10,12)])]:
    assert triples(t,u)==l
assert {v for v in range(16) if R.mul(v,v)^R.mul(6,v)^1==0}=={10,12}
print("Three residue rows certified, including the complete Frobenius orbits")

# Auxiliary for (t-k)^2 >= 2(k^2-1-2u), u^2=u+1.
# The entries are (i,j,weight in thousandths) for log |t+i+j*u|.
tests = [
 ((1,0),1233,[(-2,1,600),(0,-1,906),(0,0,357),(0,1,8),
               (1,-1,719),(1,0,1463),(2,-1,226),(2,0,113)]),
 ((-1,2),2823,[(-2,1,1439),(-1,0,1721),(-1,1,3010),
                (-1,2,645),(0,1,933),(0,2,181)])]

@lru_cache(None)
def loghi(n,d=1000000):
    # An integer upper bound for 10^6 log(n/d).
    assert n>0
    if n<d:return -loglo(d,n)
    return logseries(n,d)[1]

def loglo(n,d):
    assert n>=d
    return logseries(n,d)[0]

def logseries(n,d):
    count=0
    while n>2*d:
        count+=1
        d*=2
    # Truncate at exponent 13, with z<=1/3. Round each integer term down.
    x=n-d
    y=n+d
    a=sum(2*10**6*x**j//(j*y**j) for j in range(1,14,2))
    # 2*10^6 sum_{j odd >=15} (1/3)^j / j < 1.
    # 693147/1e6 < log(2) < 693148/1e6.
    return a+count*693147, a+8+count*693148

def check_bounds():
    D=10**6
    z=Q(1,3)
    l=2*sum(z**j/j for j in range(1,14,2))
    r=2*z**15/(15*(1-z*z))
    assert 693147<D*l<D*(l+r)<693148 and D*r<1
    assert 2236066**2<5*D**2<2236068**2
    for (a,b),v,w in tests:
        assert v<=3000 and sum(m for i,j,m in w)<8000
        for sign in (-1,1):
            e=sorted(((D+sign*2236066)//2,(D+sign*2236068)//2))
            assert max(abs(i*D+j*u) for i,j,m in w for u in e)<=4*D
            k=sorted(a*D+b*u for u in e)
            low=100
            for p in range(-6*D,6*D,10000):
                q=p+10000
                # The two k^2 values are exactly 1 and 5.
                r=1 if b==0 else 5
                if max((p-k[1])**2,(q-k[0])**2)<2*D*((r-1)*D-2*e[1]):
                    continue
                s=max(0,p,-q)**2
                f=1000*s+sign*v*D*D
                for i,j,m in w:
                    h=max(abs(t+i*D+j*u) for u in e for t in (p,q))
                    f-=m*D*loghi(h)
                low=min(low,Q(f,1000*D*D))
            print("k", (a,b), "sign", sign, "lower bound in thousandths", low*1000//1)
            assert low>2
    assert loghi(10*D)<2400000

check_bounds()
# The supplied auxiliary off its roots, with a one-seventh ramified allowance.
weights=[870,308,67,116,117,129,36]
degs=[1,1,1,2,3,4,4]
total=sum(w*d for w,d in zip(weights,degs))
assert Q(6019,4000)-Q(1,7)*Q(7,10)*Q(total,1000)>Q(5,4)
print("Both real tests and the one-seventh allowance certified")
