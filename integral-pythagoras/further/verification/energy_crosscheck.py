"""Independent integer verification of the weight estimates.

Only the integer cut table is shared with computations/energy_certificate.py.
Run python3 -B verification/energy_crosscheck.py from the project directory.
Requires Python 3.9+ with assertions. No floating point or sampling.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, isqrt, lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

rows = [tuple(map(int,line.split())) for line in
        Path("computations/energy_cuts.txt").read_text().splitlines()]
assert len(rows)==208
for j,row in enumerate(rows):
    assert row[0]==j and len(row)==35
    assert 0<row[1]<200000 and 0<row[2]<200000
    assert all(abs(v)<=100000 for v in row[3:])

F = Q(2029,500)
LAST = 15

def ceil(a,b):
    return -((-a)//b)

def scale(d):
    return Q(999,1000) if d==3 else Q(1)

def geometric_means():
    # For d exact steps the product of (5/2+s) is (p+q)/2^(2^d).
    # At LAST steps p+2q suffices for all deeper levels by AM-GM.
    p,q = 5,2
    for j in range(LAST+1):
        if j>=3:
            z = 2*scale(j)*F
            n = 1<<j
            assert (p+(2 if j==LAST else 1)*q)*z.denominator**n < z.numerator**n
        if j<LAST:
            p,q = (p+q)**2,p*q
    print("geometric products passed through",LAST,"and all deeper levels")

# Iterate intervals of ell directly. On [0,2F/5] its lesser child
# increases and its greater child decreases. Units of 10^-20.
D = 10**20
f = F.numerator*(D//F.denominator)
top = 2*f//5
assert Q(f,D)==F and 5*top==2*f and top*128//D==207

def weight_step(i):
    assert 0<=i<=top
    radicand = (2*f-5*i)*(2*f+3*i)
    r = isqrt(radicand)
    assert r*r<=radicand<(r+1)**2
    a = 2*f+9*i
    b = 10*f+24*i
    low = max(0,f*(a-r-1)//b),min(top,ceil(f*(a-r),b))
    high = max(0,f*(a+r)//b),min(top,ceil(f*(a+r+1),b))
    return low,high

def refine(intervals):
    for a,b in intervals:
        l1,h1 = weight_step(a)
        l2,h2 = weight_step(b)
        yield l1[0],l2[1]
        yield h2[0],h1[1]

def averages(boxes,d):
    count = len(boxes)
    assert count==1<<d
    lo = hi = tiny = cuts = 0
    for a,b in boxes:
        assert 0<=a<=b<=top
        left,right = 128*a//D,128*b//D
        bins = rows[left:right+1]
        lo += a
        hi += b
        tiny += min(x[2] for x in bins)
        cuts += min(x[1] for x in bins)
    lower,upper = Q(lo,count*D),Q(hi,count*D)
    factor = scale(d)
    b_max = factor*upper
    cost = factor*(F-lower/2)
    J = factor*(F-5*upper/2)
    t = factor*Q(tiny,count*10**5)
    gap = factor*(Q(cuts,count*10**5)+lower/4-F/2)
    assert b_max <= Q(1082,1000) and cost<=Q(353,100)
    assert J>=Q(13,10) and t>=Q(13,10) and gap>Q(1,1000)
    return b_max,cost,J,t,gap

def weight_means():
    exact = [(2*f//7,ceil(2*f,7))]
    free = [(0,top)]
    levels = []
    for d in range(1,LAST+1):
        free = list(refine(free))
        if d<LAST:
            exact = list(refine(exact))
        if d>=3:
            levels.append(averages(exact if d<LAST else free,d))
    bounds = []
    for j,col in enumerate(zip(*levels)):
        if j<2:
            bounds.append(ceil(max(col)*10**9,1))
        else:
            bounds.append(min(col)*10**9//1)
    print("all depth bounds in billionths, b and C up, J(u), t, gap down",*bounds)

# For 1<=a/b<=2 use log(a/b) = sum_j (1-b/a)^j / j.
# The tail after j=52 is at most (1-b/a)^52/53.
S = 1<<60

def unit(a,b):
    assert 0<b<=a<=2*b
    t = a-b
    lo = hi = 0
    p = q = S
    for j in range(1,53):
        p = p*t//a
        q = ceil(q*t,a)
        lo += p//j
        hi += ceil(q,j)
    return lo,hi+ceil(q,53)

L2,U2 = unit(2,1)

@lru_cache(maxsize=65536)
def logup(a,b):
    assert a>0 and b>0
    offset = 0
    while a<b:
        a *= 2
        offset -= L2
    while a>2*b:
        b *= 2
        offset += U2
    return offset+unit(a,b)[1]

# Power coefficients of T_j(t), t = 2x-1. No Bernstein conversion.
def chebyshev():
    last = [1]+[0]*32
    current = [0,1]+[0]*31
    for _ in range(32):
        yield tuple(current)
        last,current = current,[-last[0]]+[2*current[j-1]-last[j] for j in range(1,33)]

cheb = list(chebyshev())
Pden = lcm(*range(1,33))*10**10

def polynomial(gamma):
    v = [0]*33
    for k,(a,T) in enumerate(zip(gamma,cheb),1):
        m = 195*(Pden//(k*10**10))
        v[0] -= m*a*a
        for j in range(k+1):
            v[j] += 200000*m*a*T[j]
    return tuple(v)

# Exact coefficients after centered substitutions v -> (v +/- 1)/2,
# including a multiplier 2^32 on both children's coefficients.
shifts = [[comb(j,k) << (32-j) for j in range(k,33)] for k in range(33)]
def halves(p):
    if len(p)==2:
        return p,p
    left,right = [],[]
    for k,c in enumerate(shifts):
        even = sum(v*b for v,b in zip(p[k::2],c[::2]))
        odd = sum(v*b for v,b in zip(p[k+1::2],c[1::2]))
        left.append(even-odd)
        right.append(even+odd)
    return tuple(left),tuple(right)

# Work directly with log|z-p| and log((9/4+z)/3).
# For a dyadic x-box [i/n,(i+1)/n], each log argument has a convex
# majorant in z. Tangency of log gives a concave minorant of each
# negative log. Interpolate its directed endpoint bounds in z.
D0 = 10**10
A0 = 9*D0//4
F0 = 2029*D0//500
assert Q(F0,D0)==F and D0%256==0

def local_data(row,energy):
    j,cut,tiny,*gamma = row
    grid = D0//128
    l = j*grid
    r = l+grid
    W = (45,36,10,195) if energy else (78,75,30,0)
    intervals = ((0,0,1),(l,r,1),(F0-5*r//2,F0-5*l//2,1),(-A0,-A0,3))
    logs = [(w,*t) for w,t in zip(W,intervals) if w]
    bound = ceil(S*(cut if energy else tiny),1000)
    return bound,logs

def linear(i,n,bound,logs):
    left = S*225*(n-i)//i-bound
    right = S*225*(n-i-1)//(i+1)-bound
    mid = 2*i+1
    for w,a,b,div in logs:
        def num(k,m):
            u = A0*(m-k)
            return max(abs(u-k*a),abs(u-k*b))
        z = num(mid,2*n)
        charge = w*(S-logup(z,mid*D0*div))
        left += charge-ceil(S*w*num(i,n)*mid,z*i)
        right += charge-ceil(S*w*num(i+1,n)*mid,z*(i+1))
    # In v in [-1,1], x=(2i+1+v)/(2n), the left interpolation
    # weight in z is i(1-v)/(2i+1+v). It is convex in v.
    if left<=right:
        return left+right,right-left,2
    slope = left-right
    return right*mid**2+slope*i*mid,-2*i*(i+1)*slope,mid**2

def gap(i,n,poly,den,bound,logs):
    c,d,b = linear(i,n,bound,logs)
    b *= S
    numerator = (c*den+b*poly[0]-abs(d*den+b*poly[1])
                 -b*sum(map(abs,poly[2:])))
    return numerator*10**12//(100*b*den)

def verify(row,energy):
    bound,logs = local_data(row,energy)
    p,den = (polynomial(row[3:]),Pden) if energy else ((0,0),1)
    todo = [(0,1,p,den)]
    leaves = depth = area = 0
    minimum = 10**100
    while todo:
        i,n,p,den = todo.pop()
        if i==0:
            # n >= 32 implies z >= 69.75. The separate analytic
            # tail for z>=64 has excess greater than 1.
            margin = 10**12 if n>=32 else 0
        else:
            margin = gap(i,n,p,den,bound,logs)
        if margin>0:
            leaves += 1
            area += (1<<40)//n
            depth = max(depth,n.bit_length()-1)
            minimum = min(minimum,margin)
        else:
            assert n<1<<40,(row[0],i,n,energy)
            a,b = halves(p)
            if energy:
                den <<= 32
            todo.append((2*i,2*n,a,den))
            todo.append((2*i+1,2*n,b,den))
    assert area==1<<40
    return leaves,depth,minimum

if __name__=="__main__":
    geometric_means()
    weight_means()
    assert sum(Q(1,k) for k in range(1,33))<5
    assert 100*64-200-286*5-3*195*5>100
    assert Q(5,2)**5>69
    for energy in (False,True):
        summary = [verify(row,energy) for row in rows]
        print("energy",energy,"leaves",sum(v[0] for v in summary),
              "depth",max(v[1] for v in summary),
              "excess times 10^12 at least",min(v[2] for v in summary))
