"""Integer certificate for two real inequalities. No sampling or floating point."""
from fractions import Fraction as Q
from math import comb, lcm
from collections import Counter

if not __debug__:
    raise RuntimeError("Assertions are required")

# In fixed point with unit R, upper/lower bounds for log(dx), dx >= 1, dx <= 2.
R = 1 << 44
def ceildiv(a,b):
    return -(-a//b)

def logunit(a,b):
    # 2 sum t^(2i+1)/(2i+1) for i=0,...,7, t=(a-b)/(a+b)<=1/3.
    assert b <= a <= b*2
    t0 = R*(a-b)//(a+b)
    t1 = t0+1
    v0, v1 = t0, t1
    f0, f1 = 0, 0
    for k in range(1,17,2):
        f0 += 2*v0//k
        f1 += ceildiv(2*v1,k)
        v0 = v0*t0*t0//(R*R)
        v1 = ceildiv(v1*t1*t1,R*R)
    tail = ceildiv(18*R,8*17*3**17)
    return f0, f1+tail

L2, U2 = logunit(2,1)
def loghi(a,b):
    # For positive integer numerator and denominator.
    assert a>0 and b>0
    j = a.bit_length()-b.bit_length()
    if j>=0: b <<= j
    else: a <<= -j
    if a<b:
        j -= 1
        a <<= 1
    return j*(U2 if j>=0 else L2) + logunit(a,b)[1]

class Poly:
    """Bivariate polynomials in normalized coordinates, used only at setup."""
    def __init__(self,d):
        self.d=d if isinstance(d,dict) else {(0,0):Q(d)}
    def __add__(self,x):
        d=self.d.copy()
        if not isinstance(x,Poly): x=Poly(x)
        for key,v in x.d.items():d[key]=d.get(key,0)+v
        return Poly(d)
    __radd__=__add__
    def __mul__(self,x):
        d={}
        if not isinstance(x,Poly): x=Poly(x)
        for (i,j),v in self.d.items():
            for (a,b),w in x.d.items():
                key=(i+a,j+b)
                d[key]=d.get(key,0)+v*w
        return Poly(d)
    __rmul__=__mul__
    def __neg__(self): return self*(-1)
    def __sub__(self,x): return self+(-x)
    def __rsub__(self,x): return -self+x
    def __pow__(self,k):
        if k==0: return Poly(1)
        return self*(self**(k-1))
    def bernstein(self,n,m):
        assert all(i<=n and j<=m or not x for (i,j),x in self.d.items())
        return [sum((x*Q(comb(s,i)*comb(t,j),comb(n,i)*comb(m,j))
             for (i,j),x in self.d.items() if i<=s and j<=t),Q(0))
             for s in range(n+1) for t in range(m+1)]

X=Poly({(1,0):Q(1)})
Y=Poly({(0,1):Q(1)})
def pair():
    h=64*X
    A=h+3
    p=Q(1,4)*Y*A**2
    # Product of a polynomial in y^2 and the same polynomial in z^2,
    # where y^2,z^2 have elementary symmetric polynomials A,p.
    L=2*(A**2-p)-17*A+39
    C=-2*A*p+17*p-16
    def V(c):
        return Q(1,16)*(((1-2*c)**2+p-h*(1+4*c))**2-4*(1-2*c)**2*p)
    P=[h-1,h-2,h**2-7*h+11,
       p-4*A+16, p**2-4*h*p+2*A**2-8*A+4,
       L**2*p+L*C*A+C**2, V(0),V(1)]
    # weights with common denominator 4,000,000
    weights=[4*9788,4*93081,4*1236,2*77102,2*43680,2*4505,5264578,427081]
    assert sum(w*d for w,d in zip(weights,[1,1,2,2,4,6,4,4]))<6*4000000
    assert all((2*i**3-17*i**2+39*i-16)%3 for i in range(3))
    return h,P,weights,4000000,6,3

def split_line(v):
    # Return the two vectors of Bernstein coefficients at the midpoint.
    # All returned values are multiplied by 2^degree.
    a=[]; b=[]
    while v:
        a.append(v[0] << (len(v)-1))
        b.append(v[-1] << (len(v)-1))
        v=[v[i]+v[i+1] for i in range(len(v)-1)]
    return a,b[::-1]

def split(mat,n,m,axis):
    a=[]; b=[]
    for arr in mat:
        u,v=[],[]
        if axis==1:
            for k in range(0,len(arr),m+1):
                s,t=split_line(arr[k:k+m+1])
                u.extend(s); v.extend(t)
        else:
            for k in range(m+1):
                s,t=split_line(arr[k::m+1])
                u.append(s); v.append(t)
            u=[x for row in zip(*u) for x in row]
            v=[x for row in zip(*v) for x in row]
        a.append(u); b.append(v)
    return a,b

def validate(cfg,label):
    target,P,weights,scale,n,m=cfg
    f=[g.bernstein(n,m) for g in [target]+P]
    den=lcm(*(u.denominator for row in f for u in row))
    mat=[[int(z*den) for z in row] for row in f]
    # Common Bernstein basis on the whole local box, degrees (n,m).
    mid=[comb(n,i)*comb(m,j) for i in range(n+1) for j in range(m+1)]
    N=n+m
    def cert(mat,den):
        a=mat[0]
        ps=mat[1:]
        # First try individual box maxima in the log terms.
        maxvals=[max(map(abs,p)) for p in ps]
        if min(maxvals)==0: raise ArithmeticError("Unexpected zero polynomial")
        lhs=(min(a)-3*den)*R*scale
        rhs=sum(w*loghi(u,den) for w,u in zip(weights,maxvals))*den
        if lhs>rhs:return 1
        # For each log|p| use log c-1+|p|/c, c chosen from its absolute
        # Bernstein coefficients. Combine all affine bounds before testing.
        total=[(v-3*den)*scale*R//den for v in a]
        base=0
        for w,p in zip(weights,ps):
            A=[abs(v) for v in p]
            z=sum(k*v for k,v in zip(mid,A))
            base+=w*(loghi(z,den<<N)-R)
            factor=(w*R)<<N
            total=[u-ceildiv(factor*v,z) for u,v in zip(total,A)]
        if min(total)>base:return 2
        return 0
    q=[(mat,den,0)]
    passed=Counter()
    maxdepth=0
    while q:
        mat,d,depth=q.pop()
        t=cert(mat,d)
        if t:
            passed[t]+=1
            maxdepth=max(maxdepth,depth)
            continue
        if depth>=80:
            raise ArithmeticError("Uncertified box",Q(min(mat[0]),d),Q(max(mat[0]),d))
        axis=0 if m==0 or depth<3 else (depth-3)%2
        dd=d<<(m if axis else n)
        for child in split(mat,n,m,axis):q.append((child,dd,depth+1))
    print(label,"certified leaves",sum(passed.values()),"max depth",maxdepth,
          "direct",passed[1],"tangent",passed[2],flush=True)

if __name__=='__main__':
    # Check x^2 - sum_j w_j log|x+j| > 3 on [-8,0] union [4,8].
    for t,label in [(-8*X,"left"),(4+4*X,"right")]:
        validate((t**2,[t+j for j in range(4)],[278,338,159,19],100,2,0),label)
    validate(pair(),"unsigned pair")
