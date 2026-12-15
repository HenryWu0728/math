"""Independent exact arithmetic for the weighted golden tables.
Run python3 -B verification/log_lifting_crosscheck.py, assertions required.
No floating point, no randomization, no import of the author's checkers.
"""
from fractions import Fraction as Q
from math import isqrt, factorial, prod
from itertools import product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions")

M=1<<43
L=10**12
root=isqrt(5*M*M)
assert root**2<5*M*M<(root+1)**2
lam=Q(3591,5000)


def logunit(n,d):
    # 1<=n/d<=2. Sum -log(1-z) at z=1-d/n<=1/2 with directed integer bounds.
    assert d<=n<=2*d
    z=n-d
    a=b=L
    low=high=0
    for j in range(1,28):
        a=a*z//n
        b=-((-b*z)//n)
        low+=a//j
        high+=-((-b)//j)
    # Tail from term 28 is at most 2^-27/28.
    return low,high-((-L)//(28*2**27))


LOW,HIGH=logunit(2,1)


@lru_cache(65536)
def logmax(n,d):
    assert n>0 and d>0
    k=n.bit_length()-d.bit_length()
    if k>=0:
        d <<= k
    else:
        n <<= -k
    if n<d:
        n *= 2
        k -= 1
    return logunit(n,d)[1]+k*(HIGH if k>=0 else LOW)


def constants():
    b=(lam+1/lam)/2
    assert Q(10552,10000)<b<Q(10553,10000)
    for t in (Q(root,M),Q(root+1,M)):
        a=(lam*(3+t)+(3-t)/lam)/4
        assert Q(12060,10000)<a<Q(12061,10000)
        assert Q(331662,100000)<a+2*b<Q(331663,100000)
        for s in (-1,1):
            assert Q(33165,10000)<lam**s*(7+s*t)/2<Q(33168,10000)
    gmin,gmax=Q(6633,1000),Q(66336,10000)
    v=Q(3318,1000)/gmin-Q(1,2)
    gap=1/(2*gmax**2*(Q(3,2)+v))-v
    assert gap>Q(7,1000)
    assert gmax/(1+Q(7,1000))<Q(659,100)
    assert (Q(659,100)/4)**2 < sum(Q(1,factorial(j)) for j in range(8))
    assert HIGH<Q(7,10)*L
    assert 128*lam-3-7*9*Q(7,10)>Q(23,10) and 128*lam>7
    print("Weights and costs passed, log slack in millionths at least",gap*10**6//1)


def add(x,y):
    return x[0]+y[0],x[1]+y[1]


def scale(x,t):
    return t*x[0],t*x[1]


def mul(x,y):
    # phi^2=1+phi.
    a,b=x
    c,d=y
    return a*c+b*d,a*d+b*c+b*d


def sq(x):
    return mul(x,x)


# Exact entries of the linear logarithms (h-a-b*phi), p and V(r).
# Multipliers have denominator 8*10^6. The m/2 term p appears only for w=0.
coeff=(
    (1726561,[(2,1,8*112484),(3,0,8*30137),(3,1,8*19320)],4*92813,
     [(sq((0,1)),7523729),
      (add(sq((0,1)),(4,-4)),2415729),
      (add(sq((0,1)),(4,4)),846019),
      (add(sq((0,1)),(0,-4)),647856)]),
    (2237550,[],0,[(sq((1,1)),5158157),(sq((-1,1)),5895677)])
)


def algebra():
    # Identity after substituting D=y^2+z^2-x^2. Degree <=8 in each variable.
    for x,y,z,r in product(range(9),repeat=4):
        h=x*x
        d=y*y+z*z-h
        p=y*y*z*z
        v=((r-d)**2+4*r*h-4*p)**2-16*(r-d)**2*r*h
        assert v==prod((x+a*y+b*z)**2-r for a,b in product((1,-1),repeat=2))
    for w in (0,1):
        for (i,j),m in coeff[w][3]:
            # Congruent squared signed residue and nonzero reciprocal shift.
            d=add((2-w*w,0),sq((0,1)))
            rep=sq((w,1))
            assert (i-rep[0])%4==0 and (j-rep[1])%4==0
            assert (i,j)!=d
    print("Polynomial identity, signed residues, and nonzero shifts passed")


def verify(s,w):
    balance,ts,pw,vs=coeff[w]
    assert balance<3*10**6
    assert sum(m for _,_,m in ts)+2*pw+4*sum(m for _,m in vs)<7*8*10**6
    def embed(z):
        a,b=z
        t=2*a*M+b*M+b*s*root
        r=t+b*s
        return min(t,r)//2,-((-max(t,r))//2)
    d=(3-w*w,1)
    dl,dh=embed(d)
    assert 0<dl<=dh<6*M
    terms=[(*embed((a,b)),m) for a,b,m in ts]
    vals=[]
    for r,m in vs:
        a=sq(add(r,scale(d,-1)))
        b=scale(r,4)
        e=scale(mul(a,b),4)
        assert max(map(abs,embed(r)))<=21*M
        vals.append((*embed(a),*embed(b),*embed(e),m))
    # Integer endpoints h and Y, measured in units 1/M. 4p=Y(h+D)^2.
    # For each V, 256V=(a+bh-4p)^2-eh with fixed golden integers a,b,e.
    # The numerator before squaring is measured in units 1/M^3.
    lcost=lam**s
    numerator=lcost.numerator*L*8*10**6
    denominator=lcost.denominator*M
    target=(s*balance-2300000)*8*L
    m2=M*M
    m4=m2*m2
    m6=m4*m2
    def pass_box(l,h,p,q):
        low4=p*(l+dl)**2
        high4=q*(h+dh)**2
        cost=target+l*numerator//denominator
        if pw:
            cost-=pw*logmax(high4,4*M**3)
        for a,b,c in terms:
            cost-=c*logmax(max(h-a,b-l),M)
        for a,b,c,d,e,f,m in vals:
            low=a*m2+c*(l if c>=0 else h)*M-high4
            high=b*m2+d*(h if d>=0 else l)*M-low4
            minimum=max(0,low,-high)**2-f*(h if f>=0 else l)*m4
            maximum=max(-low,high)**2-e*(l if e>=0 else h)*m4
            assert low<=high and minimum<=maximum
            cost-=m*logmax(max(maximum,-minimum),256*m6)
        return cost
    stack=[(0,128*M,0,M,0)]
    leaves=depth=0
    margin=8*10**6*L
    while stack:
        l,h,p,q,k=stack.pop()
        val=pass_box(l,h,p,q)
        if val>0:
            leaves+=1
            depth=max(depth,k)
            margin=min(margin,val)
        elif h-l>q-p:
            assert h-l>1
            t=(l+h)//2
            stack.extend(((l,t,p,q,k+1),(t,h,p,q,k+1)))
        else:
            assert q-p>1
            t=(p+q)//2
            stack.extend(((l,h,p,t,k+1),(l,h,t,q,k+1)))
    print("sign",s,"w",w,"leaves",leaves,"depth",depth,
          "excess over 2.30 in trillionths",margin//(8*10**6),flush=True)


if __name__ == "__main__":
    constants()
    algebra()
    for sign in (1,-1):
        for w in (0,1):
            verify(sign,w)
