"""Exact certificate for all levels d >= 3 of the weighted dyadic descent.
Run with python3 -B computations/energy_certificate.py, assertions enabled.
Uses integer and rational arithmetic only. The input is energy_cuts.txt.
"""
from math import isqrt, comb, lcm
from fractions import Fraction as Q
from pathlib import Path
from pair_certificate import loghi, R

if not __debug__:
    raise RuntimeError("Assertions are required")

data = [list(map(int,line.split())) for line in
        Path(__file__).with_name('energy_cuts.txt').read_text().splitlines()]
assert len(data)==208
assert all(j==row[0] and len(row)==35 and max(map(abs,row[3:]))<=100000
           for j,row in enumerate(data))
M=32
D=32000
A=D*9//4
F=2029*D//500
assert (A*4,F*500,D%256)==(9*D,2029*D,0)

# Degree M Bernstein coefficients of 100 times the Chebyshev part,
# rounded down to units of 1/R.
def poly(c):
    den=lcm(*range(1,M+1))*10**10
    P=[0]*(M+1)
    for j,h in enumerate(c,1):
        a=195*2*h*(den//(100000*j))
        b=195*h*h*(den//(10**10*j))
        for k in range(M+1):
            t=sum((-1)**(j-r)*comb(2*j,2*r)*comb(M-j,k-r)
                  for r in range(max(0,k-M+j),min(k,j)+1))
            P[k]+=a*t-b*comb(M,k)
    return [x*R//(den*comb(M,k)) for k,x in enumerate(P)]

def split(c):
    l=[c[0]]
    r=[c[-1]]
    while len(c)>1:
        c=[(x+y)//2 for x,y in zip(c,c[1:])]
        l.append(c[0])
        r.append(c[-1])
    return l,r[::-1]

def verify(row,energy):
    j,cut,tiny,*c=row
    if energy:
        al=195
        q=(45,36,10)
        start=poly(c)
        bound=cut
    else:
        al=0
        q=(78,75,30)
        start=[0,0]
        bound=tiny
    l=j*(D//128)
    r=l+(D//128)
    pts=((0,0),(l,r),(F-5*r//2,F-5*l//2))
    B=sum(q)+al
    assert B<450
    def check(i,n,p):
        # x in [i/n,(i+1)/n]. Midpoint m=(2i+1)/(2n).
        # Tangent to 100 * (9/4) * (1/x-1) + B log(x).
        a=2*i+1
        s=2*n
        ct=225*R*(s-a)//a-B*loghi(s,a)-al*loghi(3,4)
        ct-= (100*R*bound+99999)//100000
        slope=R*(B*a-225*s)
        low=ct+((-slope)//(a*a))
        high=ct+slope//(a*a)
        if i==0 and n>=2:
            low=high=225*R*(n-1)-B*loghi(n,1)-al*loghi(3,4)-(100*R*bound+99999)//100000
        for w,(u,v) in zip(q,pts):
            def f(k):
                return max(abs(A*(n-k)-u*k),abs(A*(n-k)-v*k))
            g0,g1=f(i),f(i+1)
            h=g0+g1
            # Chord upper bound for the convex absolute argument,
            # tangent lower bound for minus log at its mean.
            z=-w*loghi(h,2*D*n)
            low+=z+w*R*(g1-g0)//h
            high+=z+w*R*(g0-g1)//h
        m=len(p)-1
        return all(m*b+(m-k)*low+k*high>0 for k,b in enumerate(p))
    stack=[(0,1,start)]
    total=depth=0
    while stack:
        i,n,coeff=stack.pop()
        if check(i,n,coeff):
            depth=max(depth,n.bit_length()-1)
            total+=1
        else:
            if n>=1<<45:
                raise ArithmeticError(j,energy,i,n)
            a,b=split(coeff)
            stack.append((2*i,2*n,a))
            stack.append((2*i+1,2*n,b))
    return total,depth

def weight_check():
    # Uniform upper bound F_d(5/2) by 14 substitutions or the base case.
    a=Q(5,2)
    # Avoid enormous rational powers. Upper bounds for log F_d(5/2).
    cum=0
    N=14
    goal=-(2**N)*loghi(500,2029)
    for j in range(N+1):
        b=a+(1 if j<N else 2)
        assert cum+(2**(N-j))*loghi(b.numerator,b.denominator)<goal
        if j==3:
            assert cum+(2**(N-j))*loghi(b.numerator,b.denominator) < -(2**N)*loghi(500000,999*2029)
        if j<N:
            cum+=(2**(N-j-1))*loghi(a.numerator,a.denominator)
            a=a+2+1/a
    print('Geometric mean upper bound passed')

def average_check():
    # t=s/(1+s), where s is an image of u^2. Intervals scaled by H.
    H=1<<50
    def children(cylinders):
        out=[]
        for l,r in cylinders:
            minroot=isqrt(H*H*l//(4*H-3*l))
            maxroot=min(H,isqrt(H*H*r//(4*H-3*r))+1)
            a=(H+minroot)//2
            b=(H+maxroot+1)//2
            out.extend(((a,b),(H-b,H-a)))
        return out
    def weight(p):
        return Q(2029*(H-p),250*(5*H-3*p))
    def verify_avg(cylinders,d):
        lb=ub=val=tiny=Q()
        for l,r in cylinders:
            assert 0<=l<=r<=H
            w0=weight(r)
            w1=weight(l)
            lb+=Q(int(w0*H),H)
            ub+=Q(int(w1*H)+1,H)
            rows=data[int(w0*128):int(w1*128)+1]
            val+=Q(min(v[1] for v in rows),100000)
            tiny+=Q(min(v[2] for v in rows),100000)
        m=len(cylinders)
        scale=Q(999,1000) if d==3 else Q(1)
        assert scale*ub/m<=Q(1082,1000)
        assert scale*(Q(2029,500)-lb/(2*m))<=Q(353,100)
        assert scale*(Q(2029,500)-5*ub/(2*m))>=Q(13,10)
        assert scale*tiny/m>=Q(13,10)
        gap=scale*((val+lb/4)/m-Q(2029,1000))
        print('level',d,'scaled b upper (millionths)',int(scale*ub*10**6/m)+1,
              'gap lower (millionths)',int(gap*10**6),flush=True)
        assert gap>Q(1,1000)
    points=[(H//2,H//2)]
    cylinders=[(0,H)]
    for j in range(1,15):
        points=children(points)
        cylinders=children(cylinders)
        if 3<=j<14:verify_avg(points,j)
    verify_avg(cylinders,'>=14')

if __name__=='__main__':
    weight_check()
    average_check()
    for energy in (False,True):
        stats=[verify(row,energy) for row in data]
        print('energy',energy,'total leaves',sum(j for j,k in stats),
              'max depth',max(k for j,k in stats))
