"""Extra rational checks for translated balls. Complements energy_certificate.py.
No floating point or randomness. Run with CPython >=3.9, assertions enabled."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, factorial
from energy_certificate import data, D, F, loghi, R

if not __debug__:
    raise RuntimeError('Assertions required')

@lru_cache(None)
def upper_log(t):
    return loghi(t,D)

def lower(j):
    # ell in [l/D,r/D], p=4.058-2.5*ell in [p0/D,p1/D].
    l=j*(D//128)
    r=l+D//128
    p0=F-5*r//2
    p1=F-5*l//2
    # Tail z>=16 is above 5 by z - 3.07 log(2z).
    assert 1100*R>307*loghi(32,1)
    ans=500*R
    for z in range(0,16*D,D//64):
        h=z+D//64
        e=max(abs(z-r),abs(h-l))
        f=max(abs(z-p1),abs(h-p0))
        d0=max(0,z-r,l-h)**2
        d1=e**2
        a=min(z*p0,h*p0)
        b=max(z*p1,h*p1)
        det=max(abs(d0-b),abs(d1-a))
        v=100*z*R//D-58*upper_log(h)-20*upper_log(e)-29*upper_log(f)
        v-=100*loghi(det,D*D)
        ans=min(ans,v)
    return Q(ans,100*R)

def log_difference():
    a=Q(153,100)
    v=Q(17,20)
    assert v*a*a<2
    # (1 + x P(x)^2 / (a P(-a)^2)) / (a+x), P=x^2-6x+6
    coeff=[Q(1)]+[Q(i)/(a*(a*a+6*a+6)**2) for i in [36,-72,48,-12,1]]
    for k in reversed(range(5)):
        coeff[k]-=a*coeff[k+1]
    assert coeff[0]==0
    tail=2*sum(factorial(k)*z for k,z in enumerate(coeff[1:]))
    assert tail==Q(2*11990900,26806977)
    f0=2*v-3*v*v
    fa=2*v*(1+a)-v*v*(a**3+3*a*a+6*a+6)/2
    assert tail>fa
    assert f0+(tail-fa)/sum(a**k/factorial(k) for k in range(12))<Q(812,1000)
    assert 812*R < -1000*loghi(353,799)
    print('Logarithmic difference bound passed')

def check():
    log_difference()
    m=[lower(j) for j in range(len(data))]
    base=1<<50
    def children(intervals):
        out=[]
        for l,r in intervals:
            a=(base+isqrt(l*base**2//(4*base-3*l)))//2
            b=min(base,(base+isqrt(r*base**2//(4*base-3*r))+2)//2)
            out.extend([(a,b),(base-b,base-a)])
        return out
    def lam(t):return Q(2029*(base-t),250*(5*base-3*t))
    def verify(intervals,d):
        scale={1:Q(95,100),2:Q(98,100),3:Q(999,1000)}.get(d,Q(1))
        lb=ub=val=small=obs=Q()
        for l,r in intervals:
            assert 0<=l<=r<=base
            w0=lam(r)
            w1=lam(l)
            assert scale*(Q(2029,500)-w1/2)>=Q(316,100)
            lb+=Q(int(w0*base),base)
            ub+=Q(int(w1*base)+1,base)
            i=int(128*w0)
            j=int(128*w1)
            assert 0<=i<=j<=207
            obs+=min(m[i:j+1])
            val+=Q(min(x[1] for x in data[i:j+1]),10**5)
            small+=Q(min(x[2] for x in data[i:j+1]),10**5)
        n=len(intervals)
        F0=Q(2029,500)
        b=scale*ub/n
        C=scale*(F0-lb/(2*n))
        bound=scale*(F0-5*ub/(2*n))
        assert b<=Q(1082,1000) and C<=Q(353,100)
        if d==1:
            assert b<Q(1046,1000) and C<Q(334,100)
            assert bound>Q(123,100) and scale*small/n>Q(123,100)
        else:
            assert bound>=Q(13,10) and scale*small/n>=Q(13,10)
        assert scale*((val+lb/4)/n-F0/2)>Q(1,1000)
        # S+J(w) >= 3 + scale*obs/n - 2*(1-scale)*log(2).
        gap=3+scale*obs/n-2*(1-scale)*Q(7,10)-C
        assert gap>Q(1,10)
        print('depth',d,'M lower (millionths)',int(obs*10**6/n),
              'gap lower (millionths)',int(gap*10**6),flush=True)
    # Geometric mean checks at d=1,2. The other cases use energy_certificate.
    c=Q(5,2)
    c1=c+2+1/c
    c2=c1+2+1/c1
    assert (Q(95,100)*Q(2029,500))**2>c*(c1+1)
    assert (Q(98,100)*Q(2029,500))**4>c*c*c1*(c2+1)
    H=[(base//2,base//2)]
    V=[(0,base)]
    for d in range(1,15):
        H=children(H)
        V=children(V)
        if d<14:verify(H,d)
    verify(V,'>=14')
if __name__=='__main__':check()
