"""Tangent bounds for the two trace tests in Section 3. Exact arithmetic."""
from fractions import Fraction as Q
from itertools import product
from pair_certificate import loghi, R

if not __debug__:
    raise RuntimeError("Enable assertions")

positive = [(616,(1,0)),(522,(1,-1)),(84,(1,-2)),(188,(1,-3,1)),(24,(1,-4,2)),
            (134,(1,-5,6,-1)),(13,(1,-6,9,-1)),(24,(1,-6,9,-3)),
            (40,(1,-7,13,-7,1)),(42,(1,-7,14,-8,1))]
points = [10314279,12907989,17865162,22111162,29002705,45349940,
          50568963,56891878,61757174,70915059,137416559,163588228,
          175674814,189782847,212644334,229300003,238000910,293788447,
          338351961,350797408,369443437,390744372,417673911,463808459]
signed = [(870,(1,0)),(308,(1,-1)),(67,(1,-2)),(116,(1,-3,1)),
          (117,(1,-4,3,1)),(129,(1,-6,9,-2,-1)),(36,(1,-6,10,-3,-1))]
nodes = [-25000000,-24017684,-20673352,-17906617,29005292,
         49755681,68800381,78581750,128452295,161238419,193055796,
         217346121,237001128,270783549,309313186,338347052,429717001]

def tangent(data, labels, first, end, lower):
    grid = [Q(u,10**8) for u in labels]
    degree = sum(len(f)-1 for _,f in data)
    starts_at_root = first == 0
    assert grid == sorted(set(grid)) and grid[-1] < end
    assert len(grid) == degree+1-int(starts_at_root)
    assert (first==0 and grid[0]>0 and data[0][1]==(1,0)) or grid[0]==first
    last=0
    for x in grid+[end]:
        g,der,sign=x,1,1
        for w,f in data:
            a,d=0,0
            for b in f:
                d,a=d*x+a,a*x+b
            assert a and w>0 and f[0]==1
            sign*=a
            g-=Q(w,1000)*Q(loghi(abs(a.numerator),a.denominator),R)
            der-=Q(w,1000)*d/a
        if x==end:
            assert der>0
            break
        assert last==0 or sign*last<0
        last=sign
        assert g>lower
        assert der>0 if x==first else abs(der)<Q(1,1000)
    print("Tangent lower bound",lower-(end-first)/1000)

tangent(positive,points,Q(0),6,Q(1762,1000))
tangent(signed,nodes,-Q(1,4),5,Q(151,100))
assert sum((len(p)-1)*w for w,p in signed)==2488

def irreducible(p,m):
    for d in range(1,(len(p)-1)//2+1):
        for t in product(range(m),repeat=d):
            f=(1,)+t
            r=list(p)
            for j in range(len(p)-d):
                v=r[j]
                for k,a in enumerate(f):
                    r[j+k]=(r[j+k]-v*a)%m
            assert any(r)
for _,p in positive[5:8]:
    irreducible(p,2)
for (_,p),m in zip(signed[3:],(2,2,3,2)):
    irreducible(p,m)
    assert -4*p[1] > 5*(len(p)-1)
irreducible((1,-1,-3,1,1),2)
print("Polynomial exclusions verified")

nu=Q(1019,19904)
assert Q(6019,4000)-Q(2488,1000)*2*nu == Q(5,4)
lo=-Q(loghi(1,2),R)
hi=Q(loghi(2,1),R)
assert Q(2,3)<lo<=hi<Q(7,10)
assert hi/14<nu and 104*nu<Q(11,2) and 48*nu<Q(8,3)
assert max(Q(9310,10**6),Q(28708,10**6)) < Q(1,16)
print("Full logarithmic ideal norm endpoint",nu,"verified")
