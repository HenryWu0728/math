"""Exact trace bound and residue verification for quadratic-dyadic.tex, Appendix B."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations
from math import prod
from pair_certificate import loghi, R
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

data = [(616,(1,0)),(522,(1,-1)),(84,(1,-2)),(188,(1,-3,1)),(24,(1,-4,2)),
        (134,(1,-5,6,-1)),(13,(1,-6,9,-1)),(24,(1,-6,9,-3)),
        (40,(1,-7,13,-7,1)),(42,(1,-7,14,-8,1))]
nodes = [10314279, 12907989, 17865162, 22111162, 29002705, 45349940,
         50568963, 56891878, 61757174, 70915059, 137416559, 163588228,
         175674814, 189782847, 212644334, 229300003, 238000910, 293788447,
         338351961, 350797408, 369443437, 390744372, 417673911, 463808459]
assert sum(len(p)-1 for w,p in data)==len(nodes)
assert nodes==sorted(nodes) and 0<nodes[0] and nodes[-1]<6*10**8
prev=0
for n in nodes+[6*10**8]:
    x=Q(n,10**8)
    g,der,sign=x,1,1
    for w,p in data:
        v,d=0,0
        for a in p:
            v,d=v*x+a,d*x+v
        assert v
        sign*=v
        g-=Q(w,1000)*Q(loghi(abs(v.numerator),v.denominator),R)
        der-=Q(w,1000)*d/v
    if n in nodes:
        assert prev==0 or sign*prev<0
        prev=sign
        assert g>Q(1762,1000) and abs(der)<Q(1,1000)
    else:
        assert der>0
assert Q(1762,1000)-Q(6,1000)>Q(7,4)
print('All 24 trace nodes, derivatives and sign changes verified.')
# F4=F2[w]/(w^2+w+1). Labels 0,1,2,3=0,1,w,1+w with xor addition.
def mul(a,b):
    s,t=a&1,a>>1
    u,v=b&1,b>>1
    return ((s*u+t*v)%2)+2*((t*u+s*v+t*v)%2)
for weight,f in data[5:]:
    for x in range(4):
        y=0
        for a in f:
            y=mul(y,x)^(a%2)
        assert y
# The mod-4 coordinates use the basis 1,Teich(w)^2.
roots=[(0,0),(1,0),(0,1),(-1,-1)]
def val(jj):
    return tuple(sum(roots[i][k] for i in jj)%4 for k in range(2))
classes={}
for tri in combinations_with_replacement(range(4),3):
    classes.setdefault(val(tri),[]).append(tri)
for a in [2,3]:
    for tri in classes[val([a,1,1,1])]:
        assert all(j>1 for j in tri)
table=[(1,1,2),(2,2,3),(0,3,3),(0,0,1)]
for a in range(4):
    assert classes[val([a,1,1,2])]==[table[a]]
    for other in permutations(table[a^2]):
        differences=[u^v for u,v in zip(table[a],other)]
        assert 0 not in differences and 2 in differences
print('Five root exclusions and all F4 residue tests passed.')
