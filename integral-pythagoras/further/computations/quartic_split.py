"""Exact interval proof for the quartic tests in Section 3. CPython >=3.9."""
from fractions import Fraction as Q
from pair_certificate import loghi, R
from itertools import combinations_with_replacement
import residue_flow as F

if not __debug__:
    raise RuntimeError("Enable assertions")

def poly(x):
    return x**4-x**3-3*x*x+x+1

def bounds(x):
    return max(abs(x[0]),abs(x[1]))

def add(x,y):
    return x[0]+y[0],x[1]+y[1]

def sub(x,y):
    return x[0]-y[1],x[1]-y[0]

def mul(x,y):
    t=[i*j for i in x for j in y]
    return min(t),max(t)

def C(n):
    return Q(n),Q(n)

def interval(v0):
    v=Q(v0,10**7),Q(v0+1,10**7)
    assert poly(v[0])*poly(v[1])<0 and v[0]*v[1]>0
    u=sub(C(1),sub(v,(1/v[1],1/v[0])))
    t=mul(u,v)
    d=mul(u,u)
    q=add(add(mul(t,t),d),C(2))
    return u,d,t,q

def logs(z):
    h=bounds(z)
    return loghi(h.numerator,h.denominator)

def aux(u,d,t,q,n=4096):
    # r is a coefficient in thousandths. Auxiliary multipliers, also in thousandths.
    roots=[C(0), C(1), mul(t,t), d, mul(add(C(1),t),add(C(1),t))]
    qs=[(C(3),C(1)),(add(C(3),u),C(1)),(add(C(3),u),d),
        (add(C(3),add(u,u)),d)]
    for i in range(n):
        x=mul(q,(Q(i,n),Q(i+1,n)))
        values=[sub(x,p) for p in roots]
        values += [add(mul(x,sub(x,p)),a) for p,a in qs]
        penalty=sum(w*logs(z) for w,z in zip([118,109,20,84,20,10,16,19,9],values))
        yield Q(i,n), Q(penalty,R)

def proof():
    v0=[20952939,-13556743,7376403,-4772600]
    weights=[1232,1230,788,750]
    assert sum(weights)==4000
    certain=[Q() for i in range(3)]
    total=Q()
    for root,r in zip(v0,weights):
        u,d,t,q=interval(root)
        one_t=add(C(1),t)
        h=sub(C(1),u)
        for j,y in enumerate((t,one_t,h)):
            certain[j]+=r*mul(y,y)[0]/q[1]
        val=min(r*s-cost for s,cost in aux(u,d,t,q))
        print("v*10^7 in", (root,root+1), "lower bound in millionths", val*1000//1)
        total+=val
    for value in certain+[total]:
        assert 3*value>4000
    print("Lower bounds in millionths for t, 1+t, 1-u and nonexceptional roots",
          [a*250//1 for a in certain+[total]])
    F.init(4)
    assert F.mul(8,8)^F.mul(7,8)^1==0 and F.mul(6,8)==5
    assert F.mul(15,15)^F.mul(7,15)^1==0
    assert list(F.triple(5,6))==[(3,8,8),(5,10,12),(7,11,15)]
    print("All three possible unordered residue triples checked")

if __name__=="__main__":
    proof()
