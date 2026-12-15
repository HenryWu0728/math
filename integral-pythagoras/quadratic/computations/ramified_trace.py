"""Rational checks for quadratic-dyadic.tex, Appendix B. No sampling."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from pair_certificate import loghi, R, L2

if not __debug__:
    raise RuntimeError("Enable assertions")

# P in descending order. The coefficients of log |P| are weights/1000.
data = [(755,(1,0)), (803,(1,-1)), (235,(1,-2)), (73,(1,-3)),
        (139,(1,-4,1)), (24,(1,-4,2)), (119,(1,-3,1))]
nodes = [1741609,3263630,4970424,6063824,16457716,
         23608744,28363513,32262734,34688419,42879389]
assert len(nodes) == sum(len(p)-1 for _,p in data)
assert nodes == sorted(nodes) and 0<nodes[0] and nodes[-1]<6*10**7
prev=0
for j,n in enumerate(nodes+[6*10**7]):
    x=Q(n,10**7)
    low,der,sgn=x,Q(1),1
    for a,p in data:
        v,d=0,0
        for b in p:
            v,d=v*x+b,d*x+v
        assert v
        sgn*=1 if v>0 else -1
        low-=Q(a,1000)*Q(loghi(abs(v.numerator),v.denominator),R)
        der-=Q(a,1000)*d/v
    if j==len(nodes):
        assert der>0
    else:
        assert prev*sgn<=0
        prev=sgn
        assert low>Q(1655,1000) and abs(der)<Q(1,10000)

lo=Q(1655,1000)-Q(6,10000)
gains=[sum(a for a,p in data if (p[-1] if t==0 else sum(p))%2==0)
       for t in (0,1)]
assert gains==[1014,1015] and Q(L2,R)>Q(693,1000)
assert lo+Q(min(gains),2000)*Q(693,1000)>Q(2005,1000)
print("Trace function > 1.6544, log gains",gains,"and final bound > 2.005")

# The labels in order denote 0, 1, sqrt(d), 1+sqrt(d) modulo 2.
for d,want in ((2,(1,2,3)),(3,(0,2,3))):
    squares=[(0,0),(1,0),(d,0),((1+d)%4,2)]
    def value(indices):
        return tuple(sum(squares[i][j] for i in indices)%4 for j in (0,1))
    goal=value([3,1,1,1])
    solutions=[q for q in combinations_with_replacement(range(4),3)
               if value(q)==goal]
    assert solutions==[want]
    print("d modulo 4 =",d,"target",goal,"only triple",want)
