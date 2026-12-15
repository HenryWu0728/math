"""Extra rational checks for quadratic-dyadic.tex, Appendix B, Python 3.9+."""
from itertools import product
from fractions import Fraction as Q
from split_sqrt2 import energy, lower, support, target, floor1000

if not __debug__:
    raise RuntimeError("Enable assertions")

D = [(a,b) for a,b in product(range(16),range(0,16,2)) if (a%4,b%4) != (0,0)]
Z = {support(0,d,True) for d in D}
for shift in (1,-1):
    L = {support(shift,d,True) for d in D}
    Z = {x & y for x,y in product(Z,L)}
assert min(map(energy,Z)) == Q(66,23)
assert min(map(lower,Z)) > 12
assert all(energy(support(h,target(1),True)) == 3 for h in (0,1))
assert lower(support(0,target(1),True)) > 13
print("Triple energy 66/23, cost in thousandths",floor1000(min(map(lower,Z))))
print("No-correction energy 3, cost in thousandths",floor1000(lower(support(0,target(1),True))))
