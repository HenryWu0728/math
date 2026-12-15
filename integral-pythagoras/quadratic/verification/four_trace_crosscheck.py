from ast import parse, Assign, literal_eval
from fractions import Fraction as Q
from pathlib import Path
from math import factorial
from itertools import product

tree = parse(Path("computations/four_trace.py").read_text())
literals = {s.targets[0].id:literal_eval(s.value) for s in tree.body
            if isinstance(s, Assign) and getattr(s.targets[0],"id",None) in ("data","nodes")}
data, nodes = literals["data"], literals["nodes"]
assert all(w>0 for w,f in data) and data[0][1]==(1,0)
assert sum(len(f)-1 for w,f in data)==len(nodes)==24
assert all(a<b for a,b in zip([0]+nodes,nodes+[6*10**8]))
prev = None
for n in nodes+[6*10**8]:
    x = Q(n,10**8)
    p, u, slope = Q(1), Q(1), Q(1)
    for w,f in data:
        a = f[::-1]
        y = sum(c*x**i for i,c in enumerate(a))
        d = sum(i*a[i]*x**(i-1) for i in range(1,len(a)))
        assert y
        p *= y
        u *= abs(y)**w
        slope -= Q(w,1000)*d/y
    if n==6*10**8:
        assert slope>0
        continue
    assert prev is None or p*prev<0
    prev = p
    z = Q(1000,1024)*(x-Q(1762,1000))
    lower = sum(z**j/factorial(j) for j in range(20))
    assert lower>0 and lower**1024>u and abs(slope)<Q(1,1000)
print("All 24 nodes and terminal derivative passed")
# Enumerate all lifts using the basis 1,theta where theta^2=-1-theta.
lifts = list(product(range(4),repeat=2))
def label(x):
    return x[0]%2+2*(x[1]%2)
def square(x):
    a,b=x
    return ((a*a-b*b)%4,(2*a*b-b*b)%4)
def key(values):
    a,b=zip(*(square(x) for x in values))
    return sum(a)%4,sum(b)%4
def find(target):
    return {tuple(map(label,v)) for v in product(lifts,repeat=3) if key(v)==target}
one = (1,0)
omega = (0,1)
for t in [omega,(1,1)]:
    assert {tuple(sorted(s)) for s in find(key([t,one,one,one]))}=={(2,2,3) if t==omega else (2,3,3)}
rows = [find(key([t,one,one,omega])) for t in [(0,0),one,omega,(1,1)]]
print("Unordered types", [{tuple(sorted(s)) for s in row} for row in rows])
for i,j in [(0,2),(1,3)]:
    counts = []
    for s,t in product(rows[i],rows[j]):
        differences = [a^b for a,b in zip(s,t)]
        assert 0 not in differences and 2 in differences
        counts.append(differences.count(2))
    print("Row pair",i,j,"possible numbers of omega differences",sorted(set(counts)))
