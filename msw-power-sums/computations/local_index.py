"""Check local coordinate-point algebras by rational row reduction.

Python >=3.9, no external packages. This calculation is supplementary.
We set (c_a,c_b,c_c)=(2,3,5). The coefficients 2 and 3 are independent
under multiplication, so the two initial forms have no common factor.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd


def check(a,b,c):
    # Keep all terms strictly below the total-degree cutoff. The first
    # omitted binomial block has degree 2c, already above this cutoff.
    cutoff=a+b+1
    assert cutoff<=2*c
    pivots={}

    # A monomial z^i t^j gets key (i+j,j). The smallest key is the pivot.
    def reduce_row(row):
        while row:
            key=min(row)
            if key not in pivots:
                break
            factor=row[key]
            for k,x in pivots[key].items():
                diff=row.get(k,0)-factor*x
                if diff:
                    row[k]=diff
                else:
                    row.pop(k,None)
        return row

    for d,A in ((a,2),(b,3)):
        for k in range(cutoff-d):
            for j in range(k+1):
                w={(k+d,j):Q(1),(k+d,j+d):Q(-A)}
                if k+c<cutoff:
                    w[k+c,j]=-Q(d,c)
                    w[k+c,j+c]=Q(5*d,c)
                w=reduce_row(w)
                if w:
                    key=min(w)
                    pivots[key]={m:x/w[key] for m,x in w.items()}

    # Stabilization does not rely on the proposed nilpotency formula.
    # Every monomial in degree cutoff-1 dies, so Nakayama applies.
    assert all(not reduce_row({(cutoff-1,j):Q(1)}) for j in range(cutoff))
    length=cutoff*(cutoff+1)//2-len(pivots)
    nil=next(k for k in range(cutoff) if not reduce_row({(k,k):Q(1)}))
    assert length==a*b and nil==a+b-gcd(a,b), (a,b,c,length,nil)
    return length,nil


def main():
    if not __debug__:
        raise RuntimeError("This test requires enabled assertions.")
    n=0
    for a,b,c in combinations(range(1,32,2),3):
        if gcd(gcd(a,b),c)==1:
            check(a,b,c)
            n+=1
    print("Rational local quotients: all",n,"primitive odd triples with c <= 31 passed.")
    for a,b,c in [(9,27,29),(15,25,27),(15,45,47),(21,35,37),(25,75,77)]:
        print((a,b,c),"length and nilpotency index:",check(a,b,c))


if __name__=="__main__":
    main()
