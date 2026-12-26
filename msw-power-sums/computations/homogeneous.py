"""An independent exact check of the homogeneous example (1,5,7).

Run with Python 3.13 and python-flint 0.9.0. All ranks are over Q.
The only input data are (p_1,p_5,p_7)=(1,6,8).
"""
from math import comb
from functools import lru_cache
from flint import fmpz_mat


@lru_cache(None)
def basis(d):
    # Monomial X^i Y^j Z^(d-i-j) in degree d.
    return [(i,j) for i in range(d+1) for j in range(d+1-i)]


def sigma_power(d):
    return {(i,j):comb(d,i)*comb(d-i,j) for i,j in basis(d)}


def equation(d,k):
    # Eliminate t via t=X+Y+Z. The remaining equations are p_d-k*t^d.
    v={m:-k*x for m,x in sigma_power(d).items()}
    for m in [(d,0),(0,d),(0,0)]:
        v[m]+=1
    return v


@lru_cache(None)
def degree_piece(n):
    cols={v:i for i,v in enumerate(basis(n))}
    rows=[]
    for d,k in [(5,6),(7,8)]:
        f=equation(d,k)
        for a,b in basis(n-d):
            row=[0]*len(cols)
            for (i,j),v in f.items():
                row[cols[i+a,j+b]]=v
            rows.append(row)
    rank=fmpz_mat(rows).rank()
    assert len(cols)-rank==35
    return rows,rank,cols


def image(q,k):
    # Degree 10 is the first stable degree of a (5,7) plane complete
    # intersection. Adjoin all multiples of (XYZ)^q*t^k of that degree.
    n=10+3*q+k
    rows,rank,cols=degree_piece(n)
    additions=[]
    for a,b in basis(10):
        row=[0]*len(cols)
        for (i,j),v in sigma_power(k).items():
            row[cols[i+a+q,j+b+q]]=v
        additions.append(row)
    return fmpz_mat(rows+additions).rank()-rank


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("This test requires enabled assertions.")
    raw=[image(0,k) for k in range(7)]
    off_axes=[image(5,k) for k in range(3)]
    assert raw==[35,30,27,24,21,18,18]
    assert off_axes==[20,18,18]
    assert image(6,0)==20
    print("(1,5,7), rank of multiplication by t^k for k=0,...,6:",raw)
    print("After multiplication by (XYZ)^5, ranks for k=0,1,2:",off_axes)
    print("Rank of multiplication by (XYZ)^6: 20.")
