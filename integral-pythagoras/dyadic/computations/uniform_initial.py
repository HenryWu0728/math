"""Use the same five certificates at d=0,1,2, with homogeneous rescaling."""
from fractions import Fraction as Q
from math import prod
import uniform_average as avg
from uniform_cost import data as costs

if not __debug__:
    raise RuntimeError('Assertions required')


def weight(t):
    H=avg.H
    return Q(32921*(H-t),2000*(9*H-4*t))


def check():
    pts=[(avg.H//2,avg.H//2)]
    logs=avg.log_bounds()
    data=avg.read_data()
    for j,scale in enumerate((Q(94,100),Q(99,100),Q(997,1000))):
        n=len(pts)
        assert n==2**j
        weights=[(weight(r),weight(l)) for l,r in pts]
        assert prod(scale*l for l,r in weights)>1
        low,high=(scale*sum(q[i] for q in weights)/n for i in (0,1))
        assert Q(1105,1000)<low<=high<Q(1116,1000)
        umin=scale*Q(32921,10000)-Q(9,5)*high
        umax=scale*Q(32921,10000)-Q(9,5)*low
        if j:
            assert umin>=high
        else:
            assert umin==umax==low==high
        assert umax<Q(1294,1000)
        assert umax+2*high<Q(3516,1000)
        assert umax+high<Q(2404,1000)
        def cut(i):
            return scale*sum(min(v[i] for v in costs[int(256*l):int(256*r)+1])
                             for l,r in weights)/(100000*n)
        assert cut(2)>high
        if j:
            assert cut(1)>Q(176,100)
        else:
            assert low*Q(16487,10000)>Q(176,100)
        adjusted=[int(scale*v) for v in avg.floors(pts,data,logs[j])]
        assert all(a>b for a,b in zip(adjusted,(500,2050000,500,500,500)))
        print('level',j,'scale',scale,'five lower bounds in millionths',*adjusted)
        pts=avg.children(pts)


if __name__=='__main__':
    check()
