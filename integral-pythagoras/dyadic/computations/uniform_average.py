"""Check real averages in the uniform descent. The bounds at each chart
are checked separately by uniform_descent.cpp. Python 3.9+, no packages.
"""
from math import isqrt
from pathlib import Path
from fractions import Fraction as Q
from pair_certificate import R, loghi

if not __debug__:
    raise RuntimeError('Assertions required')

# Multipliers of (log(2+u^2))/2, in thousandths. Tag order in the note.
A = (4210+10+126+135+600+2*166+2*52+970,
     7170+4+9+520+2*212+2*18+2720,
     4760+1110,
     3060+1045+2*345+2*272+2130,
     2200+334+2*22+2*40+2620)
N = (2048,512,256,256,256)
H = 1<<52
levels = 16


def read_data():
    values = iter(map(int,Path(__file__).with_name('uniform_bounds.txt').read_text().split()))
    data = []
    for j,m in enumerate(N):
        assert (next(values), next(values)) == (j,m)
        ds = [next(values) for _ in range(m)]
        assert all(0<w<=(10000000 if j==1 else 5000000) for w in ds)
        data.append(ds)
    assert next(values, None) is None
    return data


def log_bounds():
    # Upper bound on 10^9 log F_d(2), F_d(q) = GM(q+u^2).
    x = Q(2)
    p = 0
    den = (2**levels)*R
    out = []
    for j in range(levels+1):
        y = x+(1 if j<levels else 2)
        v = p+(2**(levels-j))*loghi(y.numerator,y.denominator)
        out.append((v*10**9+den-1)//den)
        if j<levels:
            p+=(2**(levels-j-1))*loghi(x.numerator,x.denominator)
            x=x+2+1/x
    assert out[-1] < 1256550000
    return out


def children(intervals):
    # t = u^2/(1+u^2)
    out = []
    for lo,hi in intervals:
        a=isqrt(H*H*lo//(4*H-3*lo))
        b=min(H,isqrt(H*H*hi//(4*H-3*hi))+1)
        c=(H+a)//2
        d=(H+b+1)//2
        out.extend(((c,d),(H-d,H-c)))
    return out


def floors(intervals, data, log):
    totals=[0]*5
    for lo,hi in intervals:
        assert 0<=lo<=hi<=H
        # a = sqrt(t/(2-t)). The last chart includes 1.
        for j,n in enumerate(N):
            x=min(n-1,isqrt(n*n*lo//(2*H-lo)))
            y=min(n-1,isqrt(n*n*hi//(2*H-hi)))
            totals[j]+=min(data[j][x:y+1])
    return [(u*2000000-v*log*len(intervals))//(2000000*len(intervals))
            for u,v in zip(totals,A)]


def check():
    logs=log_bounds()
    data=read_data()
    pts=[(H//2,H//2)]
    all_pts=[(0,H)]
    lowest=[10**9]*5
    print('Lower bounds in millionths for zero, base, one, forward, close')
    for j in range(1,levels+1):
        all_pts=children(all_pts)
        if j<levels:
            pts=children(pts)
        if j>=3:
            v=floors(pts if j<levels else all_pts,data,logs[j])
            print(j if j<levels else '>='+str(levels),*v)
            lowest=list(map(min,lowest,v))
    print('Uniform lower bounds',*lowest)
    assert all(a>b for a,b in zip(lowest,(500,2050000,500,500,500)))


if __name__=='__main__':
    check()
