"""Independent field averages and endpoint bounds for dyadic-finiteness.tex, Appendix B.
Run python3 -B verification/uniform_inequalities_crosscheck.py.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import isqrt, prod, factorial
from log_lifting_crosscheck import L, logmax

if not __debug__:
    raise RuntimeError("Enable assertions")

source=Path(__file__).resolve().parents[1]/"computations"
levels=18
d=10**20
tau=[Q(94,100),Q(99,100),Q(997,1000)]
values=[list(map(int,t.split())) for t in (source/'uniform_cuts.txt').read_text().splitlines()]
size=[2048,512,256,256,256]
degree=[6487,10883,5870,7469,5278]
coeff=[970,2720,1110,2130,2620]
floors=[[563370,2839512,620080,668406,504839],
        [244527,2491516,434132,364223,190464],
        [76167,2242393,257340,170302,66071],
        [3578,2101233,199807,62948,13853]]
table=[]
rowiter=iter(map(int,(source/'uniform_bounds.txt').read_text().split()))
for j,n in enumerate(size):
    assert [next(rowiter),next(rowiter)]==[j,n]
    row=[next(rowiter) for _ in range(n)]
    assert 0<min(row)<=max(row)<(10 if j==1 else 5)*10**6
    table.append(row)
assert next(rowiter,None) is None


def tails():
    assert logmax(10,1)<Q('2.31')*L
    effective=[v+w for v,w in zip(degree,coeff)]
    assert effective[1]==13603 and max(effective[:1]+effective[2:])==9599
    nonbase=Q('3.29')*(12-26*Q('.035'))-Q('.524')-Q('9.599')*Q('2.31')-3*Q('2.62')
    base=Q('3.29')*25-Q('13.603')*Q('2.31')-3*Q('2.72')
    assert nonbase>5 and base>10
    assert Q('3.29')*Q('.93')*25>Q('9.599') and 2*Q('3.29')*25>Q('13.603')
    assert Q('1.6487')**2<sum(Q(1,factorial(k)) for k in range(11))
    print("Tail bounds at 5 exceed",nonbase,base)


# Upward scalar recursion via radicals, avoiding repeated high-degree powers.
def log_bound(k):
    a=[2*d]
    for _ in range(k):
        a.append(a[-1]+2*d+(d*d)//a[-1]+1)
    b=a[-1]+d*(1 if k<levels else 2)
    for c in a[:-1][::-1]:
        b=isqrt(c*b)+1
    return Q(logmax(b,d),L)


# q=1/(1+s) with s an image of u^2. The branches are
# (1 +/- sqrt((1-q)/(1+3q)))/2.
def children(pairs):
    for l,h in pairs:
        x=isqrt(d*d*(d-h)//(d+3*h))
        y=isqrt(d*d*(d-l)//(d+3*l))+1
        b=(d+x)//2
        c=min(d,(d+y+1)//2)
        yield b,c
        yield d-c,d-b


def initial(k,pairs):
    t=tau[k]
    def weight(q):
        return Q(32921*q,2000*(5*d+4*q))
    wl=[weight(x) for x,_ in pairs]
    wh=[weight(y) for _,y in pairs]
    assert prod(t*w for w in wl)>1
    n=len(wl)
    low,high=t*sum(wl)/n,t*sum(wh)/n
    assert Q('1.105')<low<=high<Q('1.116')
    const=t*Q('3.2921')
    assert const-Q('1.8')*high>=high
    assert const-Q('1.8')*low<Q('1.294')
    assert const+Q('.2')*high<Q('3.516')
    assert const-Q('.8')*low<Q('2.404')
    def bound(j):
        return t*sum(min(row[j] for row in values[int(a*256):int(b*256)+1])
                     for a,b in zip(wl,wh))/(n*100000)
    assert bound(2)>high
    assert (bound(1) if k else low*Q('1.6487'))>Q('1.76')


def scores(k,pairs):
    if k<3:
        initial(k,pairs)
    totals=[0]*5
    for l,h in pairs:
        assert 0<=l<=h<=d
        # a=sqrt((1-q)/(1+q)). First take extremal 2048-bin indices.
        i=min(2047,isqrt(2048**2*(d-h)//(d+h)))
        j=min(2047,isqrt(2048**2*(d-l)//(d+l)))
        for m,n in enumerate(size):
            width=2048//n
            totals[m]+=min(table[m][i//width:j//width+1])
    scale=tau[k] if k<3 else Q(1)
    ln=log_bound(k)
    lower=[(scale*(Q(v,len(pairs))-500*a*ln))//1 for v,a in zip(totals,degree)]
    assert all(x>=y for x,y in zip(lower,floors[min(k,3)])),(k,lower)
    return lower


tails()
pts=[(d//2,d//2)]
full=[(0,d)]
best=[10**9]*5
for k in range(levels+1):
    result=scores(k,pts if k<levels else full)
    print(k if k<levels else '18+',*result)
    if k>=3:
        best=list(map(min,best,result))
    if k<levels:
        full=list(children(full))
    if k<levels-1:
        pts=list(children(pts))
print('Uniform at d>=3',*best)
