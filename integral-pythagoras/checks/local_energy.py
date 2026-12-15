"""Rational checks for repeated inverse images and local residue energy.
Run using Python 3, standard library, with assertions enabled.
"""
from fractions import Fraction as Q
from math import factorial
if not __debug__:
    raise RuntimeError("Assertions are required")

def log_unit(x):
    assert 1 <= x <= 2
    z=(x-1)/(x+1)
    s=2*sum(z**(2*j+1)/(2*j+1) for j in range(15))
    return s,s+2*z**31/(31*(1-z*z))

def log_pair(x):
    x=Q(x)
    assert x>0
    j=0
    while x<1:
        x*=2
        j-=1
    while x>2:
        x/=2
        j+=1
    a,b=log_unit(x)
    c,d=log_unit(Q(2))
    return a+min(j*c,j*d), b+max(j*c,j*d)

def low(x):
    return log_pair(x)[0]
def high(x):
    return log_pair(x)[1]

def U(a,r):
    assert 0<a<=1
    return ((1+a)*high(r)-(1+a)/2+(a*a-1)*low(1+a)/2-a*a*low(a)/2)/2

def check():
    p=397
    d=low(p)/(p-1)
    def g(a): return d+low(Q(p,a))/(p+1)
    # For p<=100 use D(100). Above 100 the extra terms decrease.
    assert low(100)/99>high(p)/396+high(Q(p,3))/398
    assert low(Q(100,17))>Q(101,100)
    assert low(2)>Q(69,100)
    assert sum(Q(13,10)**k/factorial(k) for k in range(8))>Q(10,3)
    assert sum(Q(1,factorial(k)) for k in range(8))>Q(164,100)**2
    assert 4*Q(17,9)+24-5-12*Q(164,100)<Q(69,10)
    bounds=[
        (U(Q(1,5),Q(9,5)),2*d),
        (U(Q(1,5),Q(17,9)),2*g(3)),
        (U(Q(1,5),Q(21,11)),4*d),
        (U(Q(3,20),2),4*g(17))]
    for a,b in bounds:
        assert a<b
        aa=-((-10**8*a)//1)
        bb=(10**8*b)//1
        assert aa<bb
        print('Upper <= %d/10^8 < %d/10^8 <= lower' % (aa,bb))
    print('All four comparisons and elementary margins passed.')

if __name__=='__main__':
    check()
