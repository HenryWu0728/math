"""Arithmetic of the finite field for the quartic tests, using binary coefficient labels."""
def mul(x,y):
    r=0
    while y:
        if y&1:r^=x
        x<<=1
        if x>=q:x^=f
        y>>=1
    return r
def powr(x,n):
    r=1
    while n:
        if n&1:r=mul(r,x)
        x=mul(x,x)
        n>>=1
    return r
def inv(x):
    assert x
    return powr(x,q-2)
def init(n):
    global q,f,w
    q=2**n
    f={2:7,4:19,6:67,8:283,10:1033,12:4179}[n]
    assert all(mul(i,inv(i))==1 for i in range(1,q))
    w=next(i for i in range(2,q) if powr(i,3)==1)
def orb(x):
    t=set()
    while x not in t:
        t.add(x)
        x=mul(x,x)
    return t
def label(x):
    return min(orb(x))
def triple(t,u=1,v=1):
    # t²+u²+v²+v² = y²+z²+w² mod4
    a=t^u
    b=mul(t,u)^mul(v,v)
    for i in range(q):
        for j in range(i,q):
            k=a^i^j
            if k>=j and mul(i,j)^mul(i^j,k)==b:
                yield (i,j,k)
