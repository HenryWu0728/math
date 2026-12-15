"""Integer interval proof for the quartic tests in Section 3.
Run with python3 -B computations/quartic_obstruction.py. Assertions required.
All interval endpoints are in multiples of 1/D.
"""
from math import isqrt,prod
import residue_flow as F

if not __debug__:
    raise RuntimeError("Enable assertions")
D=10**7

def c(a):return a*D,a*D
def plus(x,y):return x[0]+y[0],x[1]+y[1]
def minus(x,y):return x[0]-y[1],x[1]-y[0]
def times(s,x):return (s*x[0],s*x[1]) if s>=0 else (s*x[1],s*x[0])
def div(x,s):
    assert s>0
    return x[0]//s,-(-x[1]//s)

def mul(x,y):
    a=x[0]*y[0]
    b=x[0]*y[1]
    z=x[1]*y[0]
    d=x[1]*y[1]
    return min(a,b,z,d)//D,-(-max(a,b,z,d)//D)

def ab(x):return max(abs(x[0]),abs(x[1]))
def sq(x):return max(0,x[0],-x[1])**2//D,-(-(ab(x)**2)//D)
def root(x):
    assert x[0]>0
    return isqrt(x[0]*D),isqrt(x[1]*D)+1

def f(t):return t**4-t**3*D-3*t*t*D**2+t*D**3+D**4
def conjugates():
    data=[7376403,-13556743,20952939,-4772600]
    for a in data:
        assert f(a)*f(a+1)<0
    for i in data[:2]:
        for j in data[2:]:
            v=(i,i+1)
            w=(j,j+1)
            # The first two v-1/v are negative, the last two positive.
            for k,(a,b) in enumerate((v,w)):
                assert a*b>0
                assert all(((t*t-D*D)*t>0)==bool(k) for t in [a,b])
            yield v,w

def initial(v,w,e):
    q=plus(plus(sq(v),sq(w)),c(2))
    pairs=[]
    for s in (1,-1):
        g2=sq(plus(v,times(s,w)))
        pairs.append((sq(minus(g2,q)),times(64,g2)))
    threshold=(1<<(104+e))*D**15
    nodes=depth=leaves=0
    def visit(l,r,p,b,d):
        nonlocal nodes,depth,leaves
        nodes+=1
        # x,y,z are the ordered squared roots divided by q.
        # Bounds tightened by x <= y <= z = 1-x-y.
        r=min(r,b,D-2*p,D//3+1)
        p=max(l,p)
        b=min(b,(D-l+1)//2)
        if l>r or p>b:return
        x=mul(q,(l,r))
        y=mul(q,(p,b))
        z=mul(q,(max(p,D-r-b),D-l-p))
        assert 0<=z[0]<=z[1]
        yz=mul(y,z)
        t=mul(x,yz)
        z4=times(4,plus(yz,mul(x,plus(y,z))))
        a,h=[ab(minus(sq(minus(A,z4)),mul(B,t))) for A,B in pairs]
        if a**5*h**8*t[1]**2<threshold:
            depth=max(d,depth)
            leaves+=1
            return
        assert max(r-l,b-p)>1 and d<64,(v,w,e,l,r,p,b)
        if r-l>b-p:
            m=(l+r)//2
            visit(l,m,p,b,d+1)
            visit(m,r,p,b,d+1)
        else:
            m=(p+b)//2
            visit(l,r,p,m,d+1)
            visit(l,r,m,b,d+1)
    visit(0,D//3+1,0,D//2,0)
    print("Sign products below 2^%d, leaves %d, depth %d"%(e,leaves,depth))

def cubic(v,w,s):
    b=times(s,w)
    g=plus(v,b)
    l=minus(mul(v,b),c(1))
    d=minus(sq(g),times(3,l))
    center=div(minus(times(9,mul(g,l)),times(2,mul(g,sq(g)))),27)
    radius=div(times(2,mul(d,root(d))),27)
    left=center[0]-radius[1]
    right=center[1]+radius[1]
    n=4096
    m=0
    for j in range(n):
        t=(left+((right-left)*j)//n,left+((right-left)*(j+1)+n-1)//n)
        m=max(m,ab(t)**4*ab(plus(t,v))**5*ab(plus(t,b))**5)
    return m

def binary():
    # y^2+z^2=v^2+2 and y^2+z^2=v^2+w^2+2.
    single=joint=1
    for v,w in conjugates():
        for x in (v,w):
            h=sq(x)
            single*=max(D//4,div(mul(h,plus(h,c(4))),16)[1])
        q=plus(plus(sq(v),sq(w)),c(2))
        vw=mul(v,w)
        u=div(sq(minus(c(1),vw)),4)
        l=minus(u,div(sq(q),16))
        a,b=l[0],u[1]
        n=1024
        def bound(j):
            t=a+(b-a)*j//n,a+((b-a)*(j+1)+n-1)//n
            return ab(t)*ab(plus(t,vw))**2
        joint*=max(bound(j) for j in range(n))
    assert single**7*2**16<D**56
    assert joint**7*2**24<D**84
    print("Products for binary tests in millionths",
          (single*10**6+D**8-1)//D**8,(joint*10**6+D**12-1)//D**12)

def verify():
    F.init(4)
    assert F.mul(8,8)^F.mul(7,8)^1==0 and F.mul(10,10)^F.mul(6,10)^1==0
    assert list(F.triple(8,10))==[(1,5,6),(2,13,13),(7,9,12)]
    print("Mod-four residue table checked")
    for b in [8,10,12,2,4]:
        assert all((F.mul(x,x)^F.mul(b,x)^1)!=0 for x in range(16))
    print("All five residue quadratics have no root in F16")
    binary()
    E=[21,-76,52,-30]
    assert 7*sum(E)<-4*52
    for (v,w),e in zip(conjugates(),E):
        initial(v,w,e)
    for s in (-1,1):
        N=prod(cubic(v,w,s) for v,w in conjugates())
        assert N<D**56
        print("Cubic argument, sign",s,"product bound in thousandths",(N*1000+D**56-1)//D**56)

if __name__=='__main__':verify()
