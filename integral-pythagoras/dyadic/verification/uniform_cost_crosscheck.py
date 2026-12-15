"""Alternate exact test for computations/uniform_cuts.txt.
Run from the project root with python3 -B verification/uniform_cost_crosscheck.py.
Only the input data and a previous independent logarithm routine are shared.
"""
from log_lifting_crosscheck import logmax,L
from math import lcm,comb,isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")

cuts=Path(__file__).resolve().parents[1]/'computations'/'uniform_cuts.txt'
data=[list(map(int,x.split())) for x in cuts.read_text().splitlines()]
assert len(data)==469 and all(len(t)==35 and t[0]==j for j,t in enumerate(data))
assert all(abs(v)<=100000 for row in data for v in row[3:])
M=32
# Independent recurrence in the power basis, then Bernstein elevation at degree 32
polys=[[1]+[0]*M,[-1,2]+[0]*(M-1)]
for j in range(2,M+1):
    x,y=polys[-1],polys[-2]
    polys.append([(4*x[k-1] if k else 0)-2*x[k]-y[k] for k in range(M+1)])
scale=lcm(*range(1,M+1))*10**10
coefs=[comb(M,j) for j in range(M+1)]
den=lcm(*coefs)
matrix=[[comb(k,j)*(den//coefs[j]) for j in range(k+1)] for k in range(M+1)]
def poly(g):
    p=[0]*(M+1)
    for j,v in enumerate(g,1):
        factor=192*v*(scale//(10**10*j))
        p[0]-=factor*v
        for k in range(j+1):p[k]+=200000*factor*polys[j][k]
    return [sum(t*b for t,b in zip(p,row))*L//(den*scale) for row in matrix]
def divide(a):
    if not a:return [],[]
    u,v=[],[]
    while len(a)>1:
        u.append(a[0])
        v.append(a[-1])
        a=[(x+y)//2 for x,y in zip(a,a[1:])]
    return u+a,a+v[::-1]
def check(row,energy):
    j,cut,tiny,*g=row
    q0,q1,q2,w,b=(45,31,19,192,cut) if energy else (77,72,40,0,tiny)
    B=q0+q1+q2+w
    const=-b*(L//1000)-w*logmax(3,4)
    # lambda in [j,j+1]/256, lambda*a^2 = 32921/10000 - 9/5*lambda
    d=160000
    l,h=j*625,(j+1)*625
    u,v=32921*16-9*h//5,32921*16-9*l//5
    assert 9*h%5==0 and 9*l%5==0
    todo=[(0,1,poly(g) if energy else [])]
    count=depth=0
    while todo:
        i,n,p=todo.pop()
        # Minimize 225*(1/x-1)+B*log x exactly on this cell.
        if B*(i+1)<225*n:x,y=i+1,n
        elif B*i>225*n:x,y=i,n
        else:x,y=225,B
        total=const+225*L*(y-x)//x-B*logmax(y,x)
        # Subtract upper logs of the distances to each absolute-value center
        total-=q0*logmax(9*(n-i),4*n)
        for left,right,m in ((l,h,q1),(u,v,q2)):
            arg=max(360000*(n-i)-left*i,right*(i+1)-360000*(n-i-1))
            total-=m*logmax(arg,n*d)
        if total+min(p,default=0)>0:
            count+=1
            depth=max(depth,n.bit_length()-1)
        else:
            assert n<1<<40
            a,b=divide(p)
            todo.extend(((2*i,2*n,a),(2*i+1,2*n,b)))
    return count,depth
for e in [False,True]:
    results=[check(row,e) for row in data]
    print("Energy",e,"leaves",sum(v for v,_ in results),
          "depth",max(v for _,v in results),flush=True)

# Truncated recurrence for the geometric means with strict upward rounding.
d=10**18
a=[d*9//5]
for k in range(16):a.append(a[-1]+2*d+d*d//a[-1]+1)
upper=0
for k in range(17):
    b=a[k]+(1 if k<16 else 2)*d
    for j in range(k-1,-1,-1):b=isqrt(a[j]*b)+1
    assert b*10000<32921*d
    upper=max(upper,b)
print("Maximum geometric mean upper bound in units of 1e-18",upper)

# q=1/(1+s), s in the orbit of u^2.
def children(pairs):
    res=[]
    for l,h in pairs:
        x=isqrt(d*d*(d-h)//(d+3*h))
        y=isqrt(d*d*(d-l)//(d+3*l))+1
        lb=(d+x)//2
        ub=min(d,(d+y+1)//2)
        res.extend(((lb,ub),(d-ub,d-lb)))
    return res
def check_mean(pairs,k):
    low=high=small=large=0
    for l,h in pairs:
        assert 0<=l<=h<=d
        bottom=32921*l*d//(2000*(5*d+4*l))
        top=32921*h*d//(2000*(5*d+4*h))+1
        lo=256*bottom//d
        hi=256*top//d
        assert 0<=lo<=hi<len(data)
        rows=data[lo:hi+1]
        large+=min(row[1] for row in rows)
        small+=min(row[2] for row in rows)
        low+=bottom
        high+=top
    n=len(pairs)
    assert 1111*d*n<1000*low<=1000*high<1114*d*n
    assert large>176000*n and small>=130000*n
    print(k,low*10**9//(d*n),high*10**9//(d*n)+1,small*10000//n,large*10000//n)
base=[(d//2,d//2)]
tail=[(0,d)]
for k in range(1,17):
    if k<16:
        base=children(base)
        if k>=3:check_mean(base,k)
    tail=children(tail)
check_mean(tail,'16+')
