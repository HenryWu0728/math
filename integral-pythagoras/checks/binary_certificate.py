"""Exact auxiliary inequality for t^2+2=y^2+z^2. Standard library only."""
from pair_certificate import X,Y,Q,validate

def binary():
    h=64*X
    A=h+2
    p=Q(1,4)*Y*A**2
    V0=Q(1,4)*(1-p)
    V1=Q(1,16)*((1+4*h-p)**2-16*h)
    P=[h-3,h-4,p-2*A+4,p-4*A+16,V0,V1]
    w=[1400,1310,2260,240,17880,2695]
    assert sum(u*v for u,v in zip(w,[1,1,2,2,2,4])) < 60000
    return h-Q(1,10),P,w,10000,4,2
if __name__=='__main__':
    validate(binary(),"binary t^2+2 margin 1/10")

