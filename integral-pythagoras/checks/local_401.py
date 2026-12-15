"""Supplement to local_energy.py. Assertions required, standard library only."""
from local_energy import Q,U,low
p=401
assert all(p%i for i in range(2,21))
assert [i*i%p for i in [2,178,106]]==[4,5,8]
assert Q(p,400*398)<Q(1,397)
d=low(p)/400
def g(a):return d+low(Q(p,a))/402
for u,v in [
    (U(Q(1,5),Q(9,5)),2*d),
    (U(Q(1,5),Q(17,9)),2*g(3)),
    (U(Q(1,5),Q(21,11)),4*d*401/398),
    (U(Q(3,20),2),4*g(17))]:
    a=-((-10**8*u)//1)
    b=(10**8*v)//1
    assert a<b
    print('Upper <= %d/10^8 < %d/10^8 <= lower' % (a,b))

