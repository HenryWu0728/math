"""Exact arithmetic for quadratic-dyadic.tex, Appendix B, Python 3.9+."""
from fractions import Fraction as Q
from itertools import product
from pair_certificate import loghi, R, L2

if not __debug__:
    raise RuntimeError("Enable assertions")

# Monic polynomials in descending order, weights times 100000.
# Nodes divided by 10**10.
ODD = [((1, 0), 81112), ((1, -1), 68834), ((1, -2), 43654), ((1, -3), 37206),
 ((1, -5, 2), 29692), ((1, -6, 1), 1486), ((1, -7, 4), 5178),
 ((1, -9, 14, -4), 653), ((1, -9, 20, -4), 9546), ((1, -10, 17, -4), 1793),
 ((1, -10, 23, -10), 130), ((1, -11, 36, -36, 8), 20),
 ((1, -12, 43, -48, 12), 3702), ((1, -12, 43, -44, 4), 4096),
 ((1, -14, 45, -32, 4), 3769), ((1, -14, 53, -56, 4), 676),
 ((1, -14, 59, -70, 8), 111), ((1, -14, 61, -92, 28), 156),
 ((1, -14, 61, -88, 20), 2502), ((1, -14, 61, -80, 4), 2548)]
ODD_NODES = [496444373, 755997128, 916288816, 1269868060, 1376921760, 1676512140,
 1868767401, 2563469377, 2789445947, 3045169281, 3092489739, 3592464168,
 3728687900, 4020252079, 5629186770, 5751449764, 6717874539, 7857229765,
 12295295791, 13508427935, 14683049091, 15224953183, 16048163283, 16499706452,
 17325928883, 18125137380, 22621826343, 23761019950, 25195950665, 25487460676,
 25804346693, 32154806441, 33587950623, 35829982877, 36664618480, 37395427400,
 37729465740, 39411640304, 42070098436, 42779125790, 50763770030, 52627436380,
 52924352454, 57469602103, 58771144994, 59163328413, 62322237791, 64002310658,
 64455870724, 68257806722, 68664951068, 69058077026, 71065705013, 72747671391,
 73683672027, 79923339111, 85949377132, 97816845538]

EVEN = [((1, 0), 72312), ((1, -1), 81680), ((1, -2), 65363), ((1, -3), 25838),
 ((1, -4), 15274), ((1, -5, 2), 30345), ((1, -6, 1), 25644),
 ((1, -12, 41, -42, 8), 8020)]
EVEN_NODES = [969798410, 2243133664, 3119309821, 5988368738, 13097183577, 15491581009,
 26277043926, 33100189831, 36536132852, 41967316212, 52007550707, 65342651820,
 74312239432]


def verify_real(data, nodes, at_nodes):
    assert len(nodes) == sum(len(p)-1 for p, w in data)
    assert nodes == sorted(nodes) and 0 < nodes[0] and nodes[-1] < 18*10**10
    assert any(p[-1] == 0 for p,w in data)
    prev = 0
    for n in nodes + [18*10**10]:
        x = Q(n, 10**10)
        value, slope, sign = x, Q(1), 1
        for p,w in data:
            assert w > 0 and p[0] == 1 and 1 <= len(p)-1 <= 4
            v,dv = 0,0
            for b in p:
                v,dv = v*x+b, dv*x+v
            assert v
            sign *= 1 if v > 0 else -1
            value -= Q(w, 10**5)*Q(loghi(abs(v.numerator), v.denominator), R)
            slope -= Q(w, 10**5)*dv/v
        if x == 18:
            assert slope > 0
        else:
            assert sign*prev <= 0 and value > at_nodes
            assert abs(slope) < Q(2, 10**6)
            prev = sign
    return at_nodes - Q(36, 10**6)


def score(data,d,a,b):
    x,y = a*a+d*b*b, 2*a*b
    total = 0
    for p,w in data:
        u,v = 0,0
        for c in p:
            u,v = u*x+d*v*y+c, u*y+v*x
        norm = u*u-d*v*v
        # Twice the normalized 2-adic valuation truncated at 5.
        total += w*sum(norm % (1 << j) == 0 for j in range(1,11))
    return total


def irreducible(p,l):
    for k in range(1, (len(p)-1)//2+1):
        for tail in product(range(l),repeat=k):
            f = (1,)+tail
            r = list(p)
            for i in range(len(p)-k):
                t = r[i]
                for j,v in enumerate(f):
                    r[i+j] = (r[i+j]-t*v) % l
            if not any(r):
                return False
    return True


def mul(p,q):
    r = [0]*(len(p)+len(q)-1)
    for i,v in enumerate(p):
        for j,w in enumerate(q):
            r[i+j] += v*w
    return tuple(v%16 for v in r)


def exceptions(data,ds):
    # Overestimate the possible reduced monic polynomials via their local factors.
    lin,quad = set(),set()
    for d in ds:
        for a,b in product(range(16),repeat=2):
            lin.update(((1,-a*a%16), (1,-d*b*b%16)))
            quad.add((1,-2*(a*a+d*b*b)%16,(a*a-d*b*b)**2%16))
    all_polys = [{(1,)},lin]
    for k in range(2,5):
        all_polys.append({mul(f,g) for fs,j in ((lin,1),(quad,2))
                          for f in fs for g in all_polys[k-j]})
    result = set()
    for p,w in data:
        assert any(irreducible(p,l) for l in [2,3,5,7])
        deg = len(p)-1
        if Q(-p[1],deg) <= Q(3001,1000):
            if tuple(c%16 for c in p) in all_polys[deg]:
                result.add(p)
    return result


if __name__ == "__main__":
    assert Q(L2,R) > Q(69314,100000)
    for data,nodes,ds,low,target in (
        (ODD,ODD_NODES,(3,7),8603,630423),
        (EVEN,EVEN_NODES,(2,),8858,644488)):
        real = verify_real(data,nodes,Q(low,10000))
        local = min(score(data,d,a,b) for d in ds for a,b in product(range(16),repeat=2))
        assert local == target
        total = real + Q(49,50)*Q(local,200000)*Q(69314,100000)
        assert total > Q(3001,1000)
        print(ds,"real >",real,"local >=",local,"/ 200000, H >",total)
    common = {(1,0),(1,-1)}
    cubic = (1,-9,20,-4)
    assert sum(v*3**(3-i) for i,v in enumerate(cubic))%4 == 2
    for data,ds,extra in [(ODD,(3,7),{(1,-3),cubic}),
                           (ODD,(3,),{(1,-3)}),
                           (EVEN,(2,),{(1,-2),(1,-6,1)})]:
        out = exceptions(data,ds)
        assert out == common | extra
        print(ds,"exceptional polynomials",sorted(out))
