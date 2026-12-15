"""Independent rational checks for the translated ball and weight estimates.

Run python3 -B verification/translated_crosscheck.py from the project directory.
The accompanying energy_crosscheck.py supplies only the independent weight
interval routine, constants and parser for the archived integer cuts.
"""
from fractions import Fraction as Q
from math import factorial
from energy_crosscheck import F, rows, D, f, top, refine

if not __debug__:
    raise RuntimeError("Assertions required")


def exp_part(x, n):
    return sum(Q(x**j, factorial(j)) for j in range(n+1))


def scalars():
    e = Q(2718,1000)
    assert exp_part(1,7)>e
    assert (exp_part(1,7)+Q(9,8*factorial(8)))**4 < 4**3
    assert 4*4*e**5 > Q(2166,1000)**10
    assert 4**46*e**50 > Q(3075,1000)**100
    assert 2**78*e**50 > Q(5096,2000)**100
    assert 4**298*e**750 > Q(6496,3000)**1500
    assert 2**3*e**2 > Q(26475,10000)**4
    assert Q(6562,1000)**2 < 16*e
    assert Q(1624,1000)**2 < e
    assert Q(2,3)*(Q(6496,1000)-Q(164,300))+Q(1082,100000)<4
    assert Q(815,100)**42*41**1599 < Q(798,100)**40*40**1600*e**41


def log_gain():
    # On [A,A+8] replace 1/t by chords, then by 1/(A+8).
    # Integrating each against exp(-t) gives positive node coefficients.
    a, v = Q(153,100), Q(17,20)
    assert v*a*a<2
    def primitive(t):
        return 2*v*(1+t)-v**2*(t**3+3*t**2+6*t+6)/2
    h = Q(1,4)
    x = [a+j*h for j in range(33)]
    slopes = [-1/(t*(t+h)) for t in x[:-1]]
    coeff = [2*(1/a+slopes[0])-primitive(a)]
    coeff += [2*(r-l) for l,r in zip(slopes,slopes[1:])]
    coeff += [-2*slopes[-1]]
    assert len(coeff)==len(x) and min(coeff)>0
    upper = primitive(0)+sum(c/exp_part(t,35) for t,c in zip(x,coeff))
    assert upper<Q(81,100)
    z = Q(812,1000)
    assert exp_part(z,11)+z**12/factorial(12)/(1-z/13)<Q(799,353)
    print("Psi upper in billionths",-((-upper*10**9)//1))


# log(2) from sum_{j>=1} 2^-j/j. Round a positive product UP to
# a power of two before taking a single upper bound on its log.
lo2 = sum(Q(1,j<<j) for j in range(1,25))
assert Q(69314,10**5)<lo2<lo2+Q(1,25<<24)<Q(69315,10**5)
Z = 128000
base = Z**307
unit = 10**7
size = Z//40
F0 = 519424
assert F0==F*Z and Z%512==0 and size*40==Z and unit%40==0
assert 16*unit-307*5*69315>5*unit


def upper_exp(p):
    """Least integer k with p/base <= 2^k, including negative k."""
    assert p>0
    k = p.bit_length()-base.bit_length()
    return k+int((p<<max(-k,0))>(base<<max(k,0)))


def row_bound(j):
    # B = z^2 + z*ell/2 + ell^2 - F*z, increasing in ell.
    # Its minimum in z is at the vertex or a clipped endpoint.
    l = j*(Z//128)
    r = l+Z//128
    assert l%4==0 and r%4==0
    def B(z,w):
        return z*(z+w//2-F0)+w*w
    result = 5*unit
    for i in range(16*40):
        a = i*size
        b = a+size
        t = min(b,max(a,(2*F0-l)//4))
        mn = B(t,l)
        mx = max(B(a,r),B(b,r))
        assert mn<=mx
        u = max(abs(a-r),abs(b-l))
        v = max(abs(a+5*l//2-F0),abs(b+5*r//2-F0))
        p = b**58*u**20*v**29*max(-mn,mx)**100
        k = upper_exp(p)
        result = min(result,i*(unit//40)-k*(69315 if k>=0 else 69314))
    return result


def scale(d):
    return {1:Q(19,20),2:Q(49,50),3:Q(999,1000)}.get(d,1)


def summarize(boxes, d, lower):
    n = 1<<d
    assert len(boxes)==n
    a = scale(d)
    left = right = peak = small = cuts = obs = 0
    for L,H in boxes:
        assert 0<=L<=H<=top
        i,j = 128*L//D,128*H//D
        assert 0<=i<=j<=207
        left += L
        right += H
        peak = max(peak,H)
        small += min(row[2] for row in rows[i:j+1])
        cuts += min(row[1] for row in rows[i:j+1])
        obs += min(lower[i:j+1])
    lo = Q(left,n*D)
    hi = Q(right,n*D)
    b, C = a*hi, a*(F-lo/2)
    Ju, individual = a*(F-5*hi/2), a*Q(small,n*10**5)
    h = a*(F-Q(peak,2*D))
    gap = a*(Q(cuts,n*10**5)+lo/4-F/2)
    M = Q(obs,n*unit)
    margin = 3+a*M-2*(1-a)*Q(7,10)-C
    assert b<=Q(1082,1000) and C<=Q(353,100) and h>=Q(316,100)
    if d==1:
        assert b<Q(1046,1000) and C<Q(334,100)
    assert min(Ju,individual)>=(Q(123,100) if d==1 else Q(13,10))
    assert gap>Q(1,1000) and margin>Q(1,10)
    return b,C,h,Ju,individual,gap,M,margin


def main():
    scalars()
    log_gain()
    lower = [row_bound(j) for j in range(208)]
    boxes = [(2*f//7,(2*f+6)//7)]
    free = [(0,top)]
    P,R = 5,2
    records = []
    for d in range(1,16):
        P,R = (P+R)**2,P*R
        goal = 2*F*scale(d)
        assert (P+(2 if d==15 else 1)*R)*goal.denominator**(1<<d)<goal.numerator**(1<<d)
        free = list(refine(free))
        if d<15:
            boxes = list(refine(boxes))
        records.append(summarize(boxes if d<15 else free,d,lower))
    print("geometric products passed for every depth >= 1")
    print("millionths, b C up, h Ju individual gap M margin down")
    for label,block in (("d=1",records[:1]),("d=2",records[1:2]),("d>=3",records[2:])):
        print(label,*[-((-max(col)*10**6)//1) if j<2 else min(col)*10**6//1
                       for j,col in enumerate(zip(*block))])


if __name__=="__main__":
    main()
