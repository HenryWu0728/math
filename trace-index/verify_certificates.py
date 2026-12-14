"""Independent exact certificate checker. No project modules are imported."""
import json
import sys
from math import gcd


def require(condition, claim):
    if not condition:
        raise ValueError("invalid certificate for " + claim)


def verify(obj):
    G, B, q = obj["G"], obj["B"], obj["q"]
    e = G[0]
    require(e > 1 and G == sorted(set(G)), "generators")
    require(q >= 1 and q == len(G) - (1 if obj["row"] == "AP" else 2),
            "exponent")

    def test_profile(P, pred, claim):
        # pred must be stable under +e and bounded below by 0.
        require(len(P) == e, claim)
        for i, x in enumerate(P):
            require(isinstance(x, int) and 0 <= x and x % e == i, claim)
            require(pred(x) and not pred(x-e), claim)
        return lambda x: x >= P[x % e]

    def apery(P, gens, claim):
        # Upper witnesses by descending predecessors, lower bounds by closure.
        require(len(P) == e and P[0] == 0 and all(g > 0 for g in gens), claim)
        in_set = lambda x: x >= P[x % e]
        for i, x in enumerate(P):
            require(isinstance(x, int) and x >= 0 and x % e == i, claim)
            require(all(in_set(x+g) for g in gens), claim)
            require(not x or any(in_set(x-g) for g in gens), claim)
        return in_set

    H = apery(obj["H"], G, "Apéry set of H")
    require(all(not any(h < g and H(g-h) for h in G) for g in G),
            "minimal generation")
    gaps = [x for x in range(1, max(obj["H"])) if not H(x)]
    F = gaps[-1]
    PF = [x for x in gaps if all(H(x+g) for g in G)]
    require(F == obj["F"] and len(gaps) == obj["genus"], "gaps")
    require(PF == obj["PF"] and B == sorted(F-f for f in PF), "canonical ideal")
    # Recover the progression from the least escape, independently of the
    # generator-omission search in families.py.
    require(len(B) in (2, 3), "example type")
    d = B[1]
    gap = min(x+b for x in G for b in B if not H(x+b))
    a = gap-(q+1)*d
    C = {a+i*d for i in range(q+1)}
    require(C <= set(G) and gcd(a, d) == 1, "progression")
    if obj["row"] == "AP":
        require(set(G) == C and B == [0, d], "extremal progression")
    else:
        b, = set(G)-C
        if H(b+d):
            n, r = divmod(b+d, a)
            require(n >= 2 and not r, "negative sign")
            if len(B) == 2:
                h = next((i for i in range(2, a+1) if i+d == n*(a-(i-1)*q-2)), 0)
                require(obj["row"] == "A" and h >= 2 and a-(h-1)*q >= 4, "row A")
            else:
                h = 2*n-1-d
                require(obj["row"] == "B" and h >= 2 and a == (h-1)*q+4
                        and B[2] == b-a, "row B")
        else:
            p, r = divmod(b-d, a+q*d)
            require(p >= 2 and not r, "positive sign")
            if len(B) == 2:
                L, r = divmod(a-1, p*q+1)
                require(obj["row"] == "D" and L >= 1 and r == (p-1)*q+2, "row D")
            else:
                require(obj["row"] == "C" and a == 2*((p-1)*q+2)
                        and B[2] == (p-1)*a+(a//2)*d, "row C")
    S = apery(obj["S"], G+B[1:], "Apéry set of S")
    J = test_profile(obj["J"], lambda x: any(S(x-g) for g in G), "mS")
    mJ = test_profile(obj["mJ"], lambda x: any(J(x-g) for g in G), "m^2 S")
    sums = [{0}]
    for _ in range(q+1):
        sums.append({u+b for u in sums[-1] for b in B})
    for j, left, right in [(q, "I_q", "trace_q"), (q+1, "I_next", "trace_next")]:
        I = test_profile(obj[left], lambda x: all(H(x+k) for k in sums[j]), left)
        tr = test_profile(obj[right], lambda x: any(I(x-k) for k in sums[j]), right)
        require(not tr(0), "proper trace")
        missing = [g for g in G if not tr(g)]
        if j == q:
            require(not missing, "trace covers all atoms")
            starts = [[g, sorted(g-k for k in sums[j] if I(g-k))] for g in G]
            require(starts == obj["starts"], "starting exponents")
            layers = [[x for x in range(max(obj["mJ"]))
                       if not mJ(x) and any(I(x-k) for k in shifts)] for shifts in sums]
            require(obj["filtration"] == layers, "filtration")
        else:
            require(missing and missing == obj["missing_atoms_next"], "strict drop")

    def minimize(xs):
        return sorted(x for x in xs if not any(y < x and H(x-y) for y in xs))

    current = [0]
    records = obj["power_generators"]
    require(len(records) > q+1, "number of powers")
    for j, recorded in enumerate(records):
        require(current == recorded, "generators of K^" + str(j))
        if j == q and obj["row"] != "AP":
            equality = [e+x for x in current] == G
            require(equality == (len(PF) == 3), "type and translated ideal")
        nxt = minimize({x+b for x in current for b in B})
        require((current == nxt) == (j == len(records)-1), "first stabilization")
        current = nxt
    return f'{obj["row"]}  {G}  PF={PF}  sigma={q}  first stable power={len(records)-1}'


if __name__ == "__main__":
    with open(sys.argv[1] if len(sys.argv) > 1 else "examples.json") as stream:
        records = json.load(stream)
    for record in records:
        print(verify(record))
    print(f"Verified {len(records)} records.")
