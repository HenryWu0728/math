#!/usr/bin/env python3
"""Exact finite calculations for Common zeros of three power sums.

Usage: python3 verify.py, with Python >= 3.9 and no third-party libraries.
All indices in coefficient lists start at zero. Polynomial quotients used
here have monic modulus. No randomness or floating point arithmetic is used.
"""
from fractions import Fraction


def require(ok):
    if not ok:
        raise ArithmeticError("certificate failed")


# Polynomials modulo a monic polynomial f. The trailing 1 of f is omitted.
def reduce_poly(coeff, f, modulus):
    a = list(coeff)
    d = len(f)
    for i in range(len(a) - 1, d - 1, -1):
        if a[i]:
            for j, c in enumerate(f):
                a[i - d + j] -= a[i] * c
    return tuple(t % modulus for t in (a + [0]*d)[:d])


def mul(a, b, f, modulus):
    v = [0]*(2*len(f) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i+j] += x*y
    return reduce_poly(v, f, modulus)


def ppow(a, n, f, modulus):
    b = (1,) + (0,)*(len(f)-1)
    while n:
        if n % 2:
            b = mul(a, b, f, modulus)
        a = mul(a, a, f, modulus)
        n //= 2
    return b


# Traces for X^3 + (1+z) X - 1, stored as lists of z-coefficients.
def mixed_eight():
    traces = [[3], [0], [-2, -2]]
    for _ in range(3, 75):
        a, b = traces[-3], traces[-2]
        t = a + [0]*(len(b)+1-len(a))
        for j, x in enumerate(b):
            t[j] -= x
            t[j+1] -= x
        traces.append(t)
    for n in (18, 46, 74):
        require([x % 2 for x in traces[n][:3]] == [0, 0, 1])
    require([2*x % 8 for x in traces[29][:6]] == [0, 0, 4, 0, 2, 6])
    require([(x-2*y) % 8 for x, y in zip(traces[57][:6], traces[29][:6])]
            == [0, 0, 0, 0, 4, 4])

    # Literal polynomial long division in Z[D][z] by
    # z^2 + (2-16D) z + 6 + 12D. The two lists returned contain
    # the coefficients of powers of D, separately for 1 and z.
    def remainder(terms, modulus):
        length = max(len(traces[n]) for n, _ in terms)
        rows = [[0]*length for _ in range(length)]
        for n, multiplier in terms:
            for i, value in enumerate(traces[n]):
                rows[i][0] += value*multiplier
        for i in range(length-1, 1, -1):
            for j, x in enumerate(rows[i]):
                if x:
                    rows[i-1][j] -= 2*x
                    rows[i-1][j+1] += 16*x
                    rows[i-2][j] -= 6*x
                    rows[i-2][j+1] -= 12*x
        return [[x % modulus for x in row] for row in rows[:2]]

    checks = [
        ([(18, 1)], 32, [0, -4, 16], [0, 8]),
        ([(46, 1), (18, -1)], 32, [12, 8], [-8]),
        ([(74, 1), (46, -2), (18, 1)], 32, [16], []),
        ([(29, 2)], 128, [32, -48, 32], [-32, 0, -32]),
        ([(57, 1), (29, -2)], 128, [-48, 64, 64], [64, 0, 64])
    ]
    for terms, m, a, b in checks:
        for row, values in zip(remainder(terms, m), (a, b)):
            padded = values+[0]*(len(row)-len(values))
            require(row == [x % m for x in padded])
    print("Ramified F8 branch: verified all five identities in Z[D][z] modulo q.")


# Optional check of the elementary identities in Appendix B.
# Each pair (a,b) denotes a+bR with R^2+R+1=0 and a,b in F2[t].
# The ith bit in either integer is the coefficient of t^i.
def binary_product(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a <<= 1
        b >>= 1
    return c


def unramified():
    def add(*terms):
        u, v = 0, 0
        for a, b in terms:
            u ^= a
            v ^= b
        return u, v

    def mul4(*terms):
        u, v = 1, 0
        for a, b in terms:
            c = binary_product(v, b)
            u, v = (binary_product(u, a) ^ c,
                    binary_product(u, b) ^ binary_product(v, a) ^ c)
        return u, v

    def sq(x):
        return mul4(x, x)

    one, t, R, S = (1, 0), (2, 0), (0, 1), (1, 1)
    W = add(t, sq(sq(t)))
    L = add(mul4(S, t), mul4(R, sq(t)))
    M = add(mul4(R, t), mul4(S, sq(t)))
    require(add(L, sq(L)) == mul4(S, W) and add(M, sq(M)) == mul4(R, W))
    require(add(mul4(S, sq(add(one, L, M))), R, sq(add(one, M))) == sq(sq(t)))
    require(add(mul4(add(one, mul4(L, M)), sq(sq(t))),
                mul4(S, L, L, L), mul4(R, M, M, M), sq(W), mul4(L, M))
            == mul4(t, t, t, W))
    # Test the branches of (B.6) without enumerating field elements.
    # Reduce a polynomial pair modulo t^3 = c in F4[t], or t^3=t+1.
    def mod_cubic(pair, c):
        d = add(t, one) if c is None else c
        a, b = pair
        while max(a.bit_length(), b.bit_length()) >= 4:
            i = max(a.bit_length(), b.bit_length())-1
            x = a & (1 << i)
            y = b & (1 << i)
            a, b = add((a ^ x,b ^ y), mul4((x >> 3, y >> 3),d))
        return a,b

    c0 = mul4(add(one,t,sq(t)),add(one,M))
    require(mod_cubic(c0,R) == add(one,R,mul4(R,t)))
    require(mod_cubic(c0,S) == add(one,S,t))
    theta = mul4(S,t)
    conic_value = add(sq(sq(theta)),mul4(sq(theta),theta),
                      mul4(R,sq(theta)),mul4(S,theta),one)
    require(mod_cubic(conic_value,None) == (0,0))
    # In F4[xi]/(xi^3+xi+1), theta=S*xi, so the two orders differ.
    def order(x):
        y = one
        for i in range(1,64):
            y = mod_cubic(mul4(y,x),None)
            if y == one:
                return i
        raise ArithmeticError("unexpected order")
    require(order(theta)==21 and order(add(one,theta))%9==0)
    print("Frobenius argument: F4[t] identities, both cubic cases and orders verified.")


# The trace sequence of roots of X^3 - u X^2 + v X - w.
def trace_table(u, v, w, n, modulus):
    t = [3, u, u*u-2*v]
    while len(t) <= n:
        t.append((u*t[-1]-v*t[-2]+w*t[-3]) % modulus)
    return [z % modulus for z in t]


def rational():
    for I in (-8, -4, -2, -1, 1, 2, 4, 8):
        p = 7 if abs(I) in (1, 8) else 11
        period = {1: 24, 2: 10, -1: 6, -2: 35, -4: 70, -8: 6,
                  4: 10, 8: 24}[I]
        k = pow(I, -1, p)
        t = trace_table(1, 2*k, k, period+2, p)
        require(t[period:] == t[:3])
        roots = [i for i in range(period) if not t[i]]
        require(roots == {2: [8], 4: [2]}.get(I, []))
    print("J=2: all eight recurrence periods exclude odd indices.")
    cases = [(Fraction(1, 3), 71, 70, 9), (1, 47, 46, 11), (2, 71, 70, 13),
             (3, 11, 10, 0), (4, 79, 78, 8), (5, 61, 60, 0),
             (6, 13, 12, 0), (10, 19, 18, 0), (12, 31, 15, 0),
             (15, 109, 108, 0), (20, 41, 20, 0), (30, 61, 60, 0),
             (60, 73, 72, 0), (-1, 59, 58, 0), (-2, 13, 21, -8),
             (-3, 47, 46, -3), (-4, 47, 23, -4), (-5, 53, 52, -5),
             (-6, 31, 30, -8)]
    expected = [(11, 37), (22, 26), (63, 5), (8,), (70, 46), (33,), (5,),
                (1,), (15,), (92,), (25,), (43,), (27,), (18,), (11, 2),
                (25, 46), (37, 32), (15, 31), (11, 25)]
    require(len(cases) == len(expected) == 19)
    for (K, p, d, j), target in zip(cases, expected):
        q = p*p
        k = K.numerator*pow(K.denominator, -1, q) % q
        u = ppow((0, 1, 0), d, (-k, k, 0), p)
        require(u[0] and u[1:] == (0, 0))
        t = trace_table(0, k, k, d+max(1, j), q)
        roots = [i for i in range(d) if t[i] % p == 0]
        representatives = [1, j] if j else [1]
        require(roots == [x % d for x in representatives])
        if j:
            seq = {0: 3, 1: 0, 2: -2*K}
            for i in range(3, j+1):
                seq[i] = K*(seq[i-3]-seq[i-2])
            for i in range(-1, j-1, -1):
                seq[i] = Fraction(seq[i+3], K)+seq[i+1]
            require(seq[j] == 0)
        require(all(t[d+i] % p == 0 and t[d+i] != 0 for i in representatives))
        require(tuple(t[d+i]//p for i in representatives) == target)
    print("Vanishing first or inverse sum: verified all 19 trace calculations.")


if __name__ == "__main__":
    mixed_eight()
    unramified()
    rational()
    print("All exact calculations passed.")

