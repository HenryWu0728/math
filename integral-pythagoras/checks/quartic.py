"""Check the ternary residue table over F_2[r]/(r^4 + r + 1)."""
from itertools import combinations_with_replacement

if not __debug__:
    raise RuntimeError("Assertions are required")


def multiply(a, b):
    c = 0
    for _ in range(4):
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 0b10011
    return c


def square(a):
    return multiply(a, a)


def triples(t):
    for i, j in combinations_with_replacement(range(16), 2):
        k = t ^ 1 ^ i ^ j
        if k >= j and multiply(i, j) ^ multiply(i ^ j, k) == t ^ 1:
            yield i, j, k


# All nonzero residues are units. The Frobenius orbit has length four.
for x in range(1, 16):
    assert sorted(multiply(x, y) for y in range(16)) == list(range(16))
r = 2
S = {r}
for _ in range(3):
    r = square(r)
    S.add(r)
assert square(r) == 2
assert S == {2, 3, 4, 5}
assert list(triples(2)) == [(2, 6, 7), (3, 4, 4), (5, 9, 15)]
for t in sorted(S):
    ts = list(triples(t))
    assert len(ts) == 3
    assert all(min(v) >= 2 and S.intersection(v) for v in ts)
print("All four Frobenius rows over F16 verified.")
