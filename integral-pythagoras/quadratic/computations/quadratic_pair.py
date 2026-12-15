"""Paired-input proof in the ramified quadratic case. Only standard Python 3.9."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from split_sqrt2 import (digits, squares, binary, sq, B, add, neg,
                         energy, lower, floor1000)

if not __debug__:
    raise RuntimeError("Enable assertions")


def graph(b):
    # b is the square of the cheapest root in the paired shortening.
    delta = add((3,0),neg(b))
    def compatible(x,y):
        p,q = digits[x]
        return add(add(sq(p+1,q),sq(*digits[y])),delta) in binary
    # Modulo 16 the two square maps factor through reduction modulo 8.
    assert all((sq(a,b),sq(a+1,b)) ==
               (sq(c,d),sq(c+1,d))
               for j,(a,b) in enumerate(digits) for c,d in [digits[j%64]])
    V = [x for x in range(64) if compatible(x,x)]
    # A clique either uses no member of a group of twins, or it can
    # include every member. The group may be intersected with other
    # support conditions after the clique search.
    N = {x:frozenset(y for y in V if compatible(x,y) and compatible(y,x))
         for x in V}
    reps = {u:x for x,u in N.items()}
    groups = {i:sum(1 << x for x in V if N[x] == u) for u,i in reps.items()}
    neighbours = {i:frozenset(j for j in groups if j in N[i]) for i in groups}
    return groups,neighbours


def covering_cliques(b):
    blocks,N = graph(b)

    @lru_cache(None)
    def cover(V):
        # Return a family of cliques containing every clique as a subset.
        if not V:
            return frozenset([0])
        i = min(V,key=lambda j:(len(V & N[j]),j))
        if V <= N[i]:
            return frozenset(blocks[i] | x for x in cover(V-{i}))
        leave = cover(V-{i})
        take = frozenset(blocks[i] | x for x in cover((V & N[i])-{i}))
        return leave | take

    for mask in cover(frozenset(blocks)):
        yield mask | (mask << 64) | (mask << 128) | (mask << 192)


def check():
    family = {mask for b in sorted(squares) for mask in covering_cliques(b)}
    assert len(squares) == 24
    for W,bound,cut in [(squares,Q(21,13),5),([(0,0)],Q(117,62),6)]:
        E = min(energy(mask & B(0,1,w)) for mask,w in product(family,W))
        assert E == bound
        A = lower(next(mask & B(0,1,w) for mask,w in product(family,W)
                       if energy(mask & B(0,1,w)) == E))
        assert A > cut
        print("Initial square choices", len(W),"energy",E,
              "cost in thousandths",floor1000(A))


if __name__ == "__main__":
    check()
