"""Independent finite tests using univariate elimination over auxiliary primes."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd
import argparse
import json
import platform
import sys

import flint
from flint import nmod_poly

PRIMES = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
          61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127)


def survivors(p, triples):
    """Return triples not certified at this prime. Recycle the pair polynomials."""
    x = nmod_poly([0, 1], p)

    @lru_cache(None)
    def elim(i, j):
        return (1 + x**i)**j - (-1)**(i + j) * (1 + x**j)**i

    keep = []
    for a, b, c in triples:
        u, w = elim(a, b), elim(a, c)
        g = u.gcd(w)
        if g.is_one():
            continue
        if g.gcd(elim(b, c)).is_one():
            continue
        keep.append((a, b, c))
    elim.cache_clear()
    return keep


def test(limit):
    triples = [v for v in combinations(range(1, limit+1), 3)
               if gcd(*v) == 1 and (v[0]*v[1]*v[2]) % 6 == 0]
    total = len(triples)

    def v3(n):
        s = 0
        while n % 3 == 0:
            n //= 3
            s += 1
        return s

    cases = Counter()
    for v in triples:
        orders = sorted(map(v3, v))
        if orders[1] == 0:
            cases["one divisible by three"] += 1
        elif orders[1] == orders[2]:
            cases["two with equal positive orders"] += 1
        else:
            cases["two with different positive orders"] += 1
    log = []
    for p in PRIMES:
        left = survivors(p, triples)
        log.append(dict(prime=p, certified=len(triples)-len(left),
                        remaining=len(left)))
        triples = left
        if not triples:
            break
    return dict(python=sys.version.split()[0], system=platform.platform(),
                machine=platform.machine(), python_flint=flint.__version__,
                flint=flint.__FLINT_VERSION__, max_degree=limit,
                eligible=total, by_3adic_order=cases, prime_log=log,
                uncertified=triples)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("limit", type=int, nargs="?", default=80)
    result = test(parser.parse_args().limit)
    print(json.dumps(result, indent=2))
    if result["uncertified"]:
        raise SystemExit("Some triples need a further test.")

