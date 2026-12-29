"""Audit first weights and individual exponent bounds by exact expansion."""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod
from random import Random
from mixed import signed


@lru_cache(maxsize=1024)
def allocations(n, w):
    """All assignments of weight w, without using any exponent bound."""
    if n == 0:
        return [()] if w == 0 else []
    return [t + (k,) for k in range(w//n+1) for t in allocations(n-1,w-k*n)]


def first(rows, limit=None, show=False):
    perms = list(signed(rows))
    if not perms:
        return 'no_matching'
    n = len(rows)-1
    if limit is None:
        limit = comb(n+1,3)
    for w in range(limit+1):
        sums = Counter()
        terms = Counter()
        for k in allocations(n, w):
            c = Counter()
            for p, s in perms:
                c[p[0],sum(i*j for i,j in zip(k,p[1:]))] += s
            cols = set()
            d = sum(k)
            denom = prod(map(factorial, k))
            for (j, v), coeff in c.items():
                if coeff:
                    assert all(t < n-i for i,t in enumerate(k))
                    assert d <= comb(n,2)
                    cols.add(j)
                    sums[j,d,v] += coeff * (factorial(d)//denom)
            for j in cols:
                terms[j,d] += 1
            if show and cols:
                print('  ', w,k,sorted(cols))
        if not terms:
            continue
        live = {(j,d) for (j,d,v), c in sums.items() if c}
        if show:
            print('  first', w,dict(terms),'live',sorted(live))
        if not live:
            return 'cancelled'
        if len(live) > n+1:
            return 'more_than_N'
        if len({j for j,d in live}) < len(live):
            return 'within_column'
        return 'one_degree_tied' if max(terms.values()) > 1 else 'one_degree'
    raise AssertionError((rows,limit))


def main():
    examples = [
        ([32,31,28,28,31,3],8,'cancelled'),
        ([3,259,268,12,48,560,704,192,18,72],6,'within_column'),
        ([31,31,31,7,24],4,'more_than_N'),
    ]
    for rows, limit, want in examples:
        print(rows)
        got = first(rows,limit,True)
        assert got == want, got
    for n in range(1,5):
        print(n,dict(Counter(first(a) for a in product(range(1,1 << n),repeat=n))),flush=True)
    ctr = Counter()
    for bits in combinations_with_replacement(range(16),5):
        rows = [31] + [sum(((b >> i)&1) << j for j,b in enumerate(bits)) for i in range(4)]
        ctr[first(rows)] += 1
    print('sorted5',dict(ctr),flush=True)
    rng = Random(785)
    for n in range(5,9):
        ctr = Counter()
        for _ in range(750):
            rows = rng.choices(range(1,1 << n),k=n)
            ctr[first(rows)] += 1
        print(n,dict(ctr),flush=True)


if __name__ == '__main__':
    main()
