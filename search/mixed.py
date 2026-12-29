"""Exact mixed-cofactor checks. Python 3.11 or later, standard library only."""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb, factorial
from random import Random


def signed(rows, used=0, perm=(), sign=1):
    if len(perm) == len(rows):
        yield perm, sign
        return
    options = rows[len(perm)] & ~used
    while options:
        bit = options & -options
        options ^= bit
        j = bit.bit_length()-1
        yield from signed(rows, used | bit, perm+(j,), sign * (-1)**((used >> j).bit_count()))


@lru_cache(maxsize=72)
def powers(perm, W, D, bits, start):
    """All powers through D of the matching sum on rows >= start, truncated in X."""
    p = [1] + [0]*W
    table = []
    for d in range(D+1):
        table.append(p)
        if d == D:
            break
        q = [0]*(W+1)
        for i in range(start, min(len(perm), W+1)):
            for w in range(i, W+1):
                q[w] += p[w-i] << (bits*perm[i])
        p = q
    return table


def check(rows, W, require=False):
    n = len(rows)
    D = comb(n, 2)
    # The sum of absolute coefficients at each degree is <= n! n^D.
    # Evaluate Y at more than twice that bound to make zero tests exact.
    bits = (factorial(n)*n**D).bit_length()+2
    p = list(signed(rows))
    if not p:
        return 'no_matching'
    # Choose the lowest weight visible within the window. The theorem
    # accepts *any* weight. No non-cancellation heuristic is used here.
    vals = Counter()
    for perm, sign in p:
        for d, coeffs in enumerate(powers(perm, W, min(D, W), bits, 1)):
            for w, value in enumerate(coeffs):
                if value:
                    vals[w, perm[0], d] += sign*value
    live = [(w, j, d, v) for (w, j, d), v in vals.items() if v]
    if not live:
        assert not require, rows
        return check(rows, (n-1)*D, True)
    w = min(live)[0]
    terms = [(j, d, v) for cost, j, d, v in live if cost == w]
    h = min(d for j, d, v in terms)
    K = len(terms)
    bound = h + K - 1
    predicted = [sum(comb(r, d) * v << (bits*j*(r-d))
                     for j, d, v in terms if d <= r) for r in range(D+1)]
    # Expand the entire signed moment independently, without any binomial
    # transformation or separation of the first row.
    direct = [0]*(D+1)
    for perm, sign in p:
        for r, row in enumerate(powers(perm, w, D, bits, 0)):
            direct[r] += sign * row[w]
    assert predicted == direct, (rows, w, bits)
    if bound > D:
        return 'unresolved'
    first = next(i for i, c in enumerate(direct) if c)
    assert h <= first <= bound
    return w, h, K, first, K > len({j for j, d, v in terms}), len({d for j, d, v in terms}) > 1


def test():
    known = [
        ([31,28,28,31,3], 4), ([83,51,44,76,3,131,140,12], 6),
        ([3,259,268,12,48,560,704,192,18,72], 6),
        ([31,31,31,7,24], 4), ([63,15,15,19,44,48], 4),
        ([127,29,102,18,127,114,31], 4),
        ([255,224,191,224,31,125,125,255], 14),
    ]
    for rows, W in known:
        res = check(rows, W, True)
        assert isinstance(res, tuple)
        print(rows, res)
    rng = Random(139)
    for n in range(1, 8):
        ctr = Counter()
        W = comb(n, 3) if n <= 4 else 12
        choices = range(1, 1 << n)
        cases = product(choices, repeat=n) if n <= 4 else (
            rng.choices(choices, k=n) for _ in range(350))
        for rows in cases:
            res = check(rows, W, n <= 4)
            if not isinstance(res, tuple):
                ctr[str(res)] += 1
                continue
            ctr['checked'] += 1
            w, h, k, first, mixed, degrees = res
            ctr['several_degrees'] += degrees
            ctr['within_column'] += mixed
            ctr['sharp'] += (h+k-1 == first)
        print(n, dict(ctr), flush=True)
        assert not ctr['unresolved']
    # One representative ordering of each multiset of five columns
    # with a full first row. Relabeling can change the powers in Y.
    counts = Counter()
    for bits in combinations_with_replacement(range(16), 5):
        rows = [31] + [sum(((b >> i) & 1) << j for j,b in enumerate(bits))
                       for i in range(4)]
        res = check(tuple(rows), 10, True)
        if isinstance(res, tuple):
            counts['checked'] += 1
            counts['within_column'] += res[4]
            counts['several_degrees'] += res[5]
        else:
            counts[res] += 1
    print('sorted5',dict(counts))
    assert not counts['unresolved']


if __name__ == '__main__':
    test()
