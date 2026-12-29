"""Exact checks for the two-type determinant bound. Requires python-flint."""
from collections import Counter
from itertools import product
from math import comb, factorial, prod
from random import Random

from flint import fmpz_mat


def predict(colors, masks, points=None):
    n = len(colors)
    counts = [colors.count(b) for b in (0, 1)]
    if points is None:
        points = [2**j for j in range(n)]
    vectors = [
        [[points[j]**k if (m >> j) & 1 else 0 for j in range(n)]
         for k in range(n)] for m in masks
    ]

    def independent(a, b):
        return fmpz_mat(vectors[0][:a] + vectors[1][:b]).rank() == a+b

    cuts = counts
    if not independent(*counts):
        _, a, b = min((i+j, i, j)
                      for i in range(1, counts[0]+1)
                      for j in range(1, counts[1]+1)
                      if not independent(i, j))
        cuts = [a-1, b-1]

    private = [0, 0]
    shared = 0
    powers = [0]*n
    for i in reversed(range(n)):
        b = colors[i]
        if private[b] < cuts[b]:
            powers[i] = private[b]
            private[b] += 1
        else:
            powers[i] = cuts[b]+shared
            shared += 1

    rows = [vectors[b][k] for b, k in zip(colors, powers)]
    det = int(fmpz_mat(rows).det())
    degree = sum(powers)
    weight = sum(i*k for i, k in enumerate(powers))
    extra = (counts[0]-cuts[0])*(counts[1]-cuts[1])
    assert det and degree == sum(comb(p, 2) for p in counts)+extra <= comb(n, 2)
    mult = factorial(degree)//prod(factorial(k) for k in powers)
    return degree, weight, det*mult, extra


def direct(colors, masks, degree, weight):
    """Expand signed powers by adjoining one edge, with no determinant."""
    n = len(colors)
    dp = {0: [Counter({0: 1})] + [Counter() for _ in range(degree)]}
    for i, b in enumerate(colors):
        new = {}
        for used, rows in dp.items():
            available = masks[b] & ~used
            while available:
                j = (available & -available).bit_length()-1
                available -= 1 << j
                sign = (-1)**((used >> j).bit_count())
                key = used | (1 << j)
                if key not in new:
                    new[key] = [Counter() for _ in range(degree+1)]
                out = new[key]
                for a, poly in enumerate(rows):
                    for u, v in poly.items():
                        if v == 0:
                            continue
                        for g in range(a, degree+1):
                            out[g][u+(g-a)*i] += sign*comb(g, a)*(v << (j*(g-a)))
        dp = new
    result = dp[(1 << n)-1]
    assert not any(v for poly in result[:degree] for v in poly.values())
    assert min(u for u, v in result[degree].items() if v) == weight
    return result[degree][weight]


def cases(n, rng):
    full = (1 << n)-1
    if n <= 5:
        for a in range(1, full+1):
            for b in range(a, full+1):
                if a | b != full:
                    continue
                for colors in product(range(2), repeat=n):
                    if (colors.count(0) <= a.bit_count()
                            and colors.count(1) <= b.bit_count()):
                        yield colors, [a, b]
    else:
        for _ in range(180 if n < 8 else 24):
            a = rng.randint(1, full)
            b = rng.randint(1, full) | (full ^ a)
            colors = [0]*rng.randint(n-b.bit_count(), a.bit_count())
            colors += [1]*(n-len(colors))
            rng.shuffle(colors)
            yield colors, [a, b]
        if n == 6:
            yield [0, 0, 0, 1, 1, 1], [45, 51]


def verify():
    rng = Random(771)
    for n in range(1, 10):
        histogram = Counter()
        for colors, masks in cases(n, rng):
            d, w, value, extra = predict(colors, masks)
            assert direct(colors, masks, d, w) == value
            histogram[extra] += 1
        print(n, sum(histogram.values()), sorted(histogram.items()), flush=True)


if __name__ == "__main__":
    verify()
