"""Independent integer checks of the first-row slice. Run with python-flint."""
from collections import Counter
from itertools import product
from math import comb
from random import Random

from flint import fmpz_mat

from two_types import predict


def usable_masks(rows):
    """For each matching destination j of row zero, erase column j."""
    n = len(rows) - 1
    masks = []
    for j in range(n+1):
        if not rows[0] >> j & 1:
            continue
        rest = [(row & ((1 << j) - 1)) | ((row >> (j + 1)) << j)
                for row in rows[1:]]
        # Independent subset test for a matching.
        states = {0}
        for row in rest:
            states = {s | (1 << i) for s in states for i in range(n)
                      if (row & ~s) >> i & 1}
        if not states:
            continue
        types = sorted(set(rest))
        if len(types) > 2:
            return []
        colors = [types.index(m) for m in rest]
        masks.append((j, colors, (types[0], types[-1])))
    return masks


def slice_prediction(N, masks):
    n = N - 1
    M = comb(n, 2)
    y = 2 + (N * 2**(M+n))**2
    terms = []
    for j, colors, blocks in masks:
        degree, weight, value, _ = predict(colors, blocks, [y**i for i in range(N) if i != j])
        terms.append((weight + degree, degree, j, (-1)**j * value))
    W = min(terms)[0]
    hits = [(d, j, v) for w, d, j, v in terms if w == W]
    result = [sum(comb(r, d) * v * y**(j*(r-d)) for d, j, v in hits if d <= r)
              for r in range(M+n+1)]
    assert any(result[M:])
    return W, y, result, hits


def actual(rows, W, y, D):
    """Signed matching powers with first-variable exponents above W discarded."""
    # Every entry uses the original column numbering.
    N = len(rows)
    dp = {0: {(0, 0): 1}}
    for i in reversed(range(N)):
        step = {}
        for mask, terms in dp.items():
            for j in range(N):
                bit = 1 << j
                if not (rows[i] & ~mask) & bit:
                    continue
                sign = (-1)**((mask & (bit-1)).bit_count())
                out = step.setdefault(mask | bit, Counter())
                for (d, w), value in terms.items():
                    if not value or (i == 0 and w != W):
                        continue
                    limit = min(D-d, (W-w)//i) if i else D-d
                    for k in range(limit+1):
                        out[d+k, w+i*k] += sign * value * comb(d+k, k) * y**(j*k)
        dp = step
    full = dp[(1 << N)-1]
    return [full[r, W] for r in range(D+1)]


def cases(N, rng):
    if N <= 4:
        yield from product(range(1, 1 << N), repeat=N)
    else:
        for _ in range(60 if N <= 6 else 12):
            # Enforce the diagonal matching.
            labels = [rng.randrange(2) for _ in range(N-1)]
            types = [rng.randrange(1 << N), rng.randrange(1 << N)]
            for i, b in enumerate(labels, 1):
                types[b] |= 1 << i
            yield [1 | rng.randrange(1 << N)] + [types[b] for b in labels]


def verify():
    rng = Random(129)
    for n in range(2, 9):
        counts = Counter()
        for rows in cases(n, rng):
            tests = usable_masks(rows)
            if not tests:
                continue
            W, y, predicted, hits = slice_prediction(n, tests)
            assert actual(rows, W, y, comb(n, 2)) == predicted
            mat = fmpz_mat([[(row >> j) & 1 for j in range(n)] for row in rows])
            counts["checked"] += 1
            counts["rank3plus"] += mat.rank() >= 3
            counts["multiple"] += len(hits) > 1
            counts["cofactor_only"] += len(set(rows[1:])) > 2
        print(n, dict(counts), flush=True)


if __name__ == "__main__":
    verify()
