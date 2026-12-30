"""Exact examples for the prime-root determinant test, using only integers."""
from math import comb, isqrt


def determinant(rows):
    """Returns coefficients by exponent for det(A_ij q^(ij))."""
    n = len(rows)
    assert n <= 13 and all(0 <= r < (1 << n) for r in rows)
    level = {0: {0: 1}}
    for i, row in enumerate(rows):
        nxt = {}
        for mask, f in level.items():
            rest = row & ~mask
            while rest:
                bit = rest & -rest
                rest ^= bit
                j = bit.bit_length() - 1
                sign = (-1) ** ((mask >> (j + 1)).bit_count())
                g = nxt.setdefault(mask | bit, {})
                for w, a in f.items():
                    k = w + i * j
                    g[k] = g.get(k, 0) + sign * a
        level = nxt
    return {w: a for w, a in level.get((1 << n) - 1, {}).items() if a}


def bound(n, edges, p):
    """Smallest d with (edges/n)^(n(p-1)) < p^(2d+2)."""
    assert n <= edges <= n * n and p >= 2
    assert all(p % j for j in range(2, isqrt(p) + 1))
    k = n * (p - 1)
    left, scale = edges ** k, n ** k
    lo, hi = 0, 1
    while scale * p ** (2 * hi) <= left:
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        m = (lo + hi) // 2
        if scale * p ** (2 * m) <= left:
            lo = m
        else:
            hi = m
    return lo


def check(n, block, p, expected_order, cap):
    # If block is positive, erase the diagonal blocks of that size.
    rows = [sum(1 << j for j in range(n) if not block or j//block != i//block)
            for i in range(n)]
    edges = sum(v.bit_count() for v in rows)
    d = bound(n, edges, p)
    coeff = determinant(rows)
    residues = [0] * p
    for w, a in coeff.items():
        residues[w % p] += a
    assert len(set(residues)) > 1
    order = next(i for i in range(d + 1)
                 if sum(a * comb(w, i) for w, a in coeff.items()))
    print("n", n, "block", block, "p", p, "order", order, "bound", d,
          "D", comb(n, 2), "residues", residues)
    assert order == expected_order and d == cap and order <= d <= comb(n, 2)


if __name__ == "__main__":
    check(7, 0, 7, 21, 21)
    check(11, 3, 11, 10, 48)
    check(11, 3, 3, 10, 21)
    check(12, 4, 5, 18, 31)
    assert bound(101, 101*91, 101) == 4935
    print("n 101, exactly ten missing per row and column, bound",
          bound(101, 101*91, 101))
