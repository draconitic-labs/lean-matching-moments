"""Examples for the test at n+1. All arithmetic here is exact."""
from itertools import permutations
from math import comb, isqrt
from fourier import bound, determinant


def residues(rows):
    p = len(rows) + 1
    a = [0]*p
    for exponent, count in determinant(rows).items():
        a[exponent % p] += count
    return a


def det_mod(matrix, m):
    """Field determinant by row reduction, using the first available pivot."""
    a = [r[:] for r in matrix]
    d = 1
    for i in range(len(a)):
        k = next((k for k in range(i, len(a)) if a[k][i] % m), None)
        if k is None:
            return 0
        if k != i:
            d = -d
            a[k], a[i] = a[i], a[k]
        d = (d*a[i][i]) % m
        inv = pow(a[i][i], -1, m)
        for k in range(i+1, len(a)):
            c = a[k][i]*inv % m
            a[k] = [(x-c*y) % m for x,y in zip(a[k],a[i])]
    return d


def prime(m):
    return m > 1 and all(m % i for i in range(2, isqrt(m)+1))


def test(n, block, m, root):
    # Remove i and its successor within each consecutive block.
    p = n+1
    assert prime(p) and prime(m) and 1 < root < m and pow(root,p,m) == 1
    assert n % block == 0 and block >= 2
    rows = [((1 << n)-1) ^ (1 << i) ^ (1 << (i-i%block+(i+1)%block)) for i in range(n)]
    live = [row.bit_count() for row in rows]
    assert live == [n-2]*n
    old = bound(n,sum(live),p)
    cap = comb(n,2)
    values = []
    for a in range(1,p):
        mat = [[pow(root,a*i*j,m) if (rows[i] >> j) & 1 else 0
                for j in range(n)] for i in range(n)]
        values.append(det_mod(mat,m))
    assert any(values)
    if n <= 12:
        counts = residues(rows)
        assert len(set(counts)) > 1
        assert all(d == sum(c*pow(root,a*k,m) for k,c in enumerate(counts)) % m
                   for a,d in enumerate(values,1))
    print(n, block, m, root, "first", values[0], "nonzero", sum(d != 0 for d in values),
          "unaugmented", old, "target", cap)
    return old


def cancellation():
    # A 4-cycle in the permutation has odd sign. Look for a pair
    # of matchings whose linear weights are the same modulo 7.
    n = 6
    a = list(range(n))
    for perm in permutations(range(n)):
        b = list(perm)
        c = b[1:4]+b[:1]+b[4:]
        if sum(i*(j-k) for i,j,k in zip(a,b,c)) % 7 == 0:
            rows = [(1 << j) | (1 << k) for j,k in zip(b,c)]
            assert not any(residues(rows))
            print("vanishing example", rows, "two matchings", b, c)
            return
    raise AssertionError("no example")


if __name__ == "__main__":
    test(6,3,29,16)
    test(10,5,23,2)
    test(12,4,53,16)
    assert 4*2**2 < 36
    assert test(36,4,149,16) > comb(36,2)
    cancellation()
