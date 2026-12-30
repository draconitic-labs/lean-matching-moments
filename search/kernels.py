"""Two 14 by 14 examples separating the exponential and rational kernels."""
from collections import Counter
from functools import lru_cache
from math import comb

FIRST = (12361,2510,1486,1023,4168,8264,2047,462,2510,72,68,258,17,33)
SECOND = FIRST[:4] + (4184,) + FIRST[5:]


def determinant(rows, weights, bound):
    """Compute factorial-scaled coefficients by Laplace expansion."""
    n = len(rows)
    order = sorted(range(n), key=lambda i: rows[i].bit_count())
    inversions = sum(i > j for s, i in enumerate(order) for j in order[s+1:])

    @lru_cache(None)
    def rec(cols):
        if not cols:
            return 1, {(0,0,0): (-1)**inversions}
        i = order[n-cols.bit_count()]
        out = Counter()
        total = 0
        for j in range(n):
            if not (rows[i] & cols) >> j & 1:
                continue
            count, sub = rec(cols ^ (1 << j))
            total += count
            sign = (-1)**((cols & ((1<<j)-1)).bit_count())
            for (k, x, y), value in sub.items():
                for a in range(bound-k+1):
                    out[k+a, x+a*i, y+a*j] += sign*comb(k+a,k)*weights[a]*value
        return total, {u: v for u,v in out.items() if v}
    ans = rec((1 << n)-1)
    rec.cache_clear()
    return ans


def product(a,b):
    out = Counter()
    for i, u in a.items():
        for j, v in b.items():
            out[i+j] += u*v
    return {i:v for i,v in out.items() if v}


def graph(p, q=1, small=False):
    """Build the graph with scalar p/q. In small mode use p=1 or p=2."""
    assert p and q > 0
    n = 14 if small else 14 + abs(p)*(q+1)
    rows = [0]*n
    core = (1,2,3,6,7,8)
    active = (0,4,5,9)
    for i in core:
        rows[i] = sum(1 << j for j in core)

    def pair(i,j):
        rows[i] |= 1 << j
        rows[j] |= 1 << i

    for i in active:
        for j in (3,6):
            pair(i,j)
    for i, lower in enumerate(((2,6),(1,8),(0,4),(0,5)), 10):
        for j in lower:
            pair(i,j)
    if small:
        assert q == 1 and p in (1,2)
        for i in active[:p]:
            pair(i,i)
    else:
        for h in range(14,n,q+1):
            for i in range(h+1,h+q+1):
                pair(h,i)
                pair(i,i)
            rows[0] |= 1 << h
            rows[h] |= 1 << (0 if p > 0 else 4)
    return tuple(rows)


def factor():
    f = {2:1, 3:1, 6:-1, 7:-1}
    g = {1:1, 8:-1}
    a = {3:1, 6:-1}
    q = {0:-1, 4:1, 5:1, 9:-1}
    p = Counter(product(g, {2*i:v for i,v in f.items()}))
    p.subtract(product(f, {2*i:v for i,v in g.items()}))
    p = {i:v for i,v in p.items() if v}
    assert p == product(product(g,a),q)
    return p


def check_third(rows, s, denom=1):
    """Recover the entire coefficient for arbitrary F''(0), F'''(0)."""
    # With F(0) = F'(0) = 1 the third coefficient is affine in these
    # two variables. Testing at (0,0), (1,0) and (0,1) suffices.
    poly = factor()
    for a,b in ((0,0),(1,0),(0,1)):
        count, data = determinant(rows, [1,1,a,b], 3)
        assert count
        coeff = 3*(2*denom - s*a)
        target = {(3,x,y):coeff*u*v for x,u in poly.items()
                  for y,v in poly.items() if coeff}
        assert data == target


def check():
    for r, rows in enumerate((FIRST, SECOND), start=1):
        assert graph(r, small=True) == rows
        check_third(rows,r)
        for name, weights in (("exponential",[1,1,1,1,1]),
                              ("rational",[1,1,2,6,24])):
            count, d = determinant(rows, weights, 4)
            assert count == 288 + 216*r and d
            order = min(k for k,x,y in d)
            least = min(u for u in d if u[0] == order)
            assert order == 3 + (r*weights[2] == 2)
            assert least == (order,4,4)
            assert d[least] == {(1,3):3, (1,4):-24, (2,3):-6, (2,4):-12}[r,order]
            print(r, name, "matchings", count, "order", order, "coefficient", least, d[least])
    for p,q in ((1,1),(-1,1),(2,1),(-1,2),(1,3),(-2,3),(3,2)):
        rows = graph(p,q)
        check_third(rows, (-q)**abs(p)*p//q, (-q)**abs(p))
        print("rational parameter",p,q,"size",len(rows),"passed")


if __name__ == "__main__":
    check()
