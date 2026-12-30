"""Check selected Frobenius correlations by direct signed expansion."""
from collections import Counter
from itertools import product
from math import factorial, prod
from kernels import FIRST, SECOND

TEN = (3,259,268,12,48,560,704,192,18,72)


def matching(A):
    n = len(A)
    path = []
    def rec(mask):
        if not mask:
            yield tuple(path)
            return
        for j in range(n):
            if A[len(path)] & mask & (1 << j):
                path.append(j)
                yield from rec(mask ^ (1 << j))
                path.pop()
    yield from rec((1 << n) - 1)


def parity(v):
    return (-1)**sum(x > y for i,x in enumerate(v) for y in v[i+1:])


def correlations(A, b=2):
    n = len(A)
    M = list(matching(A))
    signed = [Counter() for _ in range(b+1)]
    for w in M:
        sign = parity(w)
        for k in range(b+1):
            R = Counter((sum(I), sum(w[i] for i in I))
                        for I in product(range(n), repeat=k))
            for i,j in enumerate(w):
                for (x,y),m in R.items():
                    signed[k][i,j,x,y] += sign*m
    return M, [{u:t for u,t in c.items() if t} for c in signed]


def prime_list(n, a, b):
    D = n*(n-1)//2
    return [p for p in range(max(2, b*(n-1)+1), (D-b)//a+1)
            if all(p%r for r in range(2,p))]


def direct(M, order, x, y):
    """Truncate the ordinary multinomial recurrence at a specified monomial."""
    n = len(M[0])
    ans = 0
    for v in M:
        a = {(0,0): 1}
        for _ in range(order):
            t = Counter()
            for (r,s),weight in a.items():
                for i,j in enumerate(v):
                    if i+r <= x and j+s <= y:
                        t[i+r,j+s] += weight
            a = t
            if not t:
                break
        ans += parity(v)*a.get((x,y),0)
    return ans


def check(A):
    n = len(A)
    M,T = correlations(A)
    print("N", n, "matchings", len(M), "nonzero counts", [len(u) for u in T],flush=True)
    assert not T[0]
    b = next(i for i,t in enumerate(T) if t)
    u = T[b]
    p = next(p for p in prime_list(n,1,b) if any(t%p for t in u.values()))
    i,j,x,y = min((w for w,t in u.items() if t%p),
                  key=lambda w: (1+p*w[0]+w[2])*(1+p*w[1]+w[3]))
    c = u[i,j,x,y]
    xx,yy = p*i+x,p*j+y
    t = direct(M,p+b,xx,yy)
    assert t % p == c % p != 0
    print("prime", p, "edge", (i,j), "degree", b, "low", (x,y),
          "correlation", c, "moment", p+b, "xy", (xx,yy), "value", t,flush=True)


if __name__ == "__main__":
    for n in range(6, 101):
        assert prod(prime_list(n, 1, 1)) > factorial(n)
    for rows in [TEN, FIRST, SECOND]:
        check(rows)
