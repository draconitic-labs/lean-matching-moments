"""Specialize the determinant in two finite-field variables and measure
its order in t. All arithmetic is modulo P. A successful result gives an
upper bound over the integers since all factorials used are units.
"""
from math import comb, factorial, prod

P = 1000003


def cycle(m, b):
    return [[int((j//b-i//b) % m < 2) for j in range(m*b)] for i in range(m*b)]


def check(mask, rank, x=1733, y=179):
    n = len(mask)
    q, s = divmod(n, rank)
    bound = rank * comb(q, 2) + q*s
    # H[k] is coefficient k of A_ij exp(t x^i y^j). Successive
    # elimination rounds divide every remaining row by t after all
    # its constant terms are cleared. Only precision q+1 is needed.
    h = [mask]
    u = [pow(x, i, P) for i in range(n)]
    v = [pow(y, j, P) for j in range(n)]
    for k in range(1, q+1):
        c = pow(k, -1, P)
        h.append([[a * u[i] * v[j] * c % P for j, a in enumerate(row)]
                  for i, row in enumerate(h[-1])])
    order = 0
    lead = 1
    for k in range(q+1):
        while h[0]:
            pos = next(((i, j) for i, row in enumerate(h[0])
                        for j, a in enumerate(row) if a), None)
            if pos is None:
                break
            r, c = pos
            if (r+c) % 2:
                lead = -lead
            lead = lead * h[0][r][c] % P
            pivot = [a.pop(r) for a in h]
            col = [[row.pop(c) for row in a] for a in h]
            den = [row.pop(c) for row in pivot]
            inv = pow(den[0], -1, P)
            for i in range(len(h[0])):
                mult = []
                for d, a in enumerate(h):
                    t = (col[d][i] - sum(z * den[d-l] for l, z in enumerate(mult))) * inv % P
                    mult.append(t)
                    for l, z in enumerate(mult):
                        if z:
                            a[i] = [(p-z*b) % P for p,b in zip(a[i],pivot[d-l])]
        if not h[0]:
            assert order == bound
            return order, lead
        order += len(h[0])
        h.pop(0)
    raise ValueError("No certificate at these coordinates")



def det_mod(a):
    a = [row[:] for row in a]
    d = 1
    for i, row in enumerate(a):
        j = next((u for u in range(i, len(a)) if a[u][i] % P), None)
        if j is None:
            return 0
        if j != i:
            a[i], a[j] = a[j], a[i]
            d = -d
        row = a[i]
        d = d * row[i] % P
        inv = pow(row[i], -1, P)
        for v in a[i+1:]:
            f = v[i]*inv % P
            if f:
                v[i:] = [(z-f*t) % P for z,t in zip(v[i:],row[i:])]
    return d


def border(m, b, x=1733, y=179):
    a = cycle(m,b)
    n = m*b
    r = m - (m%2 == 0)
    q, s = divmod(n,r)
    u = [[int(i//b == h) if i//b < r else (-1)**h for h in range(r)] for i in range(n)]
    v = a[0:r*b:b]
    assert a == [[sum(w*z for w,z in zip(row,col)) for col in zip(*v)] for row in u]
    mask = [[z*pow(x,i*q,P)*pow(y,j*q,P) % P for j,z in enumerate(row)]
            + [z*pow(x,i*k,P) % P for k in range(q) for z in u[i]] for i,row in enumerate(a)]
    mask += [[-z*pow(y,j*k,P) % P for j,z in enumerate(row)]+[0]*(q*r)
             for k in range(q) for row in v]
    d = det_mod(mask)
    # Compare the leading coefficient in exp(t) normalization.
    scale = (factorial(q)**s * prod(factorial(k)**r for k in range(q))) % P
    return n+r*q, d, d*pow(scale,-1,P) % P

if __name__ == "__main__":
    count = 0
    for m in range(2, 13):
        for b in range(1, 1+min(12, 36//m)):
            a = cycle(m, b)
            o, c = check(a, m - (m%2 == 0))
            size, d, scaled = border(m, b)
            assert c == scaled and d != 0
            if (m, b) in [(6, 3), (4, 5), (8, 4), (3, 8), (2, 10)]:
                print(m, b, o, c, size, d, flush=True)
            count += 1
    print(count, "cyclic block examples passed")
