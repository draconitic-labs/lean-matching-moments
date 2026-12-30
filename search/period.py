"""Independent calculations for residue-periodic masks, using Python integers."""
from math import comb, prod

def qchoose(q, i, h):
    num = prod(q**i-q**u for u in range(h))
    den = prod(q**h-q**u for u in range(h))
    v, r = divmod(num, den)
    assert r == 0
    return v

def exact():
    tests = 0
    for q in (2,3,5,-2):
        v = [[qchoose(q,i,h) for h in range(12)] for i in range(17)]
        d = [prod(q**h-q**u for u in range(h)) for h in range(12)]
        for i in range(17):
            for b in range(12):
                assert sum(v[b][h]*v[i][h]*d[h] for h in range(b+1)) == q**(b*i)
                tests += 1
    for p in (2,3,5,7):
        for l in range(13):
            for r in range(p):
                diff = [comb(r+p*i,l) for i in range(14)]
                for _ in range(l):
                    diff = [y-x for x,y in zip(diff,diff[1:])]
                assert set(diff) == {p**l}
                tests += 1
    print(tests, "power and difference identities")

def reduce_once(P, h, l):
    """Exact long division by q^h - q^l, returning the quotient."""
    a = [P.get(i,0) for i in range(1+max(P,default=-1))]
    b = {}
    for i in range(len(a)-1,h-1,-1):
        if a[i]:
            b[i-h] = a[i]
            a[i-h+l] += a[i]
    assert not any(a[:h])
    return b

def small():
    """Divide the signed polynomial from scratch, including singular blocks."""
    from fourier import determinant
    count, nonzero = 0, 0
    for p, stop in [(2,9),(3,8)]:
        for mask in range(1 << (p*p)):
            for n in range(p+1,stop+1):
                a, k = divmod(n,p)
                rows = [sum(1 << j for j in range(n)
                            if mask >> (p*(i%p)+j%p) & 1) for i in range(n)]
                P = determinant(rows)
                nonzero += bool(P)
                m = 0
                for i in range(n):
                    for u in range(i//p):
                        P = reduce_once(P,p*(i//p),p*u)
                        m += 1
                coeff = [0]*p
                for e,v in P.items():
                    coeff[e%p] += v
                def leading(s):
                    return determinant([r & ((1<<s)-1) for r in rows[:s]])
                product = {0:p**m}
                for D in [leading(p)]*a + [leading(k)]:
                    out = {}
                    for i,b in product.items():
                        for j,c in D.items():
                            l = (i+j) % p
                            out[l] = out.get(l,0) + b*c
                    product = out
                # Vanishing modulo 1+q+...+q^(p-1)
                assert len({v-product.get(i,0) for i,v in enumerate(coeff)}) == 1
                count += 1
    print(count, "quotients checked,", nonzero, "nonzero input polynomials")

def det(A, q):
    B = [row[:] for row in A]
    n = len(A)
    d = 1
    for i in range(n):
        j = next((j for j in range(i,n) if B[j][i] % q),None)
        if j is None:
            return 0
        if j != i:
            B[i],B[j] = B[j],B[i]
            d = -d
        d = d*B[i][i] % q
        inv = pow(B[i][i],-1,q)
        for j in range(i+1,n):
            h = B[j][i]*inv % q
            if h:
                for k in range(i,n):
                    B[j][k] = (B[j][k]-h*B[i][k]) % q
    return d

def test(p, a, k, q, root, ok):
    assert pow(root,p,q)==1 and root!=1 and all(q%i for i in range(2,q))
    n = a*p+k
    m = sum(j//p for j in range(n))
    assert comb(n,2) == p*m+a*comb(p,2)+comb(k,2)
    prodk = 1
    values = []
    for t in range(1,p):
        z = pow(root,t,q)
        def entry(i,j):
            return pow(z,i*j,q) if ok(i%p,j%p) else 0
        def value(u, divided=False):
            return det([[entry(i,j)*(comb(i,j//p) if divided else 1) % q
                         for i in range(u)] for j in range(u)],q)
        base, tail = value(p), value(k)
        assert value(n) == 0
        norm = value(n, True)
        assert norm == pow(p,m,q)*pow(base,a,q)*tail % q
        values.append(norm)
        prodk = prodk*tail%q
    assert 0 not in values
    if all(ok(i,j) for i in range(k) for j in range(k)):
        assert prodk**2 % q == pow(p,2*comb(k,2),q)
    print(n, p, a, k, m, q, values)

if __name__ == '__main__':
    exact()
    small()
    test(5, 7, 3, 61, 9, lambda i,j: i!=j or i<3)
    test(7, 4, 0, 43, 4, lambda i,j: (i-j)%7 not in (0,1))
    test(11, 2, 10, 23, 2, lambda i,j: i!=j)
