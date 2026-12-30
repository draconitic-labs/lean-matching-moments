"""One-sided periodic masks. Compare three independent determinant evaluations."""
from random import Random

from fourier import determinant
from period import det, reduce_once


def values(rows, p, q, z):
    """Return the divided matrix, its scaled version and its column transform."""
    n = 2*p
    assert len(rows) == n
    assert pow(z,p,q) == 1 and z != 1
    s = [i*pow(p,-1,q) % q for i in range(p)]
    G = [[pow(z,i*j,q)*((rows[i] >> j) & 1) for i in range(n)] for j in range(p)]
    H = G + [[i*x % q for i,x in enumerate(row)] for row in G]
    L = G + [[((i-p)*x*pow(p,-1,q)) % q for i,x in enumerate(row)] for row in G]
    U = [[(s[i]*row[i]+(1-s[i])*row[i+p]) % q for i in range(p)] +
         [(row[i+p]-row[i]) % q for i in range(p)] for row in L]
    return det(H,q),det(L,q),det(U,q)


def test_small():
    rng = Random(99617)
    seen = nz = 0
    for p,q,z,tests in [(2,17,16,256),(3,31,5,1200),(5,61,9,45)]:
        for h in range(tests):
            r = h if p==2 else rng.randrange(1 << (2*p*p))
            rows = [(r >> (i*p)) & ((1<<p)-1) for i in range(2*p)]
            A = [a | (a<<p) for a in rows]
            P = determinant(A)
            for _ in range(p):
                P = reduce_once(P,p,0)
            for d in range(1,p):
                u = pow(z,d,q)
                H,L,U = values(rows,p,q,u)
                assert sum(c*pow(u,i,q) for i,c in P.items()) % q == H
                assert L == U and H == pow(p,p,q)*U % q
                nz += H!=0
                seen += 1
    print(seen, 'root tests,', nz, 'nonzero divided values')


def large(p,q,z):
    first = [(1<<p)-1-(1<<i) for i in range(p)]
    second = [(1<<p)-1-(1<<((i+1)%p)) for i in range(p)]
    rows = first + second
    assert 2*2*2 < p
    out = []
    for i in range(1,p):
        H,L,U = values(rows,p,q,pow(z,i,q))
        assert L==U and H == pow(p,p,q)*U % q
        out.append(U)
    assert any(out)
    print('size',2*p,'mod',q,'root',z,'transformed',out)


if __name__ == '__main__':
    test_small()
    large(11,23,2)
    large(13,53,10)
