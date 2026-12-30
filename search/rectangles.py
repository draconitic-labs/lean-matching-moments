"""Check the large rectangle formula using exact integer arithmetic."""
from collections import Counter
from itertools import product, permutations
from math import comb, factorial
from random import Random


def row_rank(rows):
    """Fraction-free row reduction over the rationals."""
    n = len(rows)
    basis = {}
    for mask in rows:
        x = [(mask >> j) & 1 for j in range(n)]
        for j in range(n):
            if x[j] == 0:
                continue
            if j not in basis:
                basis[j] = x
                break
            y = basis[j]
            x = [y[j]*a - x[j]*b for a, b in zip(x, y)]
    return len(basis)


def surplus(rows):
    n = len(rows)
    common = [(1 << n)-1]
    best = 0
    for mask in rows:
        for i in range(len(common)):
            cap = common[i] & mask
            common.append(cap)
            best = max(best, i.bit_count()+1+cap.bit_count()-n)
    return best


def direct(rows, bound):
    n = len(rows)
    # For every degree <= bound the sum of absolute coefficients is
    # at most n! n^bound. Separate Y exponents and then X exponents.
    bits = (factorial(n)*n**bound).bit_length()+1
    stride = 1 + bound*(n-1)
    out = [0]*(bound+1)
    num = 0
    for perm in permutations(range(n)):
        if not all(rows[i] & (1 << j) for i,j in enumerate(perm)):
            continue
        sign = (-1)**sum(j < i for k,i in enumerate(perm) for j in perm[k+1:])
        packed = sum(1 << (bits*(stride*i+j)) for i,j in enumerate(perm))
        num += 1
        value = sign
        for r in range(bound+1):
            out[r] += value
            if r < bound:
                value *= packed
    return next((r for r,x in enumerate(out) if x), None), num


def check(rows, counts, wide=False):
    n = len(rows)
    q = surplus(rows)
    r = row_rank(rows)
    assert q+r <= n+1
    tight = q+r == n+1
    if wide and (not tight or q < 2 or q > 4):
        return
    target = comb(q,2)
    cost = target if tight else max(0,target + n + 1 - q - r - 1) if q else 0
    actual, num = direct(rows,cost)
    if tight:
        assert num and actual == target, (rows,q,r,num,actual)
    else:
        assert actual is None or q == 0
    counts[q, 'tight' if tight else 'loose' if num else 'empty'] += 1


def main():
    for n in range(1,5):
        counts = Counter()
        for rows in product(range(1 << n),repeat=n):
            check(rows,counts)
        print(n, sum(counts.values()), sorted(counts.items()), flush=True)
    special = [63+64*i for i in range(1,7)] + [21,38,56]
    cols = [sum(((r>>j)&1)<<i for i,r in enumerate(special)) for j in range(9)]
    assert len(set(special)) == len(set(cols)) == 9
    assert row_rank(special)==7 and surplus(special)==3
    val,num=direct(special,3)
    assert num == 1944 and val == 3
    print('nine',special,cols,num,val,flush=True)
    rng = Random(3014)
    for n,rep in [(5,3000),(6,1200),(7,320),(8,31)]:
        counts = Counter()
        for _ in range(rep):
            # Plant a large rectangle, then permute both sides.
            q = rng.randint(2,4)
            a = rng.randint(q,n)
            b = n+q-a
            col = sum(1 << i for i in rng.sample(range(n),b))
            rows = [rng.randrange(1 << n) | (col if i < a else 0) for i in range(n)]
            rng.shuffle(rows)
            check(rows,counts,True)
        print(n, sum(counts.values()), sorted(counts.items()), flush=True)


if __name__ == '__main__':
    main()
