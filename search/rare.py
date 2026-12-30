"""Check rare-class bounds on connected matching-covered graphs.

All integers are exact. Run with python3 -B search/rare.py.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import comb, factorial, isqrt, prod


def layers(s, widths):
    """Give the ends labels 0,...,s-1 and the starts s,...,2s-1."""
    n = 2*s + sum(widths)
    ends = list(range(s))
    starts = list(range(s, 2*s))
    blocks = []
    t = 2*s
    for c in widths:
        blocks.append(list(range(t, t+c)))
        t += c
    rows = [set() for _ in range(n)]
    for i in ends:
        rows[i] = {i, i+s}
        rows[i+s] = {i+s, *range(2*s, n), *ends}
    suffix = set(ends)
    for block in reversed(blocks):
        suffix.update(block)
        for i in block:
            rows[i] = suffix.copy()
    return rows, starts, blocks, ends


def count(data, fixed=()):
    """After fixing the decisions at the ends, neighborhoods are nested."""
    rows, starts, blocks, ends = data
    total = 0
    for choices in product([0, 1], repeat=len(ends)):
        forced = set(fixed)
        for e, t, take in zip(ends, starts, choices):
            if take:
                forced.add((e, t))
            else:
                forced.update([(e, e), (t, t)])
        ri = {i for i, _ in forced}
        cj = {j for _, j in forced}
        if len(ri) != len(forced) or len(cj) != len(forced):
            continue
        if any(j not in rows[i] for i, j in forced):
            continue
        pool = [i for i in range(len(rows)) if i not in ri]
        columns = [j for block in blocks+[ends] for j in block if j not in cj]
        assert len(pool) == len(columns)
        ways = 1
        prev = set()
        for done, j in enumerate(columns):
            allowed = {i for i in pool if j in rows[i]}
            assert prev <= allowed
            ways *= max(0, len(allowed) - done)
            prev = allowed
        total += ways
    return total


def closed(s, widths):
    return sum(comb(s, w) * factorial(w) *
               prod(factorial(c+w)//factorial(w) for c in widths)
               for w in range(s+1))


def small():
    tests = 0
    for s in (1, 2):
        for m in range(6):
            for widths in product((1, 2, 3), repeat=m):
                if 2*s + sum(widths) > 10:
                    continue
                data = layers(s, widths)
                rows = data[0]

                @lru_cache(None)
                def visit(i, used):
                    if i == len(rows):
                        return 1
                    return sum(visit(i+1, used | (1 << j))
                               for j in rows[i] if not (used >> j) & 1)

                goal = count(data)
                assert visit(0, 0) == goal == closed(s, widths)
                for i, row in enumerate(rows):
                    for j in row:
                        rows[i] = {j}
                        visit.cache_clear()
                        a = visit(0, 0)
                        rows[i] = row
                        assert a == count(data, [(i, j)]) > 0
                        tests += 1
                assert count(data, [(e, e) for e in data[-1]]) == prod(map(factorial, widths))
    print("single edges checked against direct recursion", tests)


def signed_low(n, blocks, k):
    """Only the self choices at both ends are left. Expand F directly."""
    sums = [Counter() for _ in range(k+1)]
    for order in product(*(permutations(block) for block in blocks)):
        pi = list(range(n))
        for block, images in zip(blocks, order):
            for i, j in zip(block, images):
                pi[i] = j
        sign = (-1)**sum(x > y for i, x in enumerate(pi) for y in pi[i+1:])
        value = {(0, 0): sign}
        for b in range(k+1):
            sums[b].update(value)
            if b == k:
                break
            nxt = Counter()
            for (r, t), z in value.items():
                for i, j in enumerate(pi):
                    nxt[r+i, t+j] += z
            value = nxt
    return sums


def example(s, n, p):
    widths = [2, 2, 2] + [1]*(n-2*s-6)
    data = layers(s, widths)
    rows, _, blocks, ends = data
    total = count(data)
    assert total == closed(s, widths)
    through = [count(data, [(i, j)]) for i, row in enumerate(rows) for j in row]
    assert min(through) > 0 and sum(through) == total*n
    assert all(rows[i] == rows[j] for i, j in blocks[:3])
    assert count(data, [(e, e) for e in ends]) == 8
    if s == 2:
        assert {(u, v) for u in rows[0] for v in rows[1] if u+v == 1} == {(0, 1)}
        assert min(through) > n*n
    k = 4
    assert 4*s*k < n and k*(n-1) < p and s*p+k <= comb(n, 2)
    assert all(p % d for d in range(2, isqrt(p)+1))
    print("n", n, "edges", len(through), "total", total, "least through one", min(through))
    for b, terms in enumerate(signed_low(n, blocks, k)):
        hits = sorted((r, t, s*z % p) for (r, t), z in terms.items() if s*z % p)
        if hits:
            assert b == 3
            r, t, v = hits[0]
            offset = (s-1)*p
            print(f"[X^{offset+r} Y^{offset+t}] G_{s*p+b} = {v} modulo {p}")
            return
    raise AssertionError("digit witness missing")


if __name__ == "__main__":
    small()
    example(1, 17, 67)
    example(2, 33, 131)
