# A few matchings among many

Write $N$ for the size of one side and $D=\binom N2$. Two sufficient tests for the [rank bound](README.md) use a positive integer $k$.

* If $4k<N$ and **one edge** belongs to between 1 and $2k+1$ perfect matchings, the rank is at most $D$.
* If $8k<N$ and **one sum** $b=\pi(0)+\pi(1)$ occurs for between 1 and $2k+1$ perfect matchings, the same bound holds.

There is no restriction on the other matchings. In the second test, any number of pairs of destinations can contribute to $b$. Both tests have versions with a wider range given a suitable prime.

## Proof

For a positive integer $a$ choose an exponent pair $u$ and set

$$
m_\pi=\operatorname{sgn}(\pi)[X^{u_1}Y^{u_2}]F_\pi^a.
$$

Suppose all nonzero $m_\pi$ equal $c$ or $-c$. Suppose there are $s$ nonzero values, counted with multiplicity, and that

$$
1\le s\le 2k+1,\quad s<p,\quad k<p,\quad p\nmid c,\quad
k(N-1)<p,\quad ap+k\le D
$$

for some prime $p$. Then one of $G_{ap},\ldots,G_{ap+k}$ is nonzero.

Indeed, reduce coefficients modulo $p$. In $F_\pi^{ap+d}$ for $0\le d\le k$, the factor $F_\pi^{ap}$ has both exponents divisible by $p$ and the factor $F_\pi^d$ has both exponents strictly below $p$. Extract all coefficients whose exponent pair has quotient $u$ upon division by $p$. The remainders give exactly the polynomial

$$
\sum_{\pi\in M}m_\pi F_\pi^d.
$$

This uses the [digit identity](Digits.md) and the fact that Frobenius fixes the prime field. If every indicated moment vanished, the two sign classes would have equal power sums through $k$ after canceling $c$. Degree zero makes their cardinalities equal as integers since both are below $p$. So each class has size at most $k$. Newton's identities recover identical monic polynomials with their respective $F_\pi$ as roots. All integers from 1 to $k$ are invertible here. But the coefficient of $X^iY^j$ recovers whether $\pi(i)=j$, even after reduction modulo $p$. No two permutations can agree, and the classes are disjoint and nonempty.

For an edge take $a=1$, $u=(i,j)$ and $c=1$. For a sum take $a=2$, $u=(1,b)$ and $c=2$. The only ordered row pairs summing to 1 are $(0,1)$ and $(1,0)$, hence the factor 2.

If $4ak<N$, Bertrand's postulate provides a prime $k(N-1)<p\le 2k(N-1)$. We have $p>2k+1$ and

$$
2(ap+k)\le 4ak(N-1)+2k\le N(N-1).
$$

The proof is in [Marker.lean](Matching/Marker.lean), [Rare.lean](Matching/Rare.lean) and [Pair.lean](Matching/Pair.lean). The Newton argument in [Sparse.lean](Matching/Sparse.lean) now accepts any integral domain in which the required positive integers remain nonzero.

## Connected examples

Here is a family where every signed count through one or two prescribed edges is zero, so the [earlier two-edge test](Digits.md) does not apply. Each allowed edge belongs to a perfect matching.

Use $a$ starts and $a$ ends, paired in order, with $a=1$ or $2$. Between them put three layers of size 2, then any number of singleton layers. Give the ends labels $0,\ldots,a-1$, then label the starts and the internal layers in order. Use the same labels for columns. The edges are as follows.

* Each start row sees its own column, every internal column and all end columns.
* Each internal row sees its own layer, all later internal layers and all ends.
* Each end row sees only its own column and its paired start column.

Three disjoint pairs of identical internal rows give the signed cancellation. Any two prescribed edges leave one pair untouched. Swapping those two images changes the sign.

Let $w$ ends choose their start column. The remaining ends and corresponding starts are forced to their own columns. At a layer of size $h$, there are $w$ available earlier rows plus the $h$ new ones. Choosing distinct predecessors for its columns gives $(w+h)!/w!$ choices and leaves $w$ rows for the next layer. Thus with internal sizes $h_i$ the total number of matchings is

$$
\sum_{w=0}^a\binom aw w!\prod_i\frac{(w+h_i)!}{w!}.
$$

The test for one end loop when $a=1$, or sum $b=1$ when $a=2$, selects exactly $w=0$. That leaves eight matchings in either case, so take $k=4$.

| $N$ | $a$ | Matchings | Least number through any allowed edge | Witness |
|---:|---:|---:|---:|---|
| 17 | 1 | 110,600 | 8 | $[X^{12}Y^{12}]G_{70}\equiv 6\pmod{67}$ |
| 33 | 2 | 325,362,449,904,776 | 1,811,939,328 | $[X^{149}Y^{149}]G_{265}\equiv 12\pmod{131}$ |

Run `python3 -B search/rare.py`. It compares 8,945 individual edge counts with direct recursion at sizes through 10, checks every allowed edge in the two larger examples by removing the forced assignments, and expands the low powers for the eight selected matchings. The displayed coefficients then follow by the digit identity. These numerical examples are checked outside Lean.
