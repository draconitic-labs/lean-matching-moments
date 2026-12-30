# Repeated prime blocks

A graph has $n=pa+k$ vertices on each side, where $p$ is prime and $0\le k\le p$. Its edges repeat a $p\times p$ zero-one matrix $B$ in both directions,

$$
 A_{ij}=B_{i\bmod p,j\bmod p}\qquad (0\le i,j<n).
$$

Suppose that $B$ has at most $r$ missing entries in any row and $c$ in any column, with $rc<p$. If the first $k$ rows and columns of $B$ form a filled square, the [matching rank](README.md) is at most $D_n=\binom n2$. This holds for **arbitrarily many periods** $a$. For $k=0$ the corner condition is empty.

For $k=p-1$, the corner may instead have at most $h$ holes in any row or column with $4h^2<k$. These are `rank_dense_tile` and `rank_almost` in [PeriodRank.lean](Matching/PeriodRank.lean). Neither theorem needs a separate assumption about a perfect matching.

For example, take $p=7$ and erase the cells with $i-j$ congruent to zero or one modulo seven. At any size $7a$ we have $r=c=2$ in a single period. Each row of the full graph misses $2a$ entries. The direct Fourier determinant at order seven is zero for every $a>1$ because rows repeat. The calculation below finds a nonzero determinant after division.

## What to divide out

Write $b_j=\lfloor j/p\rfloor$, $s_j=j\bmod p$ and $m=\sum_{j<n}b_j$. Transpose the ordinary matrix so that row $j$ and column $i$ have entry $A_{ij}x^{ij}$. Its determinant $P(x)$ is unchanged. Set $t=x^p$ and define

$$
 d_b(t)=\prod_{u=0}^{b-1}t^u(t^{u+1}-1)
       =\prod_{u=0}^{b-1}(t^b-t^u).
$$

The equality follows by collecting powers of $t$ and reversing the list of differences. We will divide $P(x)$ by $\prod_{j<n} d_{b_j}(t)$. This removes exactly $m$ powers of $x-1$ from any nonzero $P$, since each factor $x^{p(u+1)}-1$ has a simple zero there.

For the division over the integers, define $Q(i,h)$ by $Q(i,0)=1$, $Q(0,h+1)=0$ and

$$
 Q(i+1,h+1)=t^{h+1}Q(i,h+1)+Q(i,h).
$$

These Gaussian binomial polynomials satisfy

$$
 (t^i-t^h)Q(i,h)=t^h(t^{h+1}-1)Q(i,h+1).
$$

Induction on $i$ proves this identity. Multiplying by $t^i$ and using it at each step gives the following expansion by induction on $b$,

$$
 (t^i)^b=\sum_{h=0}^b Q(b,h)d_h(t)Q(i,h).
$$

For fixed $s_j$ this is a lower triangular change of rows with diagonal $d_{b_j}(t)$. Therefore the integral quotient $H(x)$ is the determinant of the matrix

$$
 U_{ji}=B_{s_i,s_j}\, x^{i s_j} Q(i,b_j).
$$

See the [expansion](Matching/PeriodChoose.lean), [indexing by residue](Matching/PeriodGrid.lean), [matrix product](Matching/PeriodLayer.lean) and [cancellation at one](Matching/PeriodDivisor.lean).

## Evaluating the quotient

Let $z$ be a primitive $p$-th root of unity and put

$$
 T_u(z)=\det(B_{ij} z^{ij})_{0\le i,j<u},\qquad T_0=1.
$$

Now $t=1$, so $Q(i,l)=\binom il$. In each residue class replace column $s+pb$ by the $b$-th forward difference, starting at $s$ with step $p$. This simultaneous triangular column operation has determinant one. For the polynomial $\binom il$ the difference of order $b$ vanishes for $b>l$ and equals $p^l$ for $b=l$.

This leaves a block lower triangular matrix. The diagonal block at level $b$ is the transpose of the matrix defining $T_p(z)$ multiplied by $p^b$, truncated to size $k$ in the last level. Consequently

$$
 H(z)=p^m T_p(z)^a T_k(z).
$$

The formal [difference identities](Matching/PeriodSteps.lean) and [block determinant](Matching/PeriodBlocks.lean) also cover empty final blocks.

## The degree budget

Suppose $T_p$ and $T_k$ are both nonzero at one primitive $p$-th root. Assume

$$
 \prod_{z}|T_k(z)|\le p^{D_k},
$$

where products range over all primitive roots of order $p$. For a filled corner this is equality. Each Vandermonde difference $z^j-z^i$ contributes $p$ to the product of absolute values, since taking the power $j-i$ permutes the roots and $\Phi_p(1)=p$. The [corner proof](Matching/PeriodCorner.lean) handles all $k\le p$. For $k=p-1$ the [averaged bound](OneLess.md) works for any corner. For the full period, Hadamard's inequality gives $\prod_z |T_p(z)|\le p^{D_p}$.

Putting these bounds together gives

$$
 \prod_z |H(z)|\le p^{m(p-1)+aD_p+D_k}=p^{D_n-m}.
$$

Here $D_n=pm+aD_p+D_k$, obtained by adding one block at a time. If all signed moments through $D_n$ vanished, the [specialization at one](Fourier.md) would give $(x-1)^{D_n+1}\mid P(x)$ and hence $(x-1)^{D_n-m+1}\mid H(x)$. The product of $H(z)$ over the primitive roots would then be a nonzero integer multiple of $p^{D_n-m+1}$, a contradiction.

This proves `rank_of_corner`. The row and column conditions in the first paragraph guarantee the two nonvanishing tests by [Fourier orthogonality](Fourier.md) and, in the almost full case, the [one-less estimate](OneLess.md). See [the product bounds](Matching/PeriodBounds.lean) and [the conclusion](Matching/PeriodRank.lean).

## Integer checks

Run `python3 -B search/period.py`. The [program](search/period.py) checks 1,037 identities and performs polynomial division for all masks of period two through size nine and period three through size eight, starting just above one period. Of the 2,672 input polynomials, 958 are nonzero. In each case it compares the quotient modulo $\Phi_p$ with the formula for $H$ above.

It also checks three larger examples over prime fields. Each row gives the first value of $H$ and the number of nonzero values among all $p-1$ primitive roots. All three original determinants are zero at every test root.

| $n$ | $p$ | $a$ | $k$ | Missing cells in $B$ | Modulus | First root | $H$ | Nonzero values |
|---|---|---|---|---|---|---|---|---|
|38|5|7|3|$(3,3)$ and $(4,4)$|61|9|42|4|
|28|7|4|0|$i-j\equiv 0,1\pmod 7$|43|4|11|6|
|32|11|2|10|diagonal|23|2|19|10|

Reduction modulo a prime can introduce extra zeros. For example, at size 38 some values vanish modulo 41. The characteristic-zero theorem uses the norm and nonvanishing over $\mathbb C$. These computations are independent checks outside Lean.
