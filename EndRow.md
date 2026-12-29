# An arbitrary first or last neighborhood

Take a graph of size $N=n+1$ on each side with a perfect matching. Suppose that, except for row zero, all rows have at most two different neighborhoods in total. The matching rank is at most $N(N-1)/2$. Row zero can have any neighbors. The result also holds for the last row or either endpoint column. The index restriction matters because the weights use the original indices.

An example for every $N\ge 4$ has edges from row zero to columns 0 and 1, row one to columns 1 and 2, and all remaining rows to all columns. This matrix has rational rank three. The row bound from [two types](TwoTypes.md) alone does not cover it.

The [Lean theorem](Matching/TwoMinors.lean) allows a different split into two types in every cofactor obtained by deleting row zero and any column $j$ matched to it by some perfect matching. Identical neighborhoods are compared **after** the column is removed.

## Exposing a coefficient

Take $M=\binom n2$, $B=(n+1)2^{M+n}$ and $y=B^2+2$. Specialize $Y=y$. We use the determinant expansion from [LayerRank.lean](Matching/LayerRank.lean). For an assignment $k$ of nonnegative exponents to the remaining rows $i=1,\ldots,n$, write

$$
d(k)=\sum_{i=1}^n k_i, \qquad w(k)=\sum_{i=1}^n i k_i.
$$

Let $C_j(k)$ be zero if row zero has no edge to $j$. Otherwise it is $(-1)^j$ times the determinant on the remaining rows and columns, with entries $A_{i,l}(y^l)^{k_i}$ for $l\ne j$. Column labels are preserved.

For each usable $j$, choose a surviving assignment $m_j$ of least $w$. The [power allocation argument](TwoTypes.md) works at any distinct rational column coordinates. It produces an assignment that minimizes the exponent sum on every suffix of the remaining rows. Its total degree $d_j=d(m_j)$ is at most $M$, and its weight $w_j=w(m_j)$ is the sum of those suffix sums, **including** the entire list. Any tie forces equality on every suffix, hence the assignment is unique. Unusable columns have no surviving assignment.

Put $W=\min_j w_j$. In the $X^W$ coefficient of the signed moment of order $r\ge M$, each participating column can only use $m_j$. The power on row zero is $r-d_j$. Laplace expansion and the multinomial formula now give

$$
 [X^W]G_r(X,y)=\sum_{j=0}^{n} a_j(y^j)^r\binom{r}{d_j},
 \qquad
 a_j=\frac{d_j!\,C_j(m_j)}{(y^j)^{d_j}\prod_i (m_j)_i!}
$$

for the participating columns, with $a_j=0$ otherwise. Set $d_j=0$ if there is no assignment. At least one amplitude is nonzero. The [general certificate](Matching/Slice.lean) only needs one weight allowing at most one surviving assignment per column with this degree bound and at least one overall.

## Why one of the next $n+1$ tests succeeds

For $M\le r\le M+n$ put $p_r(j)=|a_j|(y^j)^r$. Call $j$ near the maximum if $B p_r(j)\ge\max_i p_r(i)$. If the displayed sum vanishes, **two distinct indices** must be near the maximum. Indeed, for a maximizing term, the remaining $n$ terms must cover its magnitude. The binomial factors are between one and $2^{M+n}$. This is impossible if every other $p_r(j)$ is below the maximum divided by $B$.

If $i$ is near the maximum at time $r$, every near-maximum index at time $r+1$ is at least $i$. For $j<i$ we have $p_r(j)\le B p_r(i)$, while $p_{r+1}(i)=y^i p_r(i)>B p_{r+1}(j)$ since $y>B^2$.

If every test vanished, at time $M+s$ every near-maximum index would be at least $s$ by induction. At time $M+n$ only index $n$ could remain, contradicting the need for two indices. Thus some moment of order at most $M+n=\binom{n+1}2$ is nonzero.

The [separation argument](Matching/Separation.lean) is independent of the graph. [Reflection](Matching/Reflect.lean) sends $X$ to its reciprocal and introduces only a sign and common power of $X$. Transposition swaps $X$ and $Y$. These give the other [endpoint results](Matching/Endpoint.lean).

## Independent checks

Run `python search/end_row.py` with python-flint installed. The script compares the predicted coefficient at every order through $\binom N2$ with a direct integer expansion of signed matching powers. It tests all applicable graphs through size four, plus seeded examples through size eight. Of 6,235 tests, 5,657 have rational matrix rank at least three, 1,887 have more than one contributing column, and 1,152 use the more general cofactor condition.

The argument does not handle general graphs. Several assignments of different total degrees can share the leading weight within one cofactor.
