# When a filled rectangle determines the exact matching rank

Let $A$ be the $N$ by $N$ zero-one adjacency matrix and $r$ its ordinary rank over $\mathbb Q$. Suppose the entries of $A$ on $R\times C$ are all one and $q=|R|+|C|-N>0$. Put $D_q=\binom q2$ and let $\rho$ denote the [matching rank](README.md), with value infinity when no moment is nonzero.

Then $r\le N+1-q$ and

$$
\rho\ge D_q+(N+1-q-r),\qquad
\rho=D_q\quad\Longleftrightarrow\quad r=N+1-q.
$$

[The main Lean proof](Matching/Filled.lean#L65-L81) is `BipartiteRank.Filled.Block.exact_iff`. The [lower bound](Matching/FilledPowers.lean) also covers rank-deficient cases. Neither assertion assumes a perfect matching. Equality itself certifies that one exists.

This includes arbitrary holes outside the rectangle as long as they preserve the ordinary rank in the equality case. A rank check can certify the exact answer even when no two rows have the same neighborhood and no two columns have the same neighborhood.

## Why a rectangle forces powers

For an exponent assignment $k$ to the rows, write

$$
M(k)_{ij}=A_{ij}Y^{jk_i},\qquad
w(k)=\sum_i i k_i.
$$

The multinomial expansion in [LayerRank.lean](Matching/LayerRank.lean) says that the moment of order $d$ is

$$
G_d=\sum_{\sum k_i=d}\binom{d}{k_0,\ldots,k_{N-1}}\det M(k) X^{w(k)}.
$$

At least $q$ distinct exponents occur on $R$ in every nonsingular $M(k)$. Indeed on $R\times C$ rows with the same exponent agree. Columns outside $C$ contribute rank at most $N-|C|$, and rows outside $R$ at most $N-|R|$. Taking just one row pattern in the rectangle gives the stated rank bound for $A$.

There are at least $N-r$ positive exponents since the rows with exponent zero are independent rows of $A$. The positive exponents must include at least $q-1$ distinct values. Their sum is therefore at least $1+\cdots+(q-1)$ plus one per further positive exponent. This proves the lower bound. In degree $D_q$ any surviving assignment has positive values $1,\ldots,q-1$ exactly once each, on rows of $R$.

## Choosing a coefficient

Assume $r=N+1-q$. Scan the rows of $A$ from the last index down to the first, keeping each row independent of those already kept. Set $h_i=0$ for retained rows and give the discarded rows successive values $1,2,\ldots,q-1$ in the order they were discarded.

All discarded rows belong to $R$. Indeed the rows of $R$ span a space of dimension at most $1+N-|C|$, so all $N-|R|$ other rows are needed to reach $r$. The same argument on columns shows that a vector in the kernel of $A$ is supported on $C$.

Consider any surviving assignment at degree $D_q$. In any suffix of rows its zero rows must be independent, so they cannot outnumber the rows kept in that suffix. If the scan discarded $m$ rows there, the sum of the exponents in the suffix is at least $1+\cdots+m$, with equality for $h$. Now $w(k)$ is the sum of the sums on all proper suffixes. Tying $w(h)$ requires equality on every suffix, hence $k=h$. Once $\det M(h)\ne0$ is known, the coefficient of $X^{w(h)}$ proves the result.

## Why the determinant survives on geometric coordinates

Suppose $M(h)v=0$ with a nonzero vector of polynomials with integer coefficients. Clearing denominators allows this choice if the determinant vanishes. The retained rows imply $Av=0$, so each coefficient vector lies in the same $(q-1)$-dimensional rational kernel and $v$ vanishes outside $C$.

Consequently the nonzero polynomials $v_j$ have at most $q-1$ distinct degrees. To see this, take the coefficient vector at each such degree and for each degree choose one component with that leading degree. The resulting square submatrix is triangular with nonzero diagonal.

On the discarded rows one has

$$
\sum_{j\in C}Y^{jt}v_j=0\qquad(1\le t\le q-1).
$$

At every such $t$ at least two lines $\deg v_j+jt$ tie for the maximum. Mark the smallest maximizing index. Its degree is strictly greater than the degree of the largest maximizing index at the same time. At any later time the maximizing indices are at least that larger index, and their degrees cannot increase. Thus the marked degrees strictly decrease, and the final larger index supplies one more distinct degree. For $q=1$ any nonzero component already suffices. This forces at least $q$ degrees, a contradiction.

## A graph with no repeated neighborhoods

Use row masks $127,191,255,319,383,447,21,38,56$, with column zero in the least significant bit. The first six rows and first six columns give a filled rectangle, so $q=3$. The last three rows are independent, and their span on the first six coordinates excludes the all-ones vector. Indeed, matching the entries in columns 0, 1 and 3 forces coefficients 1, 1 and 1. The result in column 2 would be 2. The first six rows project to a three-dimensional space on the last three coordinates. The sum of rows 0 and 1 minus row 2 is one on the rectangle and zero elsewhere. Thus $r=7$ and the matching rank is 3. The graph is symmetric and has 1,944 perfect matchings.

## Check

Run `python3 search/rectangles.py`. It tests every graph through size four and the example above. It also checks 3,755 seeded examples of sizes five through eight which have equality in the ordinary rank bound and $2\le q\le 4$. The check expands signed powers directly with both polynomial coordinates packed into integers. The base exceeds twice the bound $N!N^{D_q}$ on the sum of absolute coefficients, so a nonzero polynomial cannot pack to zero.
