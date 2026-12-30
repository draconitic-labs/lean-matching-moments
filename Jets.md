# Testing a moment by Taylor coefficients

The polynomials $F_\pi$ need not have distinct values at a useful point. Information about how they separate near that point can cost fewer degrees than there are matchings.

Choose rational polynomials $x,y,a,b,z_\pi$ in $u$ with $a\ne0$ and

$$
a z_\pi=F_\pi(x,y)+b
$$

for every matching. Call $z_\pi(0)$ its height. Fix a Taylor order $k$ and tabulate

$$
C(h,i)=[u^k]\sum_{z_\pi(0)=h}\operatorname{sgn}(\pi)(z_\pi-h)^i .
$$

Each row is zero past $i=k$. Suppose some entry is nonzero. Let $r$ be the least active column in the entire table, and let $w(h)$ be zero for a zero row or one plus the last active index in that row minus $r$. Then

$$
\operatorname{rank}(G)\le r-1+\sum_h w(h).
$$

This is `rank` in [Jet.lean](Matching/Jet.lean).

## Separating one entry

Choose a height $c$ with $w(c)>0$. Take a polynomial $P$ whose $r$-th derivative is

$$
(T-c)^{w(c)-1}\prod_{h\ne c}(T-h)^{w(h)}.
$$

The degree is the proposed bound. Of the Taylor coefficients of $P$ at the active positions of the table, precisely one survives. It is the coefficient at $c$ of index $r+w(c)-1$. This construction is formalized in [Hermite.lean](Matching/Hermite.lean).

Consequently $[u^k]\sum_\pi\operatorname{sgn}(\pi)P(z_\pi)$ is nonzero. Vanishing of the signed moments through the degree of $P$ would force that sum to vanish. Indeed the common translation preserves vanishing by binomial expansion and the common factor cancels in an integral domain.

## A statistic with few heights

Set $x=-1-u$, $y=1+u^3$ and $D=N(N-1)/2$. Take

$$
z_\pi=D-\sum_i x^i\sum_{j=0}^{\pi(i)-1}y^j.
$$

Here $a=-u^3$ and $b=-\sum_i x^i-Du^3$. Through order two,

$$
z_\pi=2H_\pi+A_\pi u+B_\pi u^2+O(u^3),
$$

where

$$
H_\pi=\sum_{i\ \mathrm{odd}}\pi(i),\qquad
A_\pi=\sum_i(-1)^{i+1}i\pi(i),\qquad
B_\pi=\sum_i(-1)^{i+1}\binom i2\pi(i).
$$

With $s=\lfloor N/2\rfloor$, $H_\pi$ lies between $\binom s2$ and $\binom s2+s(N-s)$. Thus at most $1+\lfloor N^2/4\rfloor$ heights occur. At order zero tabulate the signed number of matchings at each height. At order one use the signed sum of $A_\pi$. At order two the two columns are the signed sums of $B_\pi$ and $A_\pi^2$.

## A finite experiment

Run `sh search/parity/run.sh`. The [sampler](search/parity/all.cpp) starts with a random permutation, then samples additional edges at a common random threshold. It enumerates all matchings for each sample and computes the four integer sums above. The [second program](search/parity/check.py) independently enumerates matchings of the cases with both order-two columns active, processing the shortest rows first and counting inversions directly.

With GCC 16.2.1 and libstdc++, the 6,500,000 samples at sizes 4 through 12 gave the following counts. Repeats are included. The sequence from `std::shuffle` can depend on the standard library.

| First nonzero row in the tests | Samples |
| --- | ---: |
| Order zero | 5,506,044 |
| Order one | 831,867 |
| Order two | 103,069 |
| Still zero | 59,020 |

Both centered powers occurred in 283 of the order-two cases. Re-enumeration visited 230,522 matchings with repetitions. Three of the degree bounds exceeded $D$, all at size seven. For row masks $39,127,55,62,110,119,126$ (bit $j$ means an edge to $j$), the bound is 24 against a target of 21. But the signed third moment of $z_\pi$ has coefficient 4608 at order two. Transposing gives a first-order test with bound 11. The other two examples also passed after transposition.

The general separation theorem is in Lean. The choice of path and the experiment are separate calculations. Vanishing through order two for this path does not settle the general question.
