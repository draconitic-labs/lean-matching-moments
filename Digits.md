# Detecting two prescribed edges

Fix any two edges $(i,j)$ and $(k,l)$. If different numbers of even and odd perfect matchings contain both, the [rank](README.md) is at most $D=\binom N2$. The edges may coincide.

Write $[u]$ for the coefficient at a pair of exponents $u$. For a prime $p>b(N-1)$ and both coordinates of $v$ less than $p$,

$$
[pu+v]G_{ap+b}
\equiv\sum_{\pi\in M}\operatorname{sgn}(\pi)
\big([u]F_\pi^a\big)\big([v]F_\pi^b\big)\pmod p .
$$

Over the prime field the $p$-th power of $F_\pi^a$ multiplies every exponent by $p$ and preserves each coefficient. The exponents in $F_\pi^b$ are strictly below $p$ in both coordinates, so the two factors contributing to that coefficient have prescribed exponents. See `split_moment` and `rank_of_prime` in [Digits.lean](Matching/Digits.lean).

Put $a=b=1$, $u=(i,j)$ and $v=(k,l)$. Each coefficient on the right is an indicator. Let $h$ be the absolute value of this signed count. It remains to choose a prime $N\le p<D$ missing the positive integer $h$. Then the nonzero coefficient is in $G_{p+1}$, within the budget.

## Why a usable prime exists

For $N\ge6$ it suffices that $h\le N!$. The proof in [PrimeWindow.lean](Matching/PrimeWindow.lean) covers $6$ to $29$ in five blocks. For a block $[l,r]$ it multiplies a subset of the primes in $[r,\binom l2)$ and checks that the product exceeds $r!$.

For $N\ge30$, put $d=D-1$ and $L(m)=\operatorname{lcm}(1,\ldots,m)$. If every prime in the window divided $h$, then

$$
L(d)\mid L(N)^3 h.
$$

Indeed, a prime larger than $N$ cannot occur squared, since $d<N^2$. For a smaller prime, including $N$ itself if prime, let $e\ge1$ be its maximum exponent up to $N$. Its exponent up to $d$ is at most $2e+1\le3e$. But $L(d)\ge2^d$ by the Chebyshev bound in Mathlib, and $2^d>(N!)^4$ by induction from $N=30$. This contradicts $L(N)\le N!$.

If $G_1$ is nonzero the rank is already at most one for $N=4,5$. Otherwise the signed count through the first edge is zero. Both the matchings using and those avoiding the second edge within that set number at least $h$. Thus $2h\le(N-1)!$. At size four choose 5. At size five at least one of 5 and 7 works. At smaller sizes the [matching count bound](Matching/Sparse.lean) suffices. The full theorem is `pair_rank` in [EdgePair.lean](Matching/EdgePair.lean).

## Checks by direct expansion

Run `python3 search/digits.py`. The [script](search/digits.py) enumerates all matchings and separately computes one coefficient of a high power by the ordinary multiplication recurrence. All three examples have zero signed count for every single edge.

| Size | Matchings | First edge | Second edge | Signed count | Prime | Moment | Exponent | Coefficient |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 10 | 8 | (0,0) | (6,6) | −1 | 11 | 12 | (6,6) | 120 |
| 14 | 504 | (1,1) | (2,2) | −1 | 17 | 18 | (19,19) | −157667742 |
| 14 | 720 | (1,1) | (2,2) | −2 | 17 | 18 | (19,19) | −157667760 |

The last two graphs are the [kernel examples](Kernels.md). This test can miss even a complete graph. With at least four rows, prescribing two edges still leaves a sign-reversing swap on the other rows.
