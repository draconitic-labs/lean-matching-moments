# A Fourier bound for graphs with few missing edges

For prime $n$, suppose each row of the $n\times n$ adjacency matrix $A$ misses at most $r$ edges and each column misses at most $c$. If $rc<n$, the [matching rank](README.md) is at most $D=\binom n2$. The stronger bound with average degree $t$ is

$$
\left\lfloor \frac{n(n-1)}{2}\log_n t \right\rfloor .
$$

Thus with 101 rows and 101 columns, ten arbitrary holes per row and column give a bound of 4935 instead of 5050. The condition requires exactly ten in each line for that numerical improvement. With at most ten in each line the bound of 5050 still holds.

## From two variables to one

Consider the integer polynomial

$$
P(q)=\det(A_{ij}q^{ij})=\sum_{\pi\in M}\operatorname{sgn}(\pi)q^{\sum_i i\pi(i)}.
$$

If all $G_m$ through $d$ vanish, $(q-1)^{d+1}$ divides $P(q)$. To see this, set $X=Y=1+u$ and add the same polynomial $n-2\sum_i(1+u)^i$ to every $F_\pi$. Binomial expansion preserves the vanishing of all the signed power sums through $d$. The translated value is

$$
u^2\sum_i \frac{(1+u)^i-1}{u}\frac{(1+u)^{\pi(i)}-1}{u}.
$$

Divide by the common factor and put $u=0$. This gives vanishing signed moments of the integers $w_\pi=\sum_i i\pi(i)$. In particular the signed sums of $\binom{w_\pi}m$ vanish through $d$. They are the coefficients of $P(1+u)$. See [Vanish.lean](Matching/Vanish.lean).

## The norm test

For any prime $p$, assume $P$ is nonzero at every primitive $p$-th root. Even when $p\ne n$, the rank is at most $d$ if

$$
t^{n(p-1)} < p^{2(d+1)},\qquad
t\ge \frac{\#\text{edges}}n,\quad n>0.
$$

Otherwise the product of $P(\zeta)$ over these roots is a nonzero integer divisible by $p^{d+1}$. Indeed the factor $(q-1)^{d+1}$ contributes this up to sign, and the product for the remaining polynomial is an integer resultant. But the squared absolute determinant at each root is at most $t^n$ by applying the arithmetic–geometric mean inequality to the eigenvalues of its Gram matrix. The two bounds contradict each other. See [NormProduct.lean](Matching/NormProduct.lean), [Energy.lean](Matching/Energy.lean) and the theorem `rank_of_test` in [Fourier.lean](Matching/Fourier.lean).

## Why the determinant survives

Take $p=n$. At any primitive root $\zeta$, write the matrix as $B-C$ where $B_{ij}=\zeta^{ij}$ and $C$ retains only the entries at missing edges. Orthogonality gives $\|Bv\|_2^2=n\|v\|_2^2$. By Cauchy–Schwarz in each row,

$$
\|Cv\|_2^2\le r\sum_i\sum_{j:A_{ij}=0}|v_j|^2\le rc\|v\|_2^2.
$$

For $rc<n$ the only vector with $Bv=Cv$ is zero. This argument actually works for arbitrary positive $n$. Primality is used when applying the norm test. The Lean matrix uses the transposed convention, which interchanges $r$ and $c$. See [Frame.lean](Matching/Frame.lean), [Mask.lean](Matching/Mask.lean) and `rank_dense` in [Fourier.lean](Matching/Fourier.lean).

## Examples checked with integers

Run `python3 search/fourier.py`. The [program](search/fourier.py) computes $P$ by adding rows in order and indexing partial determinants by the occupied columns. For each residue modulo $p$ it sums the coefficients with exponents in that residue. These sums are all equal exactly when the cyclotomic polynomial $1+q+\cdots+q^{p-1}$ divides $P$. The last step uses its irreducibility over the rationals.

In the table, blocks are consecutive intervals starting at zero. Delete all entries inside the diagonal blocks. The column headed “order” computes the order of $P$ at one, another upper bound on matching rank.

| Size | Deleted blocks | Prime | Order | Norm bound | $D$ |
| --- | --- | --- | --- | --- | --- |
| 7 | none | 7 | 21 | 21 | 21 |
| 11 | 3, 3, 3, 2 | 11 | 10 | 48 | 55 |
| 11 | 3, 3, 3, 2 | 3 | 10 | 21 | 55 |
| 12 | 4, 4, 4 | 5 | 18 | 31 | 66 |

At size 11 the prime 11 needs no calculation of $P$. The row and column bounds already guarantee nonvanishing. At size 12 the residue sums for the prime 5 are $2500,-2500,10000,-10000,0$. This is enough for the norm test even though the size is composite. The examples and logarithmic reformulation are outside Lean.
