# Signed moments of perfect matchings

This repository studies [Vivek Pandey’s bipartite matching challenge](https://github.com/thevivekpandey/bipartite-matching-challenge/tree/07b36ecc023d667aa2698c8d31daaec145b096d5). The general question remains open here.

For a permutation $π$ of $0,\ldots,N-1$, put

$$
F_π(X,Y)=\sum_i X^iY^{π(i)},\qquad
G_m(X,Y)=\sum_{π\in M}\operatorname{sgn}(π)F_π(X,Y)^m.
$$

Here $M$ is the set of perfect matchings, encoded by their permutations. The rank is the first $m\ge0$ with $G_m\ne0$ in $\mathbb Z[X,Y]$. Write $D=N(N-1)/2$.

| Result | Verification |
| --- | --- |
| If some edge occurs in 1 to $2k+1$ perfect matchings and $4k<N$, the rank is at most $D$. A similar test uses the sum of the first two destinations. | [Proof and examples](Rare.md) and [Lean](Matching/Pair.lean) |
| If $N=2p$ with $p$ prime, repeat the first $p$ columns once. The rank bound holds if the two vertical halves of that block have at most $r,c$ holes per row and column in their intersection and $2rc<p$. | [Proof and examples](Twins.md) and [Lean](Matching/TwinRank.lean) |
| Repeat a prime-size block with at most $r,c$ holes per row and column and $rc<p$. Any number of repeats works with a complete final corner, or an almost full corner of size $p-1$ under a further bound. | [Proof and examples](Periodic.md) and [Lean](Matching/PeriodRank.lean) |
| If $N+1$ is prime, one nonzero Fourier determinant suffices. It exists with at most $h$ missing entries per row and column if $4h^2<N$. | [Proof and examples](OneLess.md) and [Lean](Matching/MinusDense.lean) |
| From ordinary rank $r$ we get a lower bound $Nq-r\binom{q+1}2$ for every $q$. A determinant with at most $2N$ rows can certify equality. | [Proof and examples](Blocks.md) and [Lean](Matching/Factors.lean) |
| One nonzero determinant modulo an integer gives the proposed bound for an individual graph. | [Test and proof](Window.md) and [Lean](Matching/Window.lean) |
| A filled rectangle with $q>0$ more rows and columns combined than $N$ gives rank $\binom q2$ exactly when the ordinary rank is $N+1-q$. | [Proof and example](Filled.md) and [Lean](Matching/Filled.lean) |
| For prime $N$, the rank is at most $D$ if at most $r$ entries are missing per row, $c$ per column and $rc<N$. A norm test also works at other sizes. | [Proof and examples](Fourier.md) and [Lean](Matching/Fourier.lean) |
| Different numbers of even and odd matchings through any prescribed pair of edges imply rank at most $D$. | [Proof](Digits.md) and [Lean](Matching/EdgePair.lean) |
| Taylor coefficients at coincident values yield a degree bound by interpolation. | [Proof and experiment](Jets.md) and [Lean](Matching/Jet.lean) |
| Two graphs reverse the comparison with the rational kernel. One can prescribe exactly which rational quadratic coefficient cancels the cubic term. | [Proof](Kernels.md) and [integer checks](search/kernels.py) |
| At any fixed weight, the least surviving degree plus the number of nonzero (column, degree) pairs minus one bounds the rank when it fits in the budget. A two-row exchange bounds every exponent of a minimum-cost assignment. | [Proof and examples](Mixed.md) and [Lean](Matching/Minimum.lean) |
| One endpoint row or column can be arbitrary when the rest on that side have at most two neighborhood types. A weaker hypothesis on the individual cofactors suffices. | [Proof](EndRow.md) and [Lean](Matching/Endpoint.lean) |
| If the ordinary rational matrix rank is at most two, the matching rank is at most $D$. This includes arbitrary pairs of row neighborhoods. | [Proof](TwoTypes.md) and [Lean](Matching/Binary.lean) |
| At most two usable destinations per row imply rank at most $\lfloor N/2\rfloor$. | [Lean](Matching/Two.lean) |
| A sufficient condition on a chain of polynomial translation systems implies the proposed bound. | [Lean](Matching/Shift.lean) |
| The complete graph has rank exactly $D$. | [Lean](Matching/Complete.lean) |
| Deleting one rectangle of edges gives an exact rank formula whenever a perfect matching remains. | [Lean](Matching/Rectangle.lean) |
| A determinant test for arbitrary groups of repeated rows gives the first nonzero moment under a block condition. | [Lean](Matching/Sweep.lean) |
| If $1\le \lvert M\rvert\le 2d+1$, then the rank is at most $d$. In particular, the proposed bound holds through $N(N-1)+1$ matchings. | [Lean](Matching/Sparse.lean) |
| Certificates that recover small parts of the matching count imply the proposed bound. | [Lean](Matching/Certificate.lean) |
| Every graph with a perfect matching and $N\le 9$ satisfies the bound. In fact this works for **every nonempty subset of permutations** at those sizes. | [Integer checker](verify.cpp) and [tables](tables/) |

The last row uses an external exhaustive computation over permutations. Its numerical tables are checked in C++, outside Lean.

## A criterion using translated polynomials

Fix a perfect matching $ρ$ and put $w_{ij}=X^iY^j$. Restrict the rows to $S$ and the columns to $ρ(S)$, keeping the original labels. For each retained column take a polynomial $P_j(Z)$ with coefficients in $\mathbb Z[X,Y]$. Consider the system

$$
\sum_{j\in ρ(S),\ E(i,j)} P_j(Z+w_{ij})=0 \qquad (i\in S).
$$

Call this system regular at $d$ if every solution of degree at most $d$ has zero coefficient of $Z^d$ in every component. **If one can add the rows in an order for which each new system is regular at its number of previous rows, the rank is at most $D$.** This is [Shift.rank_of_chain](Matching/Shift.lean). Establishing such regularity in general is open here.

To see the cost of adding row $r$, allow a blank in that row, with the other rows matched and the unused column $j$ recorded. Give the partial matching the sign it would have after filling the blank with $j$, even if that edge is absent. Let $F$ be its weight without row $r$. For each $j$ form the signed sum of $F^k$, and let $l$ be the least index with some nonzero sum. This index is at most the old rank, by taking $j=ρ(r)$.

Now take $P_j$ to be the corresponding signed sum of $(Z+F)^{l+d}$. All coefficients above $d$ vanish, and at least one coefficient at $d$ is nonzero. For any old row $i$, the translated sum vanishes by exchanging the destinations of rows $i$ and $r$. For the new row it is the signed sum of $(Z+F_π)^{l+d}$ over actual matchings of the enlarged system. If all moments through $l+d$ vanished, we would contradict regularity. Adding this row therefore costs at most $d$.

## Two destinations per row

Suppose each row uses at most two different columns across all perfect matchings. Delete unused edges. The affine case $d=1$ of the translation criterion holds for every restriction along $ρ$.

Write $P_j=a_j+b_j Z$. If $b_{ρ(i)}\ne0$, row $i$ must have a second column $k$ in the restriction. Comparing coefficients gives

$$
b_k=-b_{ρ(i)},\qquad
a_k b_k=a_{ρ(i)} b_{ρ(i)}+b_{ρ(i)}^2(w_{i,ρ(i)}-w_{i,k}).
$$

Starting at a nonzero slope, one can continue from $k$ using its matched row. The square of the slope stays fixed and nonzero. At each step the normalized change in $a_j b_j$ has coefficient sum one on the reference matching's monomials. No closed walk is possible. Finiteness rules out the initial nonzero slope. [Two.lean](Matching/Two.lean) implements the argument by maximizing this integer sum, without dividing in the polynomial ring.

To bound the rank, remove a row together with its matched column. If that row had no second destination, it can be restored at cost zero. Otherwise first remove the row matched to its second destination, then remove the original row. Restoring them in reverse order costs at most one in total. Induction gives $\lfloor N/2\rfloor$. For example, disjoint complete two-by-two blocks allow $2^{N/2}$ matchings when $N$ is even.

## One missing rectangle

Let $A$ be the adjacency matrix. If its set of zero entries is $R\times S$ and $|R|+|S|\le N$, the rank equals

$$
\binom r2+\binom{N-r}2,\qquad r=\min(|R|,|S|).
$$

For example, deleting any $3\times 5$ rectangle at $N=10$ gives $3+21=24$, down from $45$. The row and column labels in the rectangle can be scattered arbitrarily.

**A coefficient for repeated rows.** Partition the rows so that rows in the same group have identical neighborhoods. Let $h_i$ count the later rows in the same group as $i$, and put $L=\sum_i h_i$ and $w(k)=\sum_i i k_i$. The multinomial expansion gives

$$
G_m=\sum_{\sum k_i=m}
\binom m{k_0,\ldots,k_{N-1}} X^{w(k)}
\det\big(A_{ij}Y^{j k_i}\big)_{i,j}.
$$

A nonzero determinant requires distinct exponents within each group. In every suffix of the row order their sum is therefore at least the sum of the corresponding $h_i$. Thus $m\ge L$. Adding the bounds over all suffixes starting at $1,\ldots,N-1$ gives $w(k)\ge w(h)$. If $m=L$ and the weights agree, all suffix sums agree, so $k=h$. In particular

$$
[X^{w(h)}]G_L = \binom L{h_0,\ldots,h_{N-1}} \det\big(A_{ij}Y^{j h_i}\big)_{i,j}.
$$

This isolates one term with **the original two variables**. See [Staircase](Matching/Staircase.lean) and [LayerRank](Matching/LayerRank.lean).

**A determinant test.** Suppose the kernel equations imply one equation per row of the form $\sum_{j\in B_i} Y^{jh_i}v_j=0$. Assume that blocks at equal heights are disjoint, and that each block meeting an earlier block at a strictly lower height contains it. Also assume that every set of columns meets at least as many indexed blocks as its size.

Take a nonzero polynomial vector $v$ in the kernel, with support $T$. Every block meeting $T$ must have at least two indices $p<q$ tied for the largest value of $\deg v_j+jh_i$ on $B_i\cap T$. Otherwise the leading term cannot cancel. Assign $p$ to this block. No block at the same height can use $p$ again. At a higher height any block containing $p$ also contains $q$, and $q$ now scores strictly higher. Thus the assigned indices are distinct. They all lie in $T$ and none is its largest member. This contradicts the assumed block count. See [Sweep](Matching/Sweep.lean).

**Applying the test.** Transposing sends each matching to its inverse and exchanges $X,Y$, so take $|R|=r\le |S|=s$. Use the two row groups $R,R^c$. At each height below $r$ there is an equation on $S^c$ and one on all columns. Subtract to get separate blocks $S^c,S$. Higher heights have just one block on all columns. Any nonempty set confined to $S$ meets $N-r\ge s$ blocks. One confined to $S^c$ meets $N-r\ge N-s$. A set meeting both meets all $N$. Hence the determinant is nonzero, and the first possible degree $L$ is attained. See [Rectangle](Matching/Rectangle.lean).

## Why a counting certificate works

Choose a modulus $p$ and a list of tests $(m_i,x_i,y_i)$ with $0\le m_i\le D$. For each class $b$ of a partition of the permutations, seek weights $w_{i,b}$ satisfying

$$
\operatorname{sgn}(π)\sum_i w_{i,b}F_π(x_i,y_i)^{m_i}
=\mathbf 1_{π\in b}\pmod p
$$

for every permutation $π$. A single family of weights serves all graphs of this size.

Summing over $π\in M$ gives $\sum_i w_{i,b} G_{m_i}(x_i,y_i)=|M\cap b|\pmod p$. If all the moments through $D$ vanish, every class count is a multiple of $p$. The verifier requires each class to contain fewer than $p$ permutations. Every class count must then be zero, contradicting $M\ne\varnothing$. The proof uses no primality assumption. At $N=0$ or $1$ there is only one permutation and the zeroth moment suffices.

### Replay the tables

Run the following from this directory. The check uses C++17 and the standard library.

```sh
c++ -O3 -std=c++17 verify.cpp -o verify
for n in 2 3 4 5 6 7 8 9
do
    ./verify "$n" "tables/$n.txt" || exit 1
done
```

Each file gives a row count and class count, then one line per row with $m,x,y$ and one coefficient per class. Entries are residues modulo 65,521. Each line expands to eight tests, even when some points coincide. The verifier computes the vector above for every permutation and checks that exactly one entry is 1 and every other entry is 0. This defines the partition directly. No class labels, symmetry cases, ranks or pivots supplied by the search are trusted.

For $N=9$ the check visits all 362,880 permutations. The six class sizes are 64,058, 64,662, 63,956, 65,288, 64,944 and 39,972. For $2\le N\le 8$ a single class suffices. The size-nine check took about 2½ minutes on one local CPU core. All smaller sizes together took under ten seconds.

### How the search works

The eight symmetries of a permutation diagram reduce the linear system. Transposition inverts the permutation and swaps the input coordinates. Reflecting the row index replaces $x$ by $x^{-1}$ and contributes a factor $x^{(N-1)m}$, along with $(-1)^D$ from the sign. The column reflection uses $y$ in the same way. Inputs are nonzero. Summing all eight transformed tests gives a function constant on orbits.

The search takes one row per orbit, in lexicographic order of the least diagram. It assigns consecutive groups of up to 8,190 orbits to a class, since $8\cdot8190<65521$. It then solves for weights using a deterministic stream of test points and several exponents at each point. These choices are for finding the certificate. Even a different search or expansion would be sufficient if the final vector checks passed.

Regenerating the files is optional. The [search](search/make.cpp) uses the CBLAS interface of OpenBLAS. The block multiplications involve integer inputs with every dot product below $1024\cdot65521^2<2^{53}$, followed by modular reduction. Only the search uses floating point.

```sh
c++ -O3 -std=c++17 search/make.cpp -lopenblas -o make-table
OPENBLAS_NUM_THREADS=1 ./make-table 8 generated.txt
./verify 8 generated.txt
cmp generated.txt tables/8.txt
```

At size nine the system has 46,066 rows and 47,846 test columns, plus the six right-hand sides. The search at this size uses about 5 GB of memory. Replaying the certificate uses under 100 MB here.

## Lean proofs

With [Lean and Lake](https://lean-lang.org/install/) installed, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The toolchain is Lean 4.36.0. The manifest pins Mathlib. [Basic.lean](Matching/Basic.lean) defines the polynomials, the matchings and the extended-natural rank with the zeroth power included.

**Complete case.** Put $x_i=X^i$, $y_i=Y^i$. Average over a second permutation acting on the rows and expand by the multinomial theorem. Writing $A_k(x)=\det(x_i^{k_j})_{ij}$ gives

$$
N!\,G_m=\sum_{k_0+\cdots+k_{N-1}=m}
\binom{m}{k_0,\ldots,k_{N-1}} A_k(x)A_k(y).
$$

For $m<D$ every exponent vector repeats an entry, so two columns agree. At $m=D$, specialize $X=Y=2$. All products become squares, and $k_j=j$ gives a nonsingular Vandermonde matrix. This proves strict positivity there.

**Matching count.** If $G_0=0$ the two signs occur equally often, say $r$ times each. With $\lvert M\rvert\le 2d+1$ we have $r\le d$. Vanishing through $d$ makes the first $r$ power sums equal on the two sides, even after translating all values by $-F_ρ$ for one positive matching $ρ$. Newton’s identities make their products equal. The positive product vanishes. The negative one cannot, since each permutation has a different bivariate polynomial, as seen by reading its coefficient in each row.
