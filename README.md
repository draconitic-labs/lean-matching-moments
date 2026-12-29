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
| The complete graph has rank exactly $D$. | [Lean](Matching/Complete.lean) |
| If $1\le \lvert M\rvert\le 2d+1$, then the rank is at most $d$. In particular, the proposed bound holds through $N(N-1)+1$ matchings. | [Lean](Matching/Sparse.lean) |
| Certificates that recover small parts of the matching count imply the proposed bound. | [Lean](Matching/Certificate.lean) |
| Every graph with a perfect matching and $N\le 9$ satisfies the bound. In fact this works for **every nonempty subset of permutations** at those sizes. | [Integer checker](verify.cpp) and [tables](tables/) |

The first three rows are general theorems. The last row uses an external exhaustive computation over permutations. Its numerical tables are checked in C++, outside Lean.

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
