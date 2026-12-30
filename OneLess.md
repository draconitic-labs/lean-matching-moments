# Matching rank one below a prime

Let $n+1=p$ be prime, $D=n(n-1)/2$, and $A$ a zero-one matrix of size $n$. Let $M(z)$ have entries $A_{ij} z^{ij}$, with indices starting at zero.

1. **Nonvanishing test.** If $\det M(z)\ne0$ at one primitive $p$th root of unity, then the matching rank is at most $D$.
2. **Dense graphs.** The test succeeds whenever each row and column has at most $h$ holes and $4h^2<n$.

The proof uses every conjugate of the determinant. The extra row in the energy estimate compensates for the one missing Fourier coordinate.

## A bound on the product

From [the reduction to one variable](Fourier.md), failure of the rank bound implies

$$
(T-1)^{D+1} \mid \det M(T)\qquad\text{in }\mathbb Z[T].
$$

If the determinant survives at one primitive root, it survives at all by irreducibility of the cyclotomic polynomial. Its product over those roots is then a nonzero integer divisible by $p^{D+1}$. We will bound the absolute value by $p^D$.

Work with columns indexed by $i$ and rows by $j$, transposing if necessary. Fix a primitive root $z$ and let $w$ be the row $(1,z,\ldots,z^{n-1})$. Consider the positive semidefinite Gram matrix

$$
G=M^*(I+w^*w)M,\qquad \det G=p|\det M|^2 .
$$

The determinant identity follows from $\det(I+w^*w)=1+ww^*=p$. A column supported on $S$ with $d=|S|$ contributes

$$
d+\left|\sum_{j\in S} z^{(i+1)j}\right|^2
$$

to the trace of $G$. As $z$ varies over the primitive roots, so does $z^{i+1}$. The sum of the squared terms is $pd-d^2$, by Fourier orthogonality after dropping the trivial root. The average contribution is therefore

$$
d+\frac{d(p-d)}n=p-\frac{(n-d)(n-d+1)}n\le p .
$$

The geometric mean of all $n^2$ eigenvalues across the $n$ conjugates is at most $p$. Consequently

$$
p^n\prod_z|\det M(z)|^2=\prod_z\det G(z)\le p^{n^2},
$$

which gives the required upper bound.

The test is proved in [MinusAverage.lean](Matching/MinusAverage.lean) using the [Gram determinant estimate](Matching/MinusEnergy.lean) and [average trace](Matching/MinusRoots.lean).

## Excluding simultaneous singularity

For the rest of the proof use indices $1,\ldots,n$. This shift multiplies rows and columns by nonzero phases. Write $F=(z^{ij})$ in the new indices and let $E$ retain the entries of $F$ at holes of $A$, with zero elsewhere. Thus we want $F-E$ nonsingular for some $z$.

Suppose it is singular for every primitive root. Fix one such root for now. For every vector $v$ we have

$$
\|Fv\|^2=p\|v\|^2-\left|\sum_i v_i\right|^2,\qquad
\|Ev\|^2\le h^2\|v\|^2.
$$

The first identity restores the missing row and column of the Fourier transform. For the second, apply Cauchy–Schwarz within each row and use the column bound to sum. A nonzero vector with $Fv=Ev$ must therefore have nonzero coordinate sum. Scale it to $v=\mathbf1+u$ with $\sum_i u_i=0$. Put

$$
L=\|E\mathbf1\|^2,\quad R=\|E^\top\mathbf1\|^2,\quad b=\mathbf1^\top E\mathbf1 .
$$

We obtain

$$
n+p\|u\|^2=\|Fv\|^2=\|Ev\|^2\le 2L+2h^2\|u\|^2 .
$$

Since $p>4h^2$, this gives $n/2+h^2\|u\|^2\le L$. Every column sum of $F$ is $-1$, so $n+b=-\mathbf1^\top Eu$. Another application of Cauchy–Schwarz gives

$$
2h(n+\operatorname{Re} b)\le R+h^2\|u\|^2,
\qquad
2h(n+\operatorname{Re} b)+n/2\le L+R .
$$

Now sum over the $n$ primitive roots. Each hole contributes $-1$ to $\sum_z b$ since $p$ divides neither index. Thus $\sum_z\operatorname{Re} b\ge-nh$. By the same orthogonality calculation as before, a row or column containing $d\le h$ holes contributes $d(p-d)\le nh$ to the respective sum of squared norms. Hence

$$
2h(n^2-nh)+n^2/2\le 2n^2h.
$$

This implies $n\le 4h^2$, a contradiction.

The formal proof consists of the [Fourier restriction](Matching/MinusPhase.lean), [null-vector estimate](Matching/MinusDefect.lean), [sum over roots](Matching/MinusSum.lean) and [final theorem](Matching/MinusDense.lean).

## Checks

Run `python3 -B search/one_less.py`. For $n=36$, erase two entries in each row, the diagonal and the next position within a block of four, cyclically. The previous single-root magnitude estimate at $p=37$ gives 632, while the target is 630. The new dense theorem applies. As an independent check, at $z=16$ in the field of 149 elements the determinant is 101. The element $16$ has order 37. The determinant is nonzero at all 36 primitive roots in that field. For sizes 6, 10 and 12 the program also checks every evaluation by direct signed counting of permutations grouped by weight modulo $p$.

The nonvanishing hypothesis matters. With row masks `[3,6,20,17,8,32]` (bit $j$ marks column $j$), the two permutations $[0,1,2,4,3,5]$ and $[1,2,4,0,3,5]$ have opposite signs and their weights differ by seven. The determinant vanishes at every seventh root, although the first signed moment is nonzero.
