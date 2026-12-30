# A finite determinant test for matching rank

For a graph with $n$ vertices on each side write $D=n(n-1)/2$ and choose a permutation $\pi$ of $0,\ldots,n-1$. A natural choice is a perfect matching. The implication below works for **any** permutation.

Choose integers $x,y$. Take the square matrix with row indices $(i,m)$ for $\pi(i)\le m\le D$ and column indices $(j,l)$ for $0\le l\le D-j$. Its size is $n(D+1)-D$. The entry is

$$
W_{im,jl}=
\begin{cases}
\binom{m}{l}(x^i y^j)^{m-l} & \text{if }A_{ij}=1\text{ and }l\le m,\\
0 & \text{otherwise}.
\end{cases}
$$

**If the determinant is nonzero modulo any integer greater than one, the matching rank is at most $D$.** The [Lean theorem](Matching/Window.lean#L120) also works after mapping the integer entries into any commutative ring. It uses a padded matrix to keep one index type. For each omitted row $(i,m)$ insert the coordinate row for column $(\pi(i),D-m)$. These columns are exactly the omitted columns of $W$. Expansion along the inserted rows gives the same determinant up to sign.

## Why the test works

A nonzero image of the determinant implies the integer determinant is nonzero. We can therefore solve the corresponding rational system. Introduce

$$
F_{ij}(t)=A_{ij}\exp(t x^i y^j).
$$

Given an output column $a$, ask for polynomials $C_{ja}(t)=\sum_{l=0}^D c_{ja,l} t^l/l!$ with $c_{ja,l}=0$ for $l>D-j$. For each $i$ and $\pi(i)\le m\le D$, prescribe

$$
[t^m](FC)_{ia}=\begin{cases}
1 & \text{if }i=a\text{ and }m=\pi(i),\\
0 & \text{otherwise}.
\end{cases}
$$

Multiplying each equation by $m!$ gives the matrix $W$, so these $n$ systems have solutions. Even without invertibility of $W$, the existence of these solutions suffices.

Modulo $t^{D+1}$ each row $i$ of $FC$ now has degree at most $\pi(i)$, with coefficient vector $e_i$ in that degree. In the determinant the only contributions at degree $D=\sum_i\pi(i)$ use the prescribed coefficient in every row. Hence

$$
[t^D]\det(F)\det(C)=[t^D]\det(FC)=1.
$$

The coefficient of $t^m$ in $\det(F)$ is $G_m(x,y)/m!$. Some $m\le D$ therefore has $G_m(x,y)\ne0$, as required. [Projection.lean](Matching/Projection.lean#L135) proves the interpolation criterion for any nonnegative row bounds of sum $D$.

## A check with eighteen rows

Take six cyclically ordered groups of three on each side. Each row is joined to its own group and the next. At $x=1733$, $y=179$ with the identity permutation and modulus $1\,000\,003$, the determinant of the $2619$ by $2619$ matrix is congruent to **45958**. Thus some signed moment through degree 153 is nonzero.

Run the following commands in the repository root.

```sh
g++ -std=c++17 -O3 search/window.cpp -o window
./window 63 63 63 504 504 504 4032 4032 4032 32256 32256 32256 258048 258048 258048 229383 229383 229383
./window
```

Each argument is a row mask with bit zero denoting column zero. With no arguments the [integer checker](search/window.cpp) runs through every mask containing the diagonal for sizes one through five and several further examples. All gave nonzero residues. The numerical tests are external to Lean. A zero residue is inconclusive. It remains open here whether every graph with a perfect matching admits such a certificate.
