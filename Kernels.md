# A single edge reverses the comparison of two determinant orders

For a binary matrix $A$ with the same row and column labels $0,\dots,n-1$ and a series $F(z)=1+z+c z^2+\cdots$, let

$$
H_F(t)=\det\big(A_{ij} F(tX^iY^j)\big).
$$

Work over the rational function field in **independent** variables $X,Y$. With $F(z)=\exp z$ this determinant has coefficients $G_m/m!$ from the [matching problem](README.md). A tempting replacement is $F(z)=1/(1-z)$.

For the rational choice, multiplication by $\prod_{ij:A_{ij}=1}(1-tX^iY^j)$ gives a polynomial. If there are $e$ edges, every perfect matching contributes a product of $e-n$ factors. Its reciprocal polynomial is the same product with $X,Y$ inverted, up to a common signed monomial. This works because the product of the weights of the matched edges is the same for every permutation. Hence **if this polynomial is nonzero**, its order at zero is at most $(e-n)/2$.

The comparison that would transfer such a bound to the exponential fails in both directions.

| Row masks, bit $j$ for column $j$ | Matchings | Order for $\exp z$ | Order for $1/(1-z)$ |
|---|---:|---:|---:|
| `12361,2510,1486,1023,4168,8264,2047,462,2510,72,68,258,17,33` | 504 | 3 | 4 |
| Same, with entry $(4,4)$ added, making the fifth mask 4184 | 720 | 4 | 3 |

Both exponential orders are well below $\binom{14}{2}=91$. The examples rule out the comparison, leaving the original bound open.

Disjoint copies give an arbitrarily large gap. Offsetting every row and column index in a block by $b$ just replaces $t$ by $t(XY)^b$, and orders add under multiplication.

## A formula for the cancellation

Write $s=1$ for the first graph and $s=2$ for the second. Put

$$
\begin{aligned}
f(x)&=x^2+x^3-x^6-x^7,& g(x)&=x-x^8,\\
a(x)&=x^3-x^6,& Q(x)&=-1+x^4+x^5-x^9,\\
P(x)&=g(x) f(x^2)-f(x)g(x^2)=g(x)a(x)Q(x).
\end{aligned}
$$

The last identity follows by multiplication. For **every** choice of the higher series coefficients,

$$
H_F(t)=(1-sc)P(X)P(Y)t^3+O(t^4).
$$

Thus $c=1$ cancels the cubic term in the first graph, and $c=1/2$ does so in the second. In the two cases of cancellation in the table the coefficient of $t^4X^4Y^4$ is $-1$ and $-1/2$, respectively.

### The matrix

Join the six core indices $S=(1,2,3,6,7,8)$ completely to one another, including the diagonal. For each listed link add both directions.

* Join each of the four indices $K=(0,4,5,9)$ to 3 and 6.
* Join 10 to 2 and 6, and 11 to 1 and 8.
* Join 12 to 0 and 4, and 13 to 0 and 5.

Finally add the diagonal entries of the first $s$ indices of $K$. There are no other edges.

### Proof

Use the coefficient vectors of $f,g$ as two new basis vectors, supported on $S$. They are in both kernels of $A$. On the core, keep in addition the four coordinate vectors with indices $1,2,3,7$. They can be replaced by their duals to the four patterns

$$
\mathbf 1_S,\quad \mathbf 1_{\{3,6\}},\quad
\mathbf 1_{\{2,6\}},\quad \mathbf 1_{\{1,8\}},
$$

since the restriction of these patterns to those four coordinates has determinant $\pm 1$. The entire basis change has determinant $\pm 1$ as well, by looking at the two remaining coordinates 6 and 8. Use the same change on the left and right, putting $f,g$ first.

At $t=0$ the complementary block $B$ consists of a scalar 1, two exchange matrices (paired with 10 and 11), and a bordered matrix

$$
\begin{pmatrix}0&R\\ R^T&E\end{pmatrix},\quad
R=\begin{pmatrix}1&1&1&1\\1&1&0&0\\1&0&1&0\end{pmatrix},
\qquad E=\operatorname{diag}(\underbrace{1,\ldots,1}_{s},0,\ldots,0).
$$

The kernel of $R$ is spanned by $z=(-1,1,1,-1)^T$. Its signed maximal minors give this vector up to sign. Expansion in the first three rows and columns gives $\det B=-z^TEz=-s$. In $B^{-1}$ the block indexed by $K$ is $zz^T/s$. Indeed the first three equations of the bordered system with zero initial right side force the last four coordinates to be proportional to $z$. Multiplication of the remaining equations by $z^T$ gives the scalar. Rows and columns 10 and 11 give zero in the inverse restricted to indices outside the core.

Take the Schur complement of the block starting with $B$. Put $L(x)=(f(x),g(x))^T$ and $D(x)=(a(x),0)^T$. The resulting two-by-two matrix is

$$
tL(X)L(Y)^T + t^2\big(cL(X^2)L(Y^2)^T - U B^{-1} V\big)+O(t^3)
$$

where $U,V$ are the first-order off-diagonal blocks. In the cubic determinant coefficient one projects each column of $U$ by $u\mapsto\det(L(X),u)$, and each row of $V$ by the corresponding functional at $Y$. This follows immediately by expanding the determinant of a two-by-two matrix with a rank-one linear term.

All complementary core columns of $U$ are proportional to $L(X)$, so disappear under the projection. Indices 12 and 13 have no direct core links. The four columns at $j\in K$ are $Y^j D(X)$. For $V$ the corresponding rows are $X^i D(Y)^T$. With the inverse block above their contribution to the projected product is

$$
\frac{Q(X)Q(Y)}s g(X)a(X)g(Y)a(Y)=\frac{P(X)P(Y)}s.
$$

The direct second-order term contributes $cP(X)P(Y)$. Multiplying the difference by $\det B=-s$ gives the formula.

## Tuning the coefficient

In fact, for any nonzero rational $c_0$ there is a binary matrix with a perfect matching whose cubic term vanishes **precisely** at $c=c_0$, with all lower terms zero.

Write $s=1/c_0=p/q$ with $p\ne0$ integral and $q>0$ integral. Remove the $s$-dependent diagonal entries from the original construction, starting with $E=0$. Append $|p|$ independent blocks on new indices, each with matrix

$$
T=\begin{pmatrix}0&\mathbf 1^T\\\mathbf 1&I_q\end{pmatrix}.
$$

In each block let $h$ be its first index. Add $(0,h)$ and $(h,0)$ if $p>0$. For $p<0$ add $(0,h)$ and $(h,4)$. Only the indicated directions are added.

Now $\det T=-q$ and $(T^{-1})_{hh}=-1/q$. Eliminating these blocks at $t=0$ adds $1/q$ to the $(0,0)$ or $(0,4)$ entry of $E$ per block. Thus $z^TEz=p/q$, and the same inverse-block calculation still applies. The added indices have no direct core links. The displayed formula for $H_F$ acquires the extra factor $(-q)^{|p|}$. Choosing $F=1+z$ shows the determinant polynomial can be nonzero, so there is a perfect matching.

For $c_0=0$ just take the complete three-by-three graph. Its first three powers need distinct exponents, with the first possible term using $0,1,2$. This gives a cubic coefficient proportional to $c$ times two Vandermonde determinants.

## Independent finite checks

Run `python3 -B search/kernels.py` with Python 3.11 or later. The [integer program](search/kernels.py) expands by rows, memoizing the remaining columns. It checks the two base graphs and seven rational parameters. Each coefficient at degree $k$ is stored multiplied by $k!$. The binomial factor in the recurrence accounts for this normalization.

To check the cubic formula identically, the program uses three tests on $(F''(0), F'''(0))$. Each coefficient through degree three is affine in these two entries since no product of two of them can occur yet. For the two original graphs it also computes the full fourth coefficient for both series, confirming the exact orders in the table. These finite calculations are outside Lean.
