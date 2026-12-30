# When ordinary rank determines the first matching moment

Let $A$ be the zero-one adjacency matrix, of order $n$ and rational rank $r>0$. Write $n=rq+s$ with $0\le s<r$. Then

$$
\operatorname{rank}_{\mathrm{match}}(A)\ge L=r\binom q2+qs.
$$

[Capacity.lean](Matching/Capacity.lean) proves the equivalent lower bound $nq-r\binom{q+1}2$ for any $q$. The equality test is also formalized. The result for consecutive groups is a paper proof.

## An equality test with at most $2n$ rows

Factor $A=PQ$ over the integers, with $P$ of size $n$ by $r$ and $Q$ of size $r$ by $n$. Choose integers $x,y$. Put

$
U_k=\operatorname{diag}(x^{ki})P,\quad
V_k=Q\operatorname{diag}(y^{kj}),\quad
A_k=U_k V_k .
$

Let $U$ be the horizontal concatenation of $U_0,\ldots,U_{q-1}$ and $V$ the vertical concatenation of $V_0,\ldots,V_{q-1}$. Form the $(n+rq)$-square matrix

$
K=\begin{pmatrix}A_q&U\\-V&0\end{pmatrix}.
$

**If $\det K$ is nonzero modulo any integer greater than one then the matching rank equals $L$.** The [Lean theorem](Matching/Factors.lean) only needs an integer factorization of the displayed sizes. It deduces the ordinary rank bound by itself.

To see why, set $F(t)=\sum_{k\ge0} A_k t^k/k!$. Then $[t^d]\det F=G_d(x,y)/d!$. Define $T(t)$ by

$
t^q T(t)=q!\sum_{k\ge q} A_k t^k/k!.
$

On each block $0\le k<q$, take the diagonal block of $D(t)$ to be $(k!/q!)t^{q-k}I_r$ and the corresponding row block of $B(t)$ to be $(q!/k!)t^k V_k$. Now

$
\begin{pmatrix}T(t)&U\\-V&D(t)\end{pmatrix}
\begin{pmatrix}t^q I_n&0\\B(t)&I_{rq}\end{pmatrix}
=
\begin{pmatrix}q! F(t)&U\\0&D(t)\end{pmatrix}.
$

Taking determinants and comparing the coefficients at degree $nq$ gives

$
\det K=(q!)^s \left(\prod_{k<q} (k!)^r\right) \frac{G_L(x,y)}{L!},
$

because the first factor on the left is $K$ at zero and $\det D(t)$ is a constant times $t^{r\binom{q+1}2}$. The comparison is over the rationals. The modular reduction is only used to detect a nonzero integer determinant, so no factorial needs to be a unit modulo the chosen integer. [Border.lean](Matching/Border.lean) carries out the block multiplication and coefficient comparison.

A zero result can mean that the true rank is higher, or that the chosen coordinates or modulus lost the witness. For example, the [window test](Window.md) can still give an upper bound when this particular coefficient vanishes.

## A class attaining the bound

Start with a square zero-one matrix $B$ of order $m\ge2$ and replace every entry by a constant $b$ by $b$ block, with $b\ge1$. Keep the groups consecutive on each side. Suppose either

1. $B$ is invertible, or
2. $B$ has rank $m-1$ and every minor of order $m-1$ is nonzero.

Then the matching rank is **exactly** $L$, with $n=mb$ and $r$ equal to the ordinary rank of $B$. In particular it is at most $\binom n2$. Indeed $L$ is the sum of the first $n$ entries of the sequence $0,\ldots,0,1,\ldots,1,\ldots$ with $r$ copies of each number.

For example, connect each group to itself and the next group around a cycle. The equation $Bv=0$ says $v_{j+1}=-v_j$ with indices taken cyclically. For odd $m$ this forces $v=0$. For even $m$ both nullspaces have dimension one and a generator with no zero entries. The adjugate is then a nonzero multiple of an outer product of those generators, so every minor of order $m-1$ is nonzero.

For $m=6$, $b=3$, we have $n=18$, $r=5$, $q=3$ and $s=3$. The first nonzero moment is $24$. For $m=4$, $b=5$ it is $57$.

## The lower bound and how equality can occur

In the expansion of $G_d$ assign nonnegative integers $k_i$ to rows and $l_j$ to columns. The permutation $\pi$ pairs equal labels, $l_{\pi(i)}=k_i$. Write $I_t$ and $J_t$ for the rows and columns labeled $t$. Put $a_t=|I_t|=|J_t|$, so $\sum_t a_t=n$ and $\sum_t t a_t=d$. With fixed assignments, summing the signed contributions yields

$$
\pm\frac{d!}{\prod_t (t!)^{a_t}} X^{\sum_i i k_i}Y^{\sum_j j l_j}
\prod_t \det A[I_t,J_t].
$$

In fact, ordering rows and columns by label makes the permitted bijections block diagonal. The initial reorderings give the common sign.

A nonzero contribution requires $a_t\le r$. Packing the smallest levels first gives $d\ge L$. Equality forces $a_t=r$ for $t<q$, $a_q=s$ and no larger labels. Within any group the labels must be distinct because two equal ones give repeated rows or columns of a minor.

If $r=m$, then $q=b$ and $s=0$. In every group place $b-1,\ldots,0$ in decreasing order. This uniquely minimizes both weights and every factor is $\det B$.

## One missing dimension

Let $r=m-1$. A level $t<q$ occurs in all but one group. Level $q$ occurs in a set of $s$ groups. Fix this set temporarily, on one side of the graph. Any group must omit $q-b$ of the lower labels, plus one more if it uses $q$. These nonnegative counts sum to $q$, so every choice of the top groups is possible. Assign the omitted lower labels $0,\ldots,q-1$ in increasing order, group by group. Within each group list the included labels in decreasing order.

This is the unique minimum of the index-weighted sum for the chosen top groups. To see this, decreasing order within a group is forced by a strict exchange. If an earlier group omits $v$ and a later one omits $u<v$, the earlier group contains $u$ and the later one contains $v$. Exchanging them strictly decreases the sum, even before resorting.

Now consider varying the top groups. Moving a top label $q$ from a later group to an earlier one that lacks it always strictly reduces the optimum. The later group omits a lower label $u$, which occurs in the earlier group. Swap $u$ and $q$, then minimize for the new choice. Thus the minimum row weight, ignoring the columns, uses the first $s$ groups $I$. Their rows in $B$ are independent since they extend to $m-1$ rows.

For these fixed rows choose the lexicographically first $s$ independent columns of $B[I,:]$ by scanning from left to right and keeping each column that increases the rank. This gives $J$ with $\det B[I,J]\ne0$, including the empty case. Its $h$-th index is at most the $h$-th index of any other basis, since its prefix rank reaches $h$ as early as possible. Any other basis can therefore be changed into $J$ by moving selected indices to the left, one at a time. The intermediate index sets need not be bases. The strict decrease just proved shows that $J$ gives the unique minimum column weight compatible with the minimum row choice.

All lower minors are nonzero by hypothesis. Hence the lexicographically least pair of weights among nonzero contributions comes from one assignment on each side. Its coefficient cannot cancel.

## Numerical check

Run `python3 search/blocks.py` to check 68 cyclic examples. The script calculates the bordered determinant and separately eliminates over truncated series modulo $1\,000\,003$ at $X=1733$, $Y=179$. For the 18-row case the leading coefficient of

$$
\det(A_{ij}\exp(t X^i Y^j))
$$

is $146241$ at $t^{24}$. The bordered determinant has order 33 and gives residue $814762$. Multiplying the series coefficient by $24!$ gives $G_{24}(1733,179)\equiv533814$. This calculation is separate from the [window test](Window.md), which gives an upper bound of 153 on this graph.
