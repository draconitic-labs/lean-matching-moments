# Combining several degrees at one weight

Let $N=n+1$ and $D=\binom N2$. Use $A$ for the adjacency matrix. The zeroth moment is included. The results below give sufficient conditions for the [matching challenge](README.md). The last section gives explicit limits of these conditions.

## A test for any coefficient

For $0\le j\le n$ and $0\le d\le D$ and a fixed weight $W$, define the polynomial

$$
Q_{j,d}(Y)=[X^W]\!\!\!\sum_{\pi\in M,\ \pi(0)=j}\!\!
\operatorname{sgn}(\pi)\Big(\sum_{i=1}^n X^i Y^{\pi(i)}\Big)^d .
$$

Keep only the nonzero $Q_{j,d}$. Let $K$ be their number and $h$ the smallest surviving $d$. For **any** weight $W$, if $K>0$ and $h+K\le D+1$, a nonzero moment occurs by order $h+K-1$. In particular this proves the proposed bound for that graph. The weights and degrees here are nonnegative integers.

To see this, write $B_r=[X^W]G_r$. By binomial expansion, for $r\le D$,

$$
 B_r=\sum_j\sum_{d\le r} \binom rd Y^{j(r-d)}Q_{j,d}(Y).
$$

The [formal proof](Matching/MixedSlice.lean) expands the determinant on the first row and groups its remaining multinomial terms. This includes cancellation **within** a pair $(j,d)$.

### Moving leading coefficients

Give each pair a line
$L_{j,d}(r)=jr+\deg Q_{j,d}-jd$.
It becomes active at $r=d$. Group identical lines. For every integer $r\ge h$, the winner is the highest active line, breaking ties in favor of the lowest slope. If it wins again later it must have been strictly highest among the distinct active lines at $r$. Indeed every rival tying at $r$ has greater slope and stays active thereafter.

If the winning line $L$ is strictly highest and $B_r=0$, taking its coefficient gives

$$
  \sum_{(j,d)\text{ on }L} \operatorname{lc}(Q_{j,d})\binom rd=0.
$$

Terms with $d>r$ contribute zero by convention. The degrees on a line are distinct because its slope already fixes $j$.

A sum $f(r)=\sum_{i=1}^s a_i \binom r{d_i}$ with nonzero rational coefficients and distinct indices has at most $s-1$ distinct integer zeros on $r\ge d_*=\min_i d_i$. Here is the discrete argument used in [Variation.lean](Matching/Variation.lean). Start at $d_*$ where the value is nonzero. Reverse the sign if needed. A sequence of zeros gives a sequence of weakly alternating signs after this positive start. Apply

$$
  f(r)\longmapsto(r-d_*)f(r)-r f(r-1).
$$

The coefficient of each binomial is multiplied by $d_i-d_*$. This kills precisely the first term. Between opposite weak signs at $p<q$, the difference takes the second weak sign somewhere in $(p,q]$. Take the first point with that sign, allowing zero. The new sign is strict when the sign at $p$ was strict. Thus each difference consumes one alternation, even if there are consecutive zeros. The new strict start has to be at or after the next minimum index. Induction proves the claim.

Now suppose $B_h,\ldots,B_{h+K-1}$ all vanish. Select winners at those $K$ times **and** at $h+K$. A line with $s$ terms can win at most $s$ times. All but its last victory would give zeros in the preceding argument. Summing over lines gives at most $K$ victories, a contradiction. We used no vanishing hypothesis at the extra time. See [Envelope.lean](Matching/Envelope.lean) and [MixedOrder.lean](Matching/MixedOrder.lean).

## A bound for individual assignments

For $m=(m_1,\ldots,m_n)$ write $w(m)=\sum i m_i$ and $d(m)=\sum m_i$. The individual cofactor $C_j(m)$ is $(-1)^j A_{0j}$ times the determinant of $A_{i,l}Y^{l m_i}$ for $i\ge1$ and $l\ne j$. The original column numbers are retained. Then

$$
 Q_{j,d}=\sum_{\substack{w(m)=W\\ d(m)=d}}
 \binom{d}{m_1,\ldots,m_n} C_j(m).
$$

A graph with a perfect matching has an individual nonzero cofactor. Choose a matching $\sigma$ and assign exponent $\sigma(i)$ to each row, including row zero. In the full determinant $\sum_i \tau(i)\sigma(i)$ is uniquely maximized at $\tau=\sigma$ because $\sum_i(\tau(i)-\sigma(i))^2>0$ for every other permutation. Expand along row zero.

Let $W$ be the minimum weight among **individual** nonzero cofactors. Every contributing assignment at $W$ satisfies

$$
 m_i\le n-i\quad(1\le i\le n),\qquad d(m)\le \binom n2.
$$

This holds regardless of ties. Hence if at least one and at most $N$ pairs survive aggregation at this weight, the matching bound follows. One nonzero degree per participating column suffices. See [Minimum.lean](Matching/Minimum.lean).

### Proof by changing two rows

The argument in [Exchange.lean](Matching/Exchange.lean) works for arbitrary starting rows over an integral domain and powers of any common linear map $T$. In the cofactor application $T$ multiplies each column $l$ by $Y^l$. Fix a minimum-cost nonsingular matrix $M$ with rows $v_j=T^{m_j}a_j$. Write $c_j(v)$ for the determinant with row $j$ replaced by $v$.

Fix row $i$. For $1\le s,r\le m_i$ put $u_s=T^{m_i-s}a_i$. Cramer's rule gives
$\sum_j c_j(u_s)v_j=\det(M)u_s$. Apply $T^r$ and then $c_i$ to get

$$
 \sum_j c_j(u_s)c_i(T^r v_j)=\det(M)c_i(T^r u_s).
$$

For $r\le s$ the right side vanishes when $r<s$ and equals $\det(M)^2$ on the diagonal. Terms with $j\le i$ may all be dropped in this triangle.

* For $j=i$ we have $c_i(u_s)=0$ by strict cost improvement.
* For $j<i$, replacing both rows $i,j$ by $u_s,T^r v_j$ also lowers cost since $jr<is$. The new determinant is zero. Apply Cramer's rule in the matrix with just row $i$ changed to $u_s$, using the vector $T^r v_j$. Then apply the original linear form $c_j$. The changed matrix is singular, its coefficient at $j$ is the two-row determinant, and $c_j(v_l)=0$ for $l\ne j$. This leaves $c_j(u_s)c_i(T^r v_j)=0$.

The sum restricted to $j>i$ is therefore an upper triangular matrix with nonzero diagonal. It has rank $m_i$ and factors through $n-i$ coordinates, so $m_i\le n-i$. Summing gives the bound.

## Examples and the remaining gap

Row masks use bit $j$ for column $j$, least significant first.

* With rows `[3,259,268,12,48,560,704,192,18,72]`, weight 6 has $Q_{0,1}=Y^6(Y-1)$, $Q_{1,1}=-Q_{0,1}$ and $Q_{0,2}=2Y^6(Y-1)^2$. The first two positive orders vanish at this weight, and $B_3=3Y^6(1-Y)^3$. Here $h=1$, $K=3$ and the bound at this weight is sharp.
* For `[31,31,31,7,24]`, weight 4 has eight nonzero pairs. This exceeds $N=5$. The test with $h=2$ still works.
* For `[32,31,28,28,31,3]`, the first individual weight is 8. The only contributing assignments are $(1,2,1,0,0)$ and $(2,1,0,1,0)$ at column 5. They have identical multinomial factors and opposite determinants, so **every** pair disappears there. The row bound above does not automatically apply at the next weight.

The open step is to guarantee a suitable test for every graph or to handle the remaining cases by a different argument.

## Reproduction

Run `python -B search/mixed.py` and `python -B search/lowest.py` with Python 3.11 or later. Both use only the standard library. The first script tests the coefficient identity against direct expansion through $D$ and checks the predicted order. It specializes $Y$ to a power of two larger than twice $N! N^D$. This exceeds twice the sum of the absolute coefficients at any tested degree, so nonzero integer polynomials stay nonzero. The second enumerates all assignments at successive weights, without imposing the row bound.

Both test all lists of nonempty rows through size four and one column ordering for every multiset of five columns with a full first row. The latter gives 11,472 instances with a perfect matching. Eleven have a column with more than one surviving degree. Column permutations can change the exponents and the counts. The additional random samples and explicit examples are tests outside Lean.
