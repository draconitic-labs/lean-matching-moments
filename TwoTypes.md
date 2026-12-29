# Two row types and rational matrix rank two

The [matching bound](https://github.com/thevivekpandey/bipartite-matching-challenge) holds if all rows have at most two distinct neighborhoods between them. The sets can overlap in any way. By transposition this also covers two column types. Every binary matrix of rational rank at most two with a perfect matching has one of these two forms.

The formal statements are [rank_two_types](Matching/TwoTypes.lean), [rank_two_column_types](Matching/TwoTypes.lean) and [rank_of_matrix_rank_le_two](Matching/Binary.lean).

## Why separate neighborhoods can still interact

Take six rows. Give the first three neighbors $0,2,3,5$ and the last three neighbors $0,1,4,5$. Distinct powers within each triple require total degree at least six. At degree six, each type must use the exponents $0,1,2$. But all three pairs of column indices $0,5$ and $1,4$ and $2,3$ have the same sum. The two sets of powers are dependent.

Indeed put $w_j=Y^j$ and $q_i(Z)=(Z-w_i)(Z-w_{5-i})$ for $i=0,1,2$. All three polynomials have leading coefficient one and constant term $Y^5$, so their span has dimension at most two over $\mathbb Q(Y)$. Take a nonzero relation among them. The contribution of $q_2$ on the first neighborhood and $q_1$ on the second vanishes on the private pairs. Their weighted sum vanishes on the common pair by the relation with $q_0$. This kills every degree-six determinant. At degree seven, the coefficient of $X^{11}$ in $G_7(X,2)$ is $-7\,349\,529\,600$.

## The two sequences of powers

Specialize $Y=2$. A row of type $b$ and exponent $k$ contributes the vector

$$
v_b(k)_j=A_{bj}\,2^{jk}.
$$

Here $A_{bj}$ is the indicator of the neighborhood of type $b$. Call the row counts $p_0,p_1$. For cutoffs $s_0,s_1$ let $V(s)$ be the span of the vectors with $k<s_b$. By Vandermonde interpolation the infinite sequence for each type spans every coordinate supported on that neighborhood. This gives dimension at least $p_b$ since a perfect matching assigns distinct neighbors to the rows of that type. Both sequences together span the entire space.

If the $N$ vectors in $V(p)$ are independent, use $r=p$. Otherwise find $s\le p$ of least side sum with dependent vectors. Each $s_b$ is positive by interpolation. Put $r_b=s_b-1$. The vectors below the cutoffs $r$ are independent. Adding either $v_0(r_0)$ or $v_1(r_1)$ gives the same span, of dimension $r_0+r_1+1$. This is the first dependence that matters.

Multiplication by the diagonal matrix with entries $2^j$ shifts every sequence by one. Thus for every $h\ge0$, either vector at index $r_b+h$ suffices to extend $V(r_0+h,r_1+h)$ to $V(r_0+h+1,r_1+h+1)$. Until the full space is reached, each such pair adds one dimension. A stalled span would be stable under the diagonal matrix and contain the initial vector of each sequence, hence both entire sequences.

## Assigning the exponents

Visit rows from largest index to smallest. In each type, assign the first $r_b$ rows of that type its private powers $0,\ldots,r_b-1$. For every later row of either type, use $r_b+h$ where $h$ is the total number of shared increments assigned so far. Call this assignment $m$. The span calculation proves that the resulting determinant is nonzero. Also $m_i$ never exceeds the number of rows visited before row $i$, so its sum is at most $\binom N2$.

The essential point is that the assignment minimizes the sum on **every suffix** of the row order, among assignments with nonzero determinant. To see this, fix a suffix with $a_b$ rows of each type and consider any competing powers $k_i$.

* Within each type, all powers are distinct. Thus the sum of the capped powers $\min(k_i,r_b)$ is minimized by taking available private powers first.
* For any positive $h$, the number of rows with $k_i<r_b+h$ is at most $\min(a_0,r_0)+\min(a_1,r_1)+h$. If both types reach their cutoffs, this follows from the dimension of $V(r_0+h,r_1+h)$. If one type falls short, count it in full and use distinctness in the other type.
* The proposed assignment realizes the smaller of that bound and the suffix size. Summing the complementary counts over $h$ proves minimality of the sum of excesses $\max(k_i-r_b,0)$ as well.

The exponent $\sum_i i k_i$ of $X$ is the sum of the proper suffix sums. Equality of this weight and of total degree forces all suffix sums equal, then forces $k=m$. In the multinomial determinant expansion the chosen term is therefore alone at its weight. Its coefficient is a positive multinomial times a nonzero determinant. This proves the claimed bound.

## Passing to matrix rank

For two distinct nonzero rows $a,b$, after interchanging them if needed there are columns $x,y$ where the two patterns are $(1,0)$ and $(u,1)$. If the rational rank is at most two, entries on $x,y$ determine every row and entries on $a,b$ determine every column.

If no column has pattern $(1-u,1)$, at most two nonzero column patterns occur. Otherwise that column eliminates one of the three possible nonzero row patterns on $x,y$. For $u=0$, pattern $(1,1)$ would give an entry of two. For $u=1$, pattern $(1,0)$ would give minus one. All rows and columns are nonzero by the perfect matching. This proves the dichotomy.

## Verification

The proof uses [suffix counts](Matching/Allocation.lean), [power allocation](Matching/Plan.lean), [uniqueness](Matching/Pick.lean), [spans](Matching/Box.lean), [the first dependence](Matching/Contact.lean), [interpolation](Matching/Powers.lean) and [the chosen determinant](Matching/ContactMatrix.lean). It requires no numerical certificates.

For an independent integer test run `python3 search/two_types.py` with `python-flint` installed. A subset recurrence computes all signed moments up to the predicted degree, with $Y=2$ and $X$ symbolic. It checks the lower degrees, the least weight at the predicted degree and the coefficient itself. The 3,303 cases include all admissible nonempty pairs of row masks up to interchanging their names through size five, the six-row example above and seeded examples through size nine.
