# Repeated neighborhoods on one side

Let $p$ be prime and let $A$ be a binary $2p\times 2p$ mask of the form

$$
A=\begin{pmatrix}A_0&A_0\\ A_1&A_1\end{pmatrix},
$$

where $A_0,A_1$ are arbitrary $p\times p$ masks. In the intersection $A_0\cap A_1$, suppose at most $r$ entries are missing from any row and at most $c$ from any column.

**If $2rc<p$, then the matching rank is at most $\binom{2p}{2}$.** In particular the mask admits a perfect matching. This complements the [periodic case](Periodic.md) by allowing unrelated masks $A_0$ and $A_1$ in the two halves, subject to the intersection bound. There is also a test using just one nonsingular matrix, without a density assumption. See [both Lean statements](Matching/TwinRank.lean).

## Dividing before taking a root

Use the transpose in the determinant

$$
P(q)=\det\left(A_{ij}q^{ij}\right)_{j,i=0}^{2p-1}.
$$

For $i,j<p$ put $B_{ji}=(A_0)_{ij}q^{ij}$ and $C_{ji}=(A_1)_{ij}q^{(p+i)j}$. Subtract row $j$ from row $j+p$ and take out $q^p-1$ from the latter. With $g_i=\sum_{u=0}^{i-1}q^{pu}$ we get

$$
P(q)=(q^p-1)^p H(q),\qquad
H(q)=\det\begin{pmatrix}
B&C\\
B\operatorname{diag}(g_i)&C\operatorname{diag}(g_{p+i})
\end{pmatrix}.
$$

The quotient is an integer polynomial. Write $D=\binom{2p}{2}$. Vanishing of all signed moments through $D$ implies $(q-1)^{D+1}\mid P$ by the [specialization argument](Fourier.md). The factor $q^p-1$ has a simple zero at one, so $(q-1)^{D-p+1}\mid H$. This is [TwinSplit.lean](Matching/TwinSplit.lean).

## Balancing each pair

Take a primitive $p$-th root $\zeta$. Now $g_i=i$ and $B,C$ are two independent masks on the same Fourier matrix $F_{ji}=\zeta^{ij}$. Put $S=\operatorname{diag}(i/p)$ and $T=I-S$. Divide each lower row by $p$ and subtract the corresponding upper row. The resulting matrix is

$$
L=\begin{pmatrix} B&C\\-BT&CS \end{pmatrix}.
$$

Multiply on the right by a matrix of determinant one,

$$
\begin{pmatrix}S&-I\\T&I\end{pmatrix}
=\begin{pmatrix}I&-I\\0&I\end{pmatrix}
 \begin{pmatrix}I&0\\T&I\end{pmatrix}.
$$

This gives the matrix used in the [test](Matching/TwinTransform.lean),

$$
U=\begin{pmatrix}
BS+CT&C-B\\
(C-B)ST&BT+CS
\end{pmatrix},\qquad H(\zeta)=p^p\det U.
$$

For each $i,j$ consider the four corresponding entries of $U$. If both masks are present they form $\zeta^{ij} I_2$. If neither is present they vanish. If exactly one is present the sum of their squared absolute values is, for $s=i/p$ and $t=1-s$,

$$
s^2+t^2+s^2t^2+1=2-2st+(st)^2\le 2 .
$$

Thus the total sum of squares is at most $2p^2$. Hadamard's inequality and the arithmetic-geometric mean give $|\det U|^2\le p^{2p}$, so $|H(\zeta)|\le p^{2p}$. See [TwinEnergy.lean](Matching/TwinEnergy.lean).

If any one $\det U$ is nonzero then all conjugates of $H(\zeta)$ are nonzero. Their product has absolute value at most $p^{2p(p-1)}=p^{D-p}$. The divisibility at one would force that integer to be divisible by $p^{D-p+1}$, since the norm of $1-\zeta$ is $p$. This proves the rank assertion whenever the test succeeds.

## Why the intersection bound suffices

Replace the two masks by their complements. Linearity gives $E=\operatorname{diag}(F,F)-U$ for the new matrix. Its two-by-two blocks again have squared norm sum at most two and can be nonzero only at holes in the intersection.

Pair the coordinates of an input vector $v$ and call them $v_i\in\mathbb C^2$. Each output pair receives contributions from at most $c$ input pairs. By Cauchy–Schwarz, its squared norm is at most $2c$ times the sum of $\|v_i\|^2$ over those inputs. Summing over output pairs counts each input at most $r$ times. Consequently $\|Ev\|^2\le 2rc\|v\|^2$.

If $Uv=0$ then $\|Ev\|^2=p\|v\|^2$ by Fourier orthogonality. The strict inequality $2rc<p$ forces $v=0$. The formal calculation is in [TwinPair.lean](Matching/TwinPair.lean) and [TwinLoss.lean](Matching/TwinLoss.lean).

## Examples

Take $A_0$ to omit the diagonal and $A_1$ to omit the cyclic successor. Then $r=c=2$, so this works for every prime $p>8$. For $p=11$ the matrix $U$ at the root 2 modulo 23 has determinant 18. For $p=13$ its determinant at the root $10^2$ modulo 53 is 33. Zero residues at some other roots in these finite fields are compatible with nonvanishing over the complex numbers.

Run `python3 search/twins.py` to check these examples. The [script](search/twins.py) also compares exact polynomial division with the two determinant transformations for 2,836 evaluations at small primes. There were 1,020 nonzero divided values. These numerical checks are external to Lean.
