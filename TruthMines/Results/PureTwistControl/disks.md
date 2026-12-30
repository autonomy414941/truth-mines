# Evaluation lengths on a finite union of one-dimensional disks

Use a finite \(D/\mathbf Q_p\) and the normalized valuation \(v=v_p\), \(v(p)=1\). Write \(\mathcal O\) for its ring of integers, \(\pi\) for a uniformizer and \(\lambda=\ell_{\mathcal O}/v_\pi(p)\). We evaluate \(\mathcal O[[X]]\) modulo \(p^a\) on a compact set \(\mathcal D\subset\pi\mathcal O\) which is a finite union of translates of scaled copies of \(\mathbf Z_p\). Our applications have the form
\[
         \bigcup_s\big(\lambda_s(1+p^b\mathbf Z_p)-1\big),\qquad
                           \lambda_s\in1+\pi\mathcal O .
\]
For two such sets with the same \(b\) the cosets are either identical or disjoint. Delete duplicates. Subdivide each copy into sufficiently small congruence classes so we have pieces
\[
      D_i=a_i+u_i\mathbf Z_p,\quad b_i=v(u_i)>0,\qquad
      c_{ij}=v(a_i-a_j)<\min(b_i,b_j)\quad (i\ne j)
\]
in the disjoint case, allowing equality in the displayed inequality if a further description of the pieces uses it and all cross distances are constant. The strict version suffices here. Indeed distinct original compact cosets have positive separating distance, and distinct children of one coset are separated by their first differing digit. In this note arbitrary unions are used only when such a partition exists. All points of the two pieces have the stated constant cross valuation.

Let \(E_{\mathcal D}(a)\) denote the normalized length of the evaluation image. A dense subset gives the same length and the same kernel by continuity. Each finite precision sees only a bounded initial polynomial, since \(X\) has positive valuation throughout. Define
\[
 \begin{split}
 d_i(t)&=b_i t+v_p(t!),\\
 I(k)&=\sum_i\sum_{t=0}^{k_i-1}d_i(t)+\sum_{i<j}c_{ij} k_i k_j ,
                                      \qquad k_i\in\mathbf Z_{\ge0}.
 \end{split}
\]
Then the exact count is
\[
                  E_{\mathcal D}(a)=\max_k
                            \left(a\sum_i k_i-I(k)\right).             \tag{7}
\]
For one piece of scale \(b\) this is \(C_b(a)\). The proof uses the classical Newton interpolation principle behind \(P\)-orderings, see [Bhargava](https://doi.org/10.1090/S0894-0347-09-00638-9).

### Proof of the count

Suppose that in disk \(i\) the previous points are \(a_i+u_i t\) for \(0\le t<k_i\). The product of the differences from all previous points has least valuation on disk \(i\) equal to
\[
                       w_i=d_i(k_i)+\sum_{j\ne i}c_{ij} k_j .
\]
The cross terms are constant. For the internal terms divide by \(u_i^{k_i}k_i!\) and use integrality of \(\binom y{k_i}\) on \(\mathbf Z_p\). Equality holds at \(y=k_i\). Choose a piece of smallest \(w_i\), append this next point there and repeat. The chosen valuations \(w_t\) are nondecreasing and tend to infinity. Each piece is used at most \(O(a+1)\) times before the first \(w_t\ge a\).

Write \(P_t\) for the monic product of \(X\) minus the first \(t\) chosen points. Dividing \(P_t\) by any scalar of valuation \(w_t\) gives an integral-valued function, a unit at the next point and zero at earlier ones. Their evaluation matrix at the chosen points is triangular with unit diagonal. By monicity this proves that the image has length \(\sum_t(a-w_t)_+\), using arbitrary polynomial truncations. Taking the counts when the first \(w_t\ge a\) occurs gives the right-hand expression of (7) for those counts.

For arbitrary counts and any interleaving of the initial points, the image length is at least the same expression with those counts. At each step the kernel on earlier points contains the evaluations of all multiples of the current monic product, contributing at least \((a-w_i)_+\) at the next point. The sum without the positive parts is exactly \(a\sum k_i-I(k)\), since each pair is used once. This proves (7). The argument also shows that the count is independent of the partition.

### Leading coefficient

Let \(B_{ii}=b_i+1/(p-1)\), \(B_{ij}=c_{ij}\) for \(i\ne j\). Then
\[
       E_{\mathcal D}(a)=a^2
         \max_{z_i\ge0}\Big(\sum_i z_i-\tfrac12 z^\mathsf{T} Bz\Big)
                                      +O(a\log(a+1)).                \tag{8}
\]
The matrix obtained by subtracting \(1/(p-1)\) from the diagonal is positive semidefinite. It is the integral over \(t\ge0\) of the block matrices of the equivalence relation \(v(a_i-a_j)\ge t\) on indices with \(b_i\ge t\), with zeros elsewhere. Each block is all ones. Thus \(B\) is positive definite. Legendre's formula makes \(I(k)=\frac12 k^\mathsf T B k+O(\sum_i k_i\log(k_i+1))\). The greedy counts are \(O(a+1)\), giving the upper bound. Rounding \(a z_i\) down at a maximum gives the lower bound. The same order of counts shows \(E_{\mathcal D}(a+c)-E_{\mathcal D}(a)=O(a+1)\) for fixed \(c\), directly from (7).

### Losses caused by a fixed analytic minor

One estimate is important for the arithmetic application. For the chosen points \(x\) with \(w_t<a\), any nonzero \(f\in\mathcal O[[X]]\) satisfies
\[
                      \sum_x\min(a,v(f(x)))=O(a+1),                  \tag{9}
\]
with infinite valuation at zero understood. By power-series preparation, after taking out a fixed scalar and a unit it suffices to treat \(X-\alpha\) over a finite splitting extension. On one piece we then have the values \(v(u_i)+v(t-\beta)\) for \(k_i\) consecutive integers starting at zero. For \(v(t-\beta)\ge m>0\), all such \(t\) lie in at most one residue class modulo \(p^{\lceil m\rceil}\). Summing the resulting bounds \(k_i/p^m+1\) over integer thresholds through \(a\) proves (9), including a point that is itself a root. This prevents a few anomalously close weights from changing the leading growth.
