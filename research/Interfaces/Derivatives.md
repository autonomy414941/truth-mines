# A pointwise curvature test for analyticity

Here is an alternative to assumptions about smooth interfaces. It also gives a necessary high-derivative phenomenon at any interior failure of analyticity. The test is local. No claim that the test always holds in an ergoregion is made.

Let $g$ be a smooth Lorentzian Ricci-flat metric. Use any smooth positive definite background metric $b$ for tensor norms and put $D_j=\nabla^j\mathrm{Rm}$, $u_j=|D_j|_b$, with newest derivative index first.

**Test.** On each sufficiently small relatively compact patch, suppose a fixed $C\ge1$ works as follows. At each point and each $k\ge1$ one can choose a unit timelike vector $Y$ with $|Y|_b\le C$ and
$$
 \langle D_{k+2}(Y,Y,\cdot),D_k\rangle_b
 \ \ge\ -C(k+1)u_{k+1}u_k-C(k+1)^2u_k^2-
              \big(C^{k+1}(k+1)!\big)^2 . \tag{1}
$$
It suffices to have the condition on a dense subset for each $k$, by compactness in each fiber and passage to the limit. Neither a common choice for different orders nor any regular dependence of $Y$ on the point is required. Then $g$ is locally real analytic in suitable charts.

For instance (1) follows if at every such point and order there are $Y$ as above and a uniformly bounded skew endomorphism $A$ (skew for $g$) satisfying the Killing invariance identity on the single tensor $D_{k+1}$,
$$
 D_{k+2}(Y,\cdot)=-\sum_{\text{slots}}D_{k+1}(\ldots,A\,\cdot,\ldots).
$$
There are $k+5$ slots. In particular one can use infinitesimal Killing data without a locally defined field, provided the two bounds after timelike normalization are uniform. An existing timelike Killing field gives this identity with $A=\nabla Y$, rescaling its jet by a constant at the point. The factorial error in (1) permits analytic terms even without any symmetry.

## 1. Differential inequalities

All constants below refer to one fixed compact neighborhood. The rough wave equation gives
$$
 |\Box_g D_j|_b
 \le C_1\sum_{i=0}^j
 \frac{(j+1)^2}{(i+1)^2}\binom ji u_i u_{j-i} . \tag{2}
$$
Indeed $\Box_g\mathrm{Rm}$ is a fixed sum of contractions of two curvature tensors by Bianchi and vacuum. Commuting $\Box_g$ once past $\nabla$ acting on a tensor of rank $m$ adds at most $C_2(m+1)$ contractions of curvature with the covariant derivative of the tensor, of the form $\mathrm{Rm}*\nabla(\mathrm{tensor})$. The derivative of curvature contracted on its divergence vanishes, as does Ricci. Each contraction involves a bounded number of slots, with norm bounded independently of the rank of the remaining tensor. After applying Leibniz the additional coefficients are bounded by a fixed multiple of
$$
 \sum_{a=i}^{j-1}(j+4-a)\binom ai
 \le 5\binom{j+1}{i+2}
$$
with empty sums zero. This follows by summing the hockey-stick identity twice. Adding the original $\binom ji$ gives (2) with a fixed constant.

At the evaluation point take $H=g^{-1}+2Y\otimes Y$ and let $L=H^{ab}\nabla_a\nabla_b$ on scalars. The real quadratic form $H$ on covectors is uniformly positive definite with bounded upper norm, by timelike normalization and compactness. It is not differentiated. For $v_j= u_j^2$ one has
$$
 L v_j\ge c u_{j+1}^2
       +4\langle D_{j+2}(Y,Y,\cdot),D_j\rangle_b
       -C_3(j+1)^2 u_j^2-2 u_j|\Box_g D_j|_b . \tag{3}
$$
The first and second derivatives of the metric on rank $j+4$ tensors have operator norms relative to that metric bounded by $C(j+1)$ and $C(j+1)^2$, by differentiating the factors. Thus terms with a derivative of $b$ cost at most part of the positive first term and the displayed quadratic error. Similarly
$|\nabla v_j|\le C_4(u_j u_{j+1}+(j+1)u_j^2)$.

## 2. Two adjacent derivative orders suffice

Fix a smooth cutoff $0\le\chi\le1$, equal to one on a smaller patch and supported inside the given patch. Write
$$
 w_j=\frac{\chi^j}{R^j j!},\qquad A_j=w_j u_j,\qquad M=1+\sup u_0.
$$
We prove $A_j\le M$ for all $j$ with $R$ chosen once. Assume this for $j<k$. At any point with $\chi>0$, use the choice of $Y$ for $k$ alone and set
$$
 P=w_k^2 u_{k+1}^2,\qquad B=R k/\chi .
$$
For $R$ at least the constant in (1), the following bounds have constants independent of $R,k$:
$$
 \begin{aligned}
 L(A_k^2)&\ge c_0 P-C_5(k/\chi)^2(1+A_k^2),\\
 L(A_{k-1}^2)&\ge c_0 B^2 A_k^2-C_5(k/\chi)^2-C_5 B\sqrt P .
 \end{aligned} \tag{4}
$$
To check these, multiply (3) by $w_j^2$ and use the derivative bound on $v_j$. Cutoff errors cost at most a further fraction of $w_j^2 u_{j+1}^2$ and $C(k/\chi)^2 A_j^2$, for $j=k,k-1$. For (2), $w_j\binom ji=w_i w_{j-i}$ and $\sum_{i\ge0}(i+1)^{-2}<\infty$. Thus the wave term at order $k$ costs at most $C(k+1)^2 A_k(M A_k+M^2)$, and at order $k-1$ at most $C(k+1)^2 M^3$. In the top order use (1), absorbing the product $C(k+1)\sqrt P\,A_k$ by Young's inequality. The weighted factorial error costs at most $C^2(k+1)^2$. In the lower order simply bound the second term of (3) in absolute value by $C w_{k-1}^2 u_{k-1}u_{k+1}\le C M B\sqrt P$ after weighting. Also $w_{k-1}u_k=B A_k$. This proves (4).

For small fixed $\lambda>0$ consider $A_k^2+\lambda A_{k-1}^2$. If $A_k$ exceeds $M$ somewhere, its combined maximum is attained where $\chi>0$ and $A_k^2\ge (1-\lambda)M^2$ by induction. Apply $L$ at that maximum. The left side is nonpositive. On the right, $\lambda C_5 B\sqrt P$ costs at most $c_0 P/2+C_6\lambda^2 B^2$. Choose $\lambda<1/2$ so the last term costs at most half of $\lambda c_0 B^2 A_k^2$. Now choose $R$ large enough that the remaining multiple of $(k/\chi)^2(1+A_k^2)$ is strictly smaller than $\lambda c_0 B^2 A_k^2/2$. This contradicts the maximum principle at the point. The proof includes $k=1$ since $A_0=u_0$ is bounded even where $\chi=0$. Induction proves
$$
 |\nabla^j \mathrm{Rm}|_b\le M R^j j!
$$
on the smaller patch.

## 3. Analytic coordinates and application

Take normal coordinates at a point, parallel transporting a frame radially. The Taylor series for curvature along a geodesic in this frame converges to the curvature for small initial vectors by the factorial bounds with Taylor remainder. Indeed on the unit parameter interval the velocity has norm $O(|v|)$ for initial vector $v$, and the transport on the fixed curvature slots has bounded operator norm. The Taylor coefficients at the origin are homogeneous polynomials in $v$, with absolute convergence in a small ball by the tensor bounds. The Jacobi equations along the rays thus have analytic coefficients in parameter and initial vector. They yield analytic differential of the exponential map in the transported frame, by analytic dependence for linear ordinary differential equations. Its Gram matrix gives analytic metric components. Analytic charts so obtained are compatible by the exponential formula for local isometries.

Consequently the test on all of $J$ in [the exterior problem](README.md) suffices for locally constant germ dimension there. If timelike local Killing fields also approach the regular stationary limit from $\{X>0\}$, [Continuation](../StationaryLimit/Continuation.md) gives the global conclusion. The test on the whole domain would put one in the analytic setting. The smooth horizon jet theorem by itself controls neither (1) in $J$ nor growth of all derivatives in the domain.
