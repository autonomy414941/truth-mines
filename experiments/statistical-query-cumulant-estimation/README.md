# Sharp statistical-query rates for cumulant tensors in spectral norm

For fixed \(d\ge3\), the polynomial-query minimax error for estimating the order-\(d\) cumulant of a sub-Gaussian vector in \(\mathbb R^p\), at unary \(\mathrm{VSTAT}(n)\) precision and polynomially bounded \(n\), has order
\[
             1\ \wedge\ \frac{(p/\log(2p))^{d/2}}{\sqrt n}.
\]
One deterministic nonadaptive estimator attains this rate on the whole class. Every polynomial-query estimator obeys the lower bound, even with randomization, adaptive queries and unrestricted computation. The constants in the lower bound can depend on the polynomial bound on the query budget. The hard distributions have densities within a factor \(1\pm1/4\) of the standard Gaussian and have exactly its moments through degree \(d-1\).

## Reusable core & next barrier

Use \(d\) disjoint blocks of Gaussian coordinate signs. In each block a bounded odd likelihood factor has Walsh coefficient of magnitude \(1/(2m^{j/2})\) on every odd set of size \(j\). Their product retains a constant directional cumulant while each unary query has small correlation with almost every sign translate. In the opposite direction, a dictionary of directions supported on logarithmic-size blocks gives a matching upper bound, including the logarithm.

Tang, Han and Zhang ask about polynomial time on **raw samples** in Conjectures 2 and 3. The result here determines the rate in a restricted access model for their exact class and loss. Throughout \(p^{d/2}\ll n\ll(p/\log(2p))^d\), including their conjectured suboptimality window \(p^{d/2}\ll n\ll p^{d-1}\), their polynomial-time sample cumulant is consistent, whereas polynomially many unary queries of precision \(n\) incur constant error. Thus a lower bound in this oracle model alone cannot locate the computational threshold for raw samples. For example, empirical moment estimates on a shared sample have joint errors, while VSTAT imposes only separate tolerances. Both conjectures for raw samples remain open. [Tang–Han–Zhang, §§5.1–5.2](https://arxiv.org/html/2603.26029v4#S5)

## Experiment and bounds

Write \(\mathcal F_p=\{P:\mathbb E_P\exp((u^\top X)^2/4)\le2\ \text{for every unit }u\}\).
The target \(K_d(P)\) is the symmetric multilinear form whose value at \(u_1,\ldots,u_d\) is the joint cumulant of \(u_1^\top X,\ldots,u_d^\top X\). The loss is the supremum of the absolute multilinear error over all such unit tuples. The sub-Gaussian condition here, as in their Conjecture 2, is on the uncentered projections. A query is any measurable \(q:\mathbb R^p\to[0,1]\). With \(a=\mathbb E_Pq\), every reply in \([0,1]\) at distance at most
\[
                       \max\{1/n,\sqrt{a(1-a)/n}\}
\]
from \(a\) is legal. Clipping replies to \([0,1]\) preserves the tolerance. Guarantees must hold for every legal oracle. Here \(n\ge1\) is an integer precision parameter. One query acts on a single vector; replies need not be empirical averages of a common data set. [Feldman, Definition 1.2](https://proceedings.mlr.press/v76/feldman17b/feldman17b.pdf)

**Lower bound.** Let \(p\ge d\ge3\), and let an estimator use at most \(Q\ge1\) queries. There is a law \(P\in\mathcal F_p\) and a legal oracle under which its spectral error is at least
\[
                 c_d\min\left\{1,\frac{\max\{1,p/\log(8Q)\}^{d/2}}{\sqrt n}\right\}
                 \tag{1}
\]
with probability at least \(7/16\) over its private randomness. The law may be taken centered and isotropic, even if all its moments of degree less than \(d\) are supplied.

**Upper bound.** For every block size \(1\le k\le p\), write \(B=\lceil p/k\rceil\). There is a deterministic estimator of worst-case error
\[
                  C_d\min\{1,B^{d/2}/\sqrt n\}                         \tag{2}
\]
using at most \(C_d(B5^k)^d\log(2n)\) nonadaptive queries. The same estimator works with unknown mean and covariance within \(\mathcal F_p\).

For example take \(k=\max(1,\lfloor\log(2p)\rfloor)\). For \(n\le p^\beta\) with fixed \(\beta\), the budget in (2) is polynomial in \(p\); (1) applies to every fixed polynomial budget. The bounds then match for worst-case expected loss and for fixed failure probability \(1/3\). In particular, uniform consistency in this model is possible exactly when \(n/(p/\log(2p))^d\to\infty\) in this range.

## A bounded likelihood with a separated cumulant

Let \(G\) be the standard Gaussian law, \(b=\lfloor\sqrt{p/d}\rfloor\), \(m=b^2\). Use \(d\) disjoint blocks \(I_j\) of size \(m\). For each choice of signs \(v\) on their union define
\[
 h(y)=\tfrac12\Im\prod_{i=1}^m(1+\mathrm i y_i/b),\qquad
 H_v(x)=\prod_{j=1}^d h(v_{I_j}\odot\operatorname{sgn}x_{I_j}),
 \qquad dP_v=(1+\eta H_v)\,dG ,
\]
where \(y_i=\pm1\), \(\odot\) denotes coordinatewise multiplication and \(0<\eta\le1/4\). The value of the sign at zero is immaterial. We have \(|h|\le(1+1/m)^{m/2}/2\le\sqrt e/2<1\). Each factor has mean zero since \(h(-y)=-h(y)\). The density is normalized, lies in \([3/4,5/4]\), and \(\mathbb E_{P_v}\exp((u^\top X)^2/4)\le(5/4)\sqrt2<2\). Every monomial of degree less than \(d\) misses a block and integrates identically under \(P_v\) and \(G\). This also holds for every function of the coordinates outside a single block.

Put \(w_j=v_{I_j}/b\), embedded by zero in the other coordinates, and \(\mu=\mathbb E|N(0,1)|=\sqrt{2/\pi}\). Independence of Gaussian magnitudes and signs and the singleton Walsh coefficient \(1/(2b)\) of \(h\) give \(\mathbb E_G[(w_j^\top X)h(v_{I_j}\odot\operatorname{sgn}X_{I_j})]=\mu/2\). Thus
\[
       (K_d(P_v)-K_d(G))[w_1,\ldots,w_d]=\eta(\mu/2)^d.                \tag{3}
\]
Indeed the one-block partition term in the joint cumulant is the raw joint moment and the proper partition terms use only lower moments. The latter cancel. Even on a single direction \(u=d^{-1/2}\sum_jw_j\) the difference is \(d!d^{-d/2}\eta(\mu/2)^d\), by expanding the \(d\)-th power and keeping the terms that hit all blocks. The Gaussian target itself is zero.

## What an adaptive query can see

Take independent uniform hidden signs \(v\). Center \(q\) by \(a_0=\mathbb E_G q\), and let \(f\) be the conditional expectation of \(q-a_0\) given the used Gaussian signs. With uniform cube measure, \(\|f\|_2\le\sqrt{\operatorname{Var}_G(q)}\le\sqrt{a_0(1-a_0)}\). The correlation \(g(v)=\mathbb E_G[qH_v]\) is the convolution of \(f\) on the sign cube with the product of the \(d\) copies of \(h\). In the orthonormal Walsh basis \(\chi_S(y)=\prod_{i\in S}y_i\) this multiplies each coefficient by \(\lambda_S\). Expanding the defining product gives
\[
 |\lambda_S|=
 \begin{cases}
  2^{-d}b^{-|S|},& |S\cap I_j|\text{ odd for every }j,\\
  0,&\text{otherwise}.
 \end{cases}                                                          \tag{4}
\]
In particular all surviving degrees are at least \(d\).

We use the Bonami–Beckner inequality. For even \(s=2l\ge2\), the cube noise operator \(T_\rho\) on real-valued functions, which multiplies the degree-\(j\) coefficients by \(\rho^j\), satisfies \(\|T_\rho F\|_s\le\|F\|_2\) for \(\rho=(s-1)^{-1/2}\). Here is the even-moment proof. On one bit, averaging \((a\pm\rho b)^{2l}\) cancels the odd terms; comparison with \((a^2+b^2)^l\) follows from \(\binom{2l}{2i}/\binom li=\prod_{j=0}^{i-1}(2l-2j-1)/(2j+1)\le(2l-1)^i\). To tensorize two contractions apply the second in its coordinate, take the outer \(L^s\) norm, interchange the mixed norms by \(\|\cdot\|_{L_x^sL_y^2}\le\|\cdot\|_{L_y^2L_x^s}\) (Minkowski), then apply the first. Induction proves the estimate on the entire cube.

If \(s-1\le m\), apply this to \(F=T_\rho^{-1}g\). Parseval and (4) bound its \(L^2\) norm by \(2^{-d}((s-1)/m)^{d/2}\|f\|_2\). For larger \(s\), Cauchy–Schwarz against \(|H_v|\le1\) gives \(\|g\|_\infty\le\|f\|_2\). Thus for every such \(s\)
\[
                \|g\|_s\le D_s\sqrt{a_0(1-a_0)},\qquad
                D_s=\min\{1,((s-1)/m)^{d/2}\}.                         \tag{5}
\]

Choose the smallest even \(s\ge\log(8Q)\), and set
\(\eta=\min\{1/4,1/(4e D_s\sqrt n)\}\). For a fixed query, the Gaussian reply \(a_0\) is legal under \(P_v\) except on a fraction at most \(e^{-s}\) of all signs. Indeed Markov's inequality and (5) give discrepancy \(|\eta g(v)|\le\eta eD_s\sqrt{a_0(1-a_0)}\) outside that fraction. Both \(a_v=\mathbb E_{P_v}q\) and \(1-a_v\) are at least \(3/4\) times the corresponding Gaussian quantities, so this discrepancy is inside the VSTAT tolerance. Constant queries in Gaussian measure have identical expectations.

For each \(P_v\) fix the oracle replying \(a_0\) whenever legal and \(a_v\) otherwise. On the null use exact expectations. Fixing the estimator's random seed fixes its entire null transcript. A union bound over that transcript gives probability at least \(7/8\), over \(v\), that every reply and hence the output are identical under the two laws. Average also over the seed. On this event (3) and the triangle inequality give error at least \(\eta(\mu/2)^d/2\) under at least one of the two laws. Under the equal mixture of null and random alternative the failure probability is therefore at least \(7/16\), hence also so for some fixed law. Finally \(m\ge p/(4d)\) and \(s-1\le \log(8Q)+1\), proving (1). The transcript proof uses no norm computation by the estimator.

## Recovery from polynomially many directional moments

For \(j\le d\) and unit \(u_i\), the random variable \(Y=\prod_{i=1}^j(u_i^\top X)\) satisfies \(\mathbb E|Y|^4\le M_d\) uniformly. This follows by Hölder with exponents \(j\) and integration of the marginal tail bound \(2e^{-t^2/4}\). Each such mean admits a deterministic \(C_d/\sqrt n\) estimate from \(O(\log(2n))\) unary queries. To see it, estimate the two signs separately. For \(y=Y_+\) use the base query \(\min(y,1)\) and the layers
\[
                 q_l=\min\{1,(y-2^l)_+/2^l\},\qquad 0\le l<L,
                 \quad L=\lceil\log_2\sqrt n\rceil .
\]
The weighted sum of the layers (weights \(2^l\)) and the base equals \(\min(y,2^L)\). The clipping bias is at most \(M_d/2^{3L}\). Since \(\mathbb E q_l\le M_d\,2^{-4l}\), the total worst-case oracle error is at most \(2^L/n+(1+\sqrt{M_d}\sum_{l\ge0}2^{-l})/\sqrt n\). Apply the same calculation to \(Y_-\) and subtract. The fourth-moment bound makes the standard dyadic SQ argument summable without a logarithmic loss in precision. [Feldman, §3.1](https://proceedings.mlr.press/v76/feldman17b/feldman17b.pdf)

Partition the coordinates into \(B\) blocks of size at most \(k\). In each block take a fixed \(1/2\)-net of its unit sphere with at most \(5^k\) points (disjoint radius-\(1/4\) balls around a maximal separated set fit in the ball of radius \(5/4\)). Write \(S\) for their union embedded in \(\mathbb R^p\). In each block the closed absolute convex hull of its net contains half the unit ball by the supporting-hyperplane criterion: every unit direction has inner product at least \(1-(1/2)^2/2\) with some net point. Consequently \(B_2^p\subset 2\sqrt B\,\operatorname{absconv}(S)\), since the sum of the norms of the components of a unit vector is at most \(\sqrt B\). This is the sphere-covering step used here to recover a multilinear form. Polynomial-size hitting sets of this order are known in tensor norm approximation. [He–Hu–Jiang–Li, §2.4](https://doi.org/10.1137/22M1482391)

Estimate every joint moment on ordered tuples from \(S\) of lengths \(1,\ldots,d\) using the preceding scalar routine. Clip the answers to a fixed interval containing all true moments (for example \([-1-M_d,1+M_d]\) with \(M_d\ge1\)). For each \(d\)-tuple, plug these answers into the joint cumulant polynomial
\[
     \sum_{\pi\text{ partition of }[d]}(-1)^{|\pi|-1}(|\pi|-1)!
                  \prod_{D\in\pi}\mathbb E\prod_{i\in D}(u_i^\top X).
\]
It is Lipschitz on this bounded cube, by telescoping each finite product. Every resulting measurement \(z_{\boldsymbol u}\) therefore has error \(\le A_d/\sqrt n\), simultaneously for all legal replies.

Find a symmetric tensor \(T\) satisfying \(|T[\boldsymbol u]-z_{\boldsymbol u}|\le A_d/\sqrt n\) for each tuple. These linear inequalities are feasible because \(K_d(P)\) satisfies them. Fix any deterministic feasible selection, for example the minimum Euclidean norm solution. By multilinearity and the absolute convex hull inclusion, \(\|T-K_d(P)\|\le(2\sqrt B)^d\,2A_d/\sqrt n\). The same moment bound and partition formula give a constant bound on \(\|K_d(P)\|\); return zero if \(B^{d/2}\ge\sqrt n\). Counting tuples and layers proves (2). Nets can be fixed independently of the law and of every oracle reply. All complexity claims here count queries.

## Verification

The proof applies in all dimensions \(p\ge d\) and all orders \(d\ge3\). The accompanying exact verifier checks the finite Walsh identities, moment cancellation and signal, the even-moment coefficient comparison, convex-hull bounds and the dyadic scalar routine with rational arithmetic and negative controls. Literature comparisons and their scope are in [sources.md](sources.md).
