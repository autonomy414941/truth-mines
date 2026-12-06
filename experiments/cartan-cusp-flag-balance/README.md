# Cusp flag balance for the full diagonal action

Consider a random unimodular lattice whose law is invariant under all positive determinant-one diagonal matrices. In dimension three, if its three successive minima separate in probability along a sequence of such laws, its shortest line and shortest plane converge jointly in distribution to the **uniform law on the six coordinate flags**. Even a sequence of single compact diagonal orbits has to satisfy this conclusion.

In dimension four we construct a sequence of single compact diagonal orbits for which the corresponding law is **nonuniform**. The 24 individual probabilities are 7/192, 8/192, and 9/192, each occurring eight times.

In arbitrary dimension we give identities on every exterior power of the reflection representation of the Weyl group. The top identity has a local version. Within any Borel selection of sufficiently separated radial shapes, the two parities of the flag have approximately equal **absolute masses**, uniformly over the selection and the invariant measure.

## Reusable core & next barrier

The centered vector of logarithmic successive minima is Lipschitz along diagonal orbits. Its derivative in a deep, axis-aligned cusp nearly permutes the time coordinates. Every positive-order minor of a stationary gradient has mean zero, including after localization in its output coordinates. This supplies the determinant constraint missing from first-order drift. A clustering of two roots in a split quartic polynomial changes the unit periods and the probabilities of its shortest flags. It gives an actual nonuniform law. The exterior identities also admit a more concentrated eight-point law in dimension four. Whether lattices realize that law remains open here. Our conclusions concern flags of escaping measures and leave the classification of zero-entropy measures inside the space of lattices open.

## Statements

Let \(d\ge2\), \(H=\{t\in\mathbb R^d:\sum t_i=0\}\), \(a_t=\operatorname{diag}(e^{t_i})\), and \(X_d=\mathrm{SL}_d(\mathbb R)/\mathrm{SL}_d(\mathbb Z)\). Write \(\lambda_1\le\cdots\le\lambda_d\) for the Euclidean successive minima of \(x\in X_d\). Use the radial coordinate and depth
\[
 y_i=\log\lambda_i-\tfrac1d\sum_j\log\lambda_j,\qquad
 D=\min_{i<d}(y_{i+1}-y_i).
\]
All integrals below are against any \(A=\{a_t:t\in H\}\)-invariant Borel probability \(\mu\). No entropy, ergodicity or moment assumption is needed.

When \(D>0\), let \(V_k\) be the span of the lattice vectors of length at most \(\lambda_k\). These form a complete flag \(V\). At ties use the standard flag by convention. Write \(E_\pi\) for the flag with ordered axes \(\pi(1),\ldots,\pi(d)\). On complete flags use the sum over \(1\le k<d\) of operator-norm distances between orthogonal projections onto the two \(k\)-planes. Let \(\pi(x)\) index a closest coordinate flag (lexicographic tie rule), \(\delta(x)=\operatorname{dist}(V(x),E_{\pi(x)})\), and put \((P_\pi t)_j=t_{\pi(j)}\). All these functions are Borel, as can be seen by enumerating lattice vectors in local matrix charts.

**Theorem 1 (quantitative flag balance).** For \(R\ge1\) and \(1\le r\le d-1\),
\[
 \int_{\{D\ge R\}}\delta\,d\mu\ \le C_d/R,\qquad
 \left\|\int \bigwedge\nolimits^r(P_\pi|_H)\,d\mu\right\|
 \le C_d\big(\mu\{D<R\}+1/R\big).
 \tag{1}
\]
Thus, along any sequence of invariant probabilities for which \(D\to\infty\) in probability, every subsequential flag limit is supported on the coordinate flags and annihilates all these exterior powers. In dimension three, for each permutation,
\[
 \big|\mu\{\pi(x)=\pi\}-1/6\big|
 \le C_3\big(\mu\{D<R\}+1/R\big).
 \tag{2}
\]

**Theorem 2 (radially resolved parity).** For each \(R\ge1\) and every Borel \(h:H\to[-1,1]\) supported where \(\min_i(y_{i+1}-y_i)\ge R\),
\[
 \left|\int h(y(x))\,\mathrm{sgn}(\pi(x))\,d\mu(x)\right|\le C_d/R.
 \tag{3}
\]
This is a total variation estimate on the signed radial distribution. It applies to measures spending arbitrarily little time in the regular cusp. A conditional relative-frequency estimate for a radial set of mass \(m>0\) divides the error by \(m\).

**Corollary (all dimensions).** Let \(\mu_n\{D<R\}\to0\) for every fixed \(R\), and let \(\Pi\) have any subsequential limit law of \(\pi(x)\) under these invariant probabilities. For any fixed relabeling \(\sigma\), the probability that \(\sigma^{-1}\Pi\) is a single \(d\)-cycle is exactly \(1/d\), and \(\Pr(\Pi=\sigma)\le 2^{1-d}\).

The hypothesis \(D\to\infty\) asks that *each* consecutive ratio diverge in probability. Escape of mass alone only controls departure from compact sets. In dimension two the top identity assigns mass one half to each ordering. Thus four is the first dimension in which universal uniformity fails under the stated hypothesis.

## Stationary minors

Suppose an \(\mathbb R^m\)-action preserves a probability and a measurable finite-valued map \(Y\) into \(\mathbb R^q\) is uniformly Lipschitz on its orbits. Write \(\partial_v\) for differentiation along an orbit in direction \(v\). Orbitwise differentiability is measurable by rational difference quotients and the uniform Lipschitz bound. Orbit derivatives exist at time zero almost everywhere by Rademacher's theorem, Fubini's theorem and invariance: the probability of failure is the same at every time and its integral over a unit cube is zero. Take any \(r\) output linear coordinates \(Z_i=\ell_i(Y)\) and any \(r\) fixed input directions \(v_j\). Then
\[
 \int h(Z)\det(\partial_{v_j}Z_i)_{i,j=1}^r\,d\mu=0
 \tag{4}
\]
for every bounded Borel \(h:\mathbb R^r\to\mathbb R\).

First smooth \(Z\) on each orbit with a fixed compactly supported smooth convolution kernel of integral one. The result \(U\) has bounded derivatives of every positive order: subtract \(Z(x)\) in the integral against each differentiated kernel. For \(h\) smooth of compact support, set \(B(z)=\int_{-\infty}^{z_1}h(s,z_2,\ldots,z_r)\,ds\). Both \(B\) and its first derivatives are bounded. Replacing the first row of the Jacobian of \(U\) by the derivatives of \(B(U)\) multiplies its determinant by \(h(U)\). If \(C_{1j}\) denotes the original first-row cofactor, this new determinant equals
\[
 \sum_j \partial_{v_j}\big(B(U)C_{1j}\big).
\]
Indeed the sum of the derivatives of the cofactors vanishes: terms containing any second derivative pair off with opposite signs by interchanging the two differentiated columns. This includes \(r=1\), with cofactor 1. Stationarity makes the integral of each derivative zero by bounded difference quotients and invariance. Shrink the smoothing radius to zero. The values converge pointwise; the smoothed derivatives converge almost everywhere at orbitwise Lebesgue points of the weak derivatives, again by Fubini and invariance. Uniform first-derivative bounds give dominated convergence. The finite signed pushforward of the Jacobian against \(Z\) therefore vanishes on smooth compactly supported tests, hence on all bounded Borel tests. This proves (4) even for unbounded heights.

## Geometry of successive minima

We use two estimates, one averaged along a single regular flow and one pointwise.

**Time spent away from the axes.** For any complete flag \(W\), let \(b_i=2^i-d^{-1}\sum_j2^j\). Then
\[
 \int_{\mathbb R}\operatorname{dist}(a_{sb}W,\{E_\pi\})\,ds\le C_d .
 \tag{5}
\]
In each exterior degree \(k\) the coordinate Plücker weights \(b_I=\sum_{i\in I}b_i\) are distinct. Under the flow, absolute Plücker coordinates \(c_I\) become \(c_I e^{s b_I}\). At a given time choose a largest coordinate. The sine of the angle to that coordinate wedge line is bounded by the sum of all smaller-to-largest ratios. Each ratio is covered by the sum over unordered pairs of nonzero coordinates of
\[
 \min\big((c_I/c_J)e^{s(b_I-b_J)},(c_J/c_I)e^{-s(b_I-b_J)}\big).
\]
Its integral per pair is \(2/|b_I-b_J|\), including arbitrary shifts of the crossing time. The projection distance of the planes is at most the wedge-line sine: in principal angles the two quantities are the maximum sine and \(\sqrt{1-\prod\cos^2\theta_i}\). If all the chosen coordinate planes are within \(1/4\) of their flag planes, they are nested. Indeed \((I-Q_{k+1})Q_k\) has norm at most \(1/2\) for these coordinate projections by comparison to the nested flag projections, and equals one for nonnested coordinate planes. Otherwise the bounded flag distance is at most \(4(d-1)\) times the sum of the wedge errors. Summing proves (5).

Each \(\log\lambda_i(a_t x)\) changes by at most \(\|t\|_\infty\) from its value at zero, by the singular value bounds on \(a_t\). Take \(T=R/(8\|b\|_\infty)\). If a segment \(a_{sb}x,\ 0\le s\le T\), encounters \(D\ge R\) at \(s_0\), the full flag everywhere on this segment is the translate of the flag there. Indeed the transformed short basis vectors of orders up to \(k\) have length at most \(e^{T\|b\|_\infty}\lambda_k\); every transformed vector outside their span has length at least \(e^{-T\|b\|_\infty}\lambda_{k+1}\), strictly larger. Thus (5) bounds the integral on the portion with \(D\ge R\) by \(C_d\) on *every* segment. Average over \(x\), use stationarity, and divide by \(T\). This proves the first estimate in (1). Mor's Propositions 2.2, 3.13 and 3.17 use exterior coordinates, transport of short subspaces, and an exceptional-set estimate for cusp orientations. The higher minors below use several commuting times.

**The orbit derivative.** For \(D>0\) choose independent vectors \(v_i\) of lengths \(\lambda_i\) spanning the short flag in order. At an orbit differentiability point the derivative of \(\log\lambda_i\) is
\[
 t\longmapsto\sum_j t_j(v_i)_j^2/\|v_i\|^2 .
 \tag{6}
\]
In a neighborhood of zero the first \(i-1\) selected vectors stay strictly shorter than the \(i\)th, so the smooth candidate \(\log\|a_t v_i\|\) majorizes \(\log\lambda_i(a_t x)\) with equality at zero. Their derivatives must agree there. This also handles ties between different vectors attaining the same minimum.

Let \(L_i=V_i\ominus V_{i-1}\), with \(V_0=0,V_d=\mathbb R^d\). The projection of \(v_i\) on \(V_{i-1}\) has norm at most \((i-1)\lambda_{i-1}/2\) for \(i>1\). In fact one can round its coefficients in \(v_1,\ldots,v_{i-1}\) to integers and leave a remainder of at most that norm. Subtracting the corresponding lattice vector from \(v_i\) cannot shorten \(v_i\), by the defining property of \(\lambda_i\). The projection onto \(L_i\) itself differs from projection onto the corresponding coordinate line by at most the sum of the errors in \(V_i,V_{i-1}\), by subtracting their projections. Hence the line projection of \(v_i\) differs from the axis projection by \(O_d(e^{-D}+\delta)\). Comparing diagonal entries in (6), then centering the rows to differentiate \(y\), gives
\[
 \|D_A y-P_\pi|_H\|\le C_d(e^{-D}+\delta)\qquad(D>0).
 \tag{7}
\]
Both matrices have bounded norm globally wherever the derivative exists.

Apply (4) with \(Y=y\), \(h=1\), to each minor on \(H\). Exterior powers are Lipschitz on bounded matrices in fixed dimension. Equations (5)–(7) prove the second inequality of (1), including the contribution of \(D<R\). For the top determinant take the same oriented orthonormal coordinates on the input and output \(H\). Equation (4) with the given radial weight gives exact zero. On its support (7) compares the determinant to \(\det(P_\pi|_H)=\mathrm{sgn}(\pi)\) with integrated error \(O_d(e^{-R}+1/R)\). This proves (3).

## Reading the Weyl identities

In dimension three let \(q_\pi=\mu\{\pi(x)=\pi\}\) and \(e=\mu\{D<R\}+1/R\). Extending the first moment matrix from \(H\) to \(\mathbb R^3\) gives \(\sum q_\pi P_\pi=\mathbf1\mathbf1^\top/3+O(e)\) because every permutation fixes constants. Each even permutation and each odd one agree at exactly one position, where they exhaust the two possibilities with that image. Thus every such pair has total mass \(1/3+O(e)\). The top identity says the total even mass is \(1/2+O(e)\). Summing the pair identities over either parity proves (2); together with the angular estimate this gives weak convergence of the actual flags. The uniform law on just the three even permutations satisfies the first moment exactly and fails the top identity.

In all dimensions, average \(\det(I\pm P_{\sigma}^{-1}P_\Pi|_H)\) in the limit. Each positive-degree term is a trace against an exterior moment and hence zero; the mean is one. For the minus sign the determinant is zero for a permutation with more than one cycle; for a single cycle it is \(d\), by dividing \(z^d-1\) by \(z-1\) at \(z=1\). The order convention for permutation matrices may reverse the product; the resulting relative permutations have the same cycle type. For the plus sign the determinant is nonnegative (real eigenvalues are \(\pm1\) and other eigenvalues occur in conjugate pairs), and it equals \(2^{d-1}\) at \(\Pi=\sigma\). This proves the corollary.

In dimension four the uniform law on the eight symmetries of a square satisfies all the exterior identities. The average is the projection onto the invariant vectors in each exterior power. Transitivity kills the standard representation's invariant vectors, and the presence of a transposition kills the sign representation's. In exterior degree two the representation is the standard representation twisted by sign, by the three-dimensional Hodge star. A vector transforming by sign vanishes at any coordinate fixed by an odd group element, and a diagonal reflection fixing each prescribed vertex exists. Thus this formal law even attains the bound \(2^{1-d}\) for \(d=4\). These algebraic checks place a limit on what the unweighted identities alone can prove.

## Compact orbits realizing full separation

We use the Cassels–Shapira family, also described by Solan and Yifrach. We give a direct calculation to exhibit all gaps simultaneously and to distinguish the general measure constraint from symmetry specific to this example.

Let \(\theta\) be a root of \(\prod_{i=1}^d(X-iM)-1\) for integers \(M\to\infty\). The \(d\) real roots satisfy \(\theta_i=iM+O_d(M^{1-d})\) and \(|\theta_i-iM|\asymp_d M^{1-d}\): set \(s_i=\operatorname{sgn}\prod_{j\ne i}(i-j)\). At \(iM\) the product is zero, and at \(iM+s_i C_d M^{1-d}\) it exceeds two for fixed large \(C_d\) and sufficiently large \(M\). The resulting brackets are disjoint, and the root equation gives the lower bound. The polynomial is irreducible for large \(M\). A proper monic integral factor takes value \(\pm1\) at each \(iM\), whereas for an index belonging to the complementary factor every root of the first factor is at distance \(\gg_d M\) from \(iM\). Embed the power-basis order \(\mathbb Z[\theta]\) in its real embeddings, and normalize covolume to one. The normalization factor is \(\asymp_d M^{-(d-1)/2}\) by the Vandermonde determinant.

Write \(\ell_i=(\log|\theta_j-iM|)_j\). The squared units give diagonal periods \(2\ell_i\); the first \(d-1\) are independent since \(\ell_i/\log M\to\mathbf1-d e_i\). Their parallelepiped covers the compact orbit with constant multiplicity (the stabilizer is discrete since the lattice stabilizer is discrete). Its uniform pushforward is the orbit probability. Each translation by a single \(\ell_i\) acts on the original lattice by coordinate signs, since multiplication by the unit is a lattice automorphism. Here a point of \(X_d\) is an underlying lattice of covolume one, so the sign change can have either determinant. Such signs preserve lengths and distances to coordinate flags. It suffices to sample \(\sum_{i<d}u_i\ell_i\), with independent uniform \(u_i\in[0,1)\), and put \(u_d=0\).

Write \(\tau\) for the ascending order of the \(u_i\), and \(t_i=\sum u_j-du_i\). For almost every choice, \(t_{\tau(1)}>\cdots>t_{\tau(d)}\) and their spread is strictly less than \(d\). Use the integral Newton basis \(\prod_{\ell<j}(\theta-\tau(\ell)M)\) for \(1\le j\le d\), monic in each degree. In column \(j\), row \(i\) has size before normalization and diagonal scaling comparable to \(M^{j-1}\) if \(i\) has not yet been used, and \(M^{j-1-d}\) otherwise. After scaling, row \(\tau(j)\) dominates every other row in that column by a positive power of \(M\). The inequalities on \(t\) give this both for earlier and for later rows. Hence the lattice is a left \(I+o(1)\) deformation of an axis lattice with coordinate lengths \(M^{b_i+o(1)}\), where
\[
 b_i=\textstyle\sum_j u_j-du_i+\#\{j:u_j<u_i\}-(d-1)/2 .
\]
For almost every \(u\) the \(b_i\) are distinct (finitely many proper affine hyperplanes on each ordering cell). Singular-value comparison gives the ordered \(b_i\) as the limiting log minima divided by \(\log M\). The flag converges to the axes ordered by \(b_i\): for a prefix, the deformed axis basis there is short, and every lattice vector outside that span has length at least \((1-o(1))\) times the next axial length. Dominated convergence gives \(D\to\infty\) in probability. The limiting flag is uniform in every dimension in this example: taking all \(d\) circle points independently uniform and subtracting the last one modulo 1 produces the sampling above. This rotation leaves each \(b_i\) unchanged, since the change in rank cancels the integer wrap in \(\sum u_j-du_i\). Before the rotation the labeled vector is exchangeable.

## A quartic orbit with a nonuniform flag law

**Theorem 3.** Normalize the real embedding lattice of the polynomial order generated by a root of
\[
 X(X-1)(X-M)(X-2M)-1
\]
to covolume one, where \(M\) tends to infinity through integers. Label the coordinates by the roots near \(0,1,M,2M\) in this order. For all sufficiently large \(M\) its diagonal orbit is compact. For the invariant probabilities on these single orbits, \(D\to\infty\) in probability. In the limiting law the probability of any specified coordinate flag is given by the positions of axes 1 and 2 in its increasing order of minima.

| Unordered positions of axes 1 and 2 | Probability of that flag |
| --- | ---: |
| 1 and 2, or 3 and 4 | 7/192 |
| 1 and 3, or 2 and 4 | 8/192 |
| 1 and 4, or 2 and 3 | 9/192 |

**Root scales and periods.** Put \(a=(0,1,M,2M)\) and \(B_i=\prod_{j\ne i}(a_i-a_j)\). At \(a_i\) the polynomial has value \(-1\). At \(a_i+2/B_i\) the product before subtracting one tends to 2, since every relative correction \(2/[B_i(a_i-a_j)]\) tends to zero. The four disjoint brackets isolate all four roots. At the root \(\theta_i\) in bracket \(i\), the defining equation now gives \(\theta_i-a_i=(1+o(1))/B_i\). For irreducibility, a proper monic integral factor would cut the four roots into two nonempty sets. The graph of pairs of centers at distance at least \(M-1\) is connected. Choose a crossing edge and evaluate the factor at the exterior center of that edge. One factor in this product has magnitude \(\gg M\) and the others are bounded away from zero, whereas the integer value must divide \(-1\). The Vandermonde covolume is \(M^{5+o(1)}\).

Write \(v_i=\lim_{M\to\infty}\ell_i/\log M\) with \(\ell_i=(\log|\theta_j-a_i|)_j\). The rows are
\[
 (-2,0,1,1),\quad (0,-2,1,1),\quad (1,1,-3,1),\quad (1,1,1,-3).
\]
The first three are independent by the determinant below. The squared units supply three independent periods for large \(M\), so Haar sampling with coordinate signs discarded is again \(\sum_{i=1}^3u_i\ell_i\) for uniform \(u\) on the unit cube. The limiting coordinate \(t=\sum u_i v_i\), modulo integral combinations of the first three rows, is Haar on a three-torus. Changing the representative of this limiting point by an integral combination means applying the *same* combination of actual log-units at each finite \(M\). The finite lattices change only by coordinate signs. In computations with exponents a common scalar shift of all four coordinates of \(t\) preserves every comparison.

**Newton charts.** For a chosen representative start with four heights \(h=t\). In the first column choose the unique coordinate \(i\) of largest height, record its height and label, and replace \(h\) by \(h+v_i\). Repeat until four labels have been recorded. The labels specify a monic integral Newton basis even if some repeat: the next column is obtained by multiplying the previous polynomial by \(X-a_i\). The updated heights are precisely the new coordinate exponents before the common covolume normalization. When all four winners are distinct, the columns have unique dominant coordinates in distinct rows. Dividing each column by its signed dominant coordinate and ordering the columns by their rows thus gives a matrix tending to the identity. As in the preceding proof, when the four recorded heights are distinct their increasing order gives the limiting flag, and all successive gaps diverge. The covariance under fixed coordinate signs holds for the flag distances as well as for the minima.

**Finite volume computation.** Use coordinates \(t_i-t_4\), \(i\le3\). The period rows are \((-3,-1,0),(-1,-3,0),(0,0,-4)\). Representatives for the integer points modulo periods are \((r,0,s)\), \(0\le r<8,\ 0\le s<4\): the first two coordinates have index eight, and the first coordinate vector has order eight. Their translates of the unit cube give a fundamental region up to boundaries. Subdivide each into the six simplices specified by the order of the three fractional parts. The resulting 192 open cells have equal Haar volumes and cover almost every point.

One can also see the existence of a chart almost everywhere without enumeration. Put \(a=t_1-t_2,\ b=t_1-t_3,\ c=t_1-t_4\). In these coordinates the period lattice is generated by \((2,-1,-1),(0,4,0),(0,0,4)\), so use the box \(0<a<2,\ 0<b,c<4\) up to boundaries. Subtract a common constant to set \(t_1=0\). The first winner is 1. After \(j\) picks, unused labels 3 and 4 have heights \(j-b,j-c\); after being picked these heights decrease by four relative to the unused formula. While label 2 is unused its height \(j-1-a\) exceeds the height \(j-3\) of label 1. A used label 3 or 4 has height below \(j-4\). Once 2 is used, both paired labels have height at most \(j-4\). Consequently each step picks a fresh label, with the three after the first ordered by increasing \(a+1,b,c\). Comparisons are strict off the integer walls. This box gives a single Newton chart algorithm on a fundamental region.

Here is a reproducible enumeration in the difference coordinates \(t_i-t_4\). On each cell test the following translations, given as coefficients of the first three unit rows,
\[
 (0,0,0),\ (1,-1,0),\ (2,-1,0),\ (1,0,0),\ (0,-1,0),\ (2,0,0),\ (-1,0,0).
\]
At its barycenter run the four Newton steps until a translation gives four different winners. In that chart test all the winner inequalities and the increasing-height order weakly at each of the four closed vertices and strictly at the barycenter. All comparisons are affine on the chart. Nonnegativity at the vertices and positivity at the barycenter imply strict positivity throughout the open simplex. Grouping the cells by the resulting flag gives the counts in the table. [verify.py](verify.py) gives the complete finite arithmetic of this step. Thus almost every torus point has a chart with strict comparisons. Coupling all \(M\) by the same \(u\) and using dominated convergence proves both the table and separation in probability.

The independent computation uses the coroot lattice in the coordinates \(t_1,t_2,t_3\). Its index-eight quotient by the periods gives eight copies of the 24 affine Weyl chambers in a coroot domain. It identifies usable Newton bases by comparing their norm exponents to the Vandermonde exponent. All comparisons between different coordinate labels have integer offsets, so their signs are constant on each open alcove. The two enumerations and their controls can be replayed from this directory.

```sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
python3 -E -B -O independent_quartic.py
```

See [sources.md](sources.md) for prior work and [audit.md](audit.md) for independent checks.
