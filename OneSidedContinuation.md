# A one-sided continuation criterion on maximal asymptotically flat and closed CMC vacuum slices

**Paper proof for independent audit.** This addresses the foliation question at the end of Burtscher–Grant–LeFloch, [arXiv:1105.0168, §4](https://arxiv.org/abs/1105.0168). No formal proof is claimed. In the asymptotically flat case the finite-integral argument uses the transported curl estimate proved in the companion manuscript. The logarithmic result below has a separate proof. The principal advance examined here is the nonintegrable logarithmic regime and closing its lapse estimates. The AF finite-integral implication by itself has a short route through fixed-noncollapse KRS. The AF compact-strip decay and global coordinate assumptions are stronger than the initial weighted class alone in Parlongue. See MemoryOfCompression.md for a stronger AF rate by another method.

## The statement and its limits

Work with a smooth $3+1$ vacuum evolution with normal coordinates $\mathbf g=-n^2dt^2+g(t)$, $\partial_t g=-2nk$, on $[t_0,t_*)$ with finite $t_*$. Treat either setting.

* **AF.** A global normal maximal foliation with $n\to1$ at spatial infinity as in [Parlongue, arXiv:1004.4309, Theorems 1.1.1–1.1.5](https://arxiv.org/abs/1004.4309). Take smooth complete data on $\mathbb R^3$ satisfying his initial conditions including (10)–(11), (G1), the finite isoperimetric constant, $\mathrm{Ric}\in H_{2,1}, k\in H_{3,1}$ and finite initial spacetime curvature energy. For transparent integrations assume on each compact time subinterval $g-I=O_5(r^{-1}), k=O_4(r^{-2}), n-1=O_5(r^{-1}), \partial_t n=O_1(r^{-1})$ in exterior normal coordinates, where each spatial derivative gains a power. No uniformity at $t_*$ is assumed. These are classical smooth decay assumptions. The initial decay in Parlongue is stronger than general weighted data for cosmic censorship.
* **CMC.** Smooth closed Cauchy slices as in [Wang, arXiv:1004.2938, Theorem 1.1](https://arxiv.org/abs/1004.2938), $\operatorname{tr}k=t$, $t_0<t_*<0$.

In an orthonormal spatial frame let $D=n((\operatorname{tr}k)I-2k)$ and $S$ the cross-product matrix of the spatial gradient of $n$. Put
$$
 P(t)=\sup_{\Sigma_t}\max\left(0,\lambda_{\max}
 \begin{pmatrix}D&-S\\ S&D\end{pmatrix}\right).
$$
The sign choice for $S$ does not matter. This is the positive-part form of the critical root in Burtscher–Grant–LeFloch, Proposition 2.5. The negative part of the largest eigenvalue is bounded by the trace and lapse bound below.

**Theorem.** The evolution extends past $t_*$ with its foliation if either
$$
 \int_{t_0}^{t_*} P\,dt<\infty \tag{I}
$$
or, writing $\tau=t_*-t$, $R=t_*-t_0$, for a sufficiently small absolute $\epsilon>0$,
$$
 \limsup_{r\downarrow0}
 \frac{\int_r^R v P(t_*-v)^2\,dv}{\log(R/r)}<\epsilon^2. \tag{II}
$$
In particular no uniform lower lapse bound is an input. The trace condition is essential to this argument. In these gauges the one-sided matrix restriction actually controls the full lapse-weighted deformation. We do not claim an arbitrary-slicing theorem. The conclusion is extension at a finite endpoint of a global foliation, not completeness of future null infinity. A change of time parametrization is not allowed.

## 1. Uniform estimates with a small polynomial loss

Use $T=n^{-1}\partial_t$, $G=\mathbf g+2T^\flat\otimes T^\flat$, $W=\mathbf{Rm}$, $\nabla$ for spacetime and $\mathcal D$ for spatial differentiation. Let
$$
 H=|\nabla T|_G=(|k|^2+|\mathcal D\log n|^2)^{1/2},\quad
 L(t)=\sup n H,\qquad Q(t)=1+\int_{t_0}^t L .
$$
The lapse equation $(-\Delta+|k|^2)n=c$ has $c=0$ in AF and $c=1$ in CMC. The maximum principle gives $0<n\le1$ or $0<n\le 3/t_*^2$, respectively. The six eigenvalues above have sum $2n\operatorname{tr}k$. Thus each lies between $2n\operatorname{tr}k-5P$ and $P$, which bounds both blocks. Consequently
$$
 L\le C P+C_{\rm data}.
$$
Here and below constants with subscript data can depend also on the fixed time interval. Under (I) $Q$ is bounded. Under (II) $Q\le C_{\rm data}+C\epsilon\log(R/\tau)$ by Cauchy-Schwarz.

For bookkeeping call a bound **controlled** if it is at most $C_{\rm data}\exp(CQ(t))$ with a numerical exponent independent of the particular solution. We only use finitely many fixed powers and products. Thus each such bound is uniform under (I), and costs an arbitrarily small fixed power of $\tau^{-1}$ under (II) by choosing $\epsilon$ sufficiently small. We detail why the exponents in this convention need no data-dependent constants.

Metric comparison along $\partial_t$ gives $e^{-2Q}g_0\le g\le e^{2Q}g_0$. The scalar $L^6$ Sobolev constant and $W^{1,6}\to L^\infty$ constant are therefore controlled by direct comparison with the initial metric (use homogeneous $L^6$ Sobolev in AF for decaying functions). Kato gives the tensor estimates for spatial tensors. In CMC the volume is nondecreasing since $\partial_t d\mu=-nt\,d\mu$ with $t<0$. It has an upper bound by $n\le 3/t_*^2$ on this finite interval. Write $w_j$ for the square root of the Maxwell flux of $\nabla^j W$ using $T$ for multiplier and spectator metric $G$, equivalent to $\||\nabla^j W|_G\|_2$. For $j=0,1,2$ the vacuum Bianchi estimate is
$$
 w_0'\le C L w_0,\qquad w_1'\le C L w_1+C\|n|W|_G^2\|_2,\qquad
 w_2'\le C L w_2+C\|n|W|_G\|_\infty w_1. \tag{1}
$$
Indeed commuting the vacuum curl and divergence gives respectively zero, $W*W$, $W*\nabla W$. Differentiating the observer contractions costs $H$ and the spacetime volume contributes $n$. This is §1 of TransportedCurvature.md without a lateral boundary. The AF decay makes outer fluxes vanish by exhaustion (time derivatives of curvature through order two follow from Bianchi in the normal frame, or the evolution and lapse equations). Regularize square roots at zero. Thus $w_0$ is controlled.

The spatial Codazzi and Gauss equations give controlled $\|\mathcal D k\|_2,\|k\|_4,\|\mathrm{Ric}(g)\|_2$. Here are details to avoid relying on estimates that assume a continuation criterion. With $m=\operatorname{tr}k$, $\operatorname{div} k=0$, and eigenvalues $\lambda_i$ of $k$, integration of the squared antisymmetric derivative gives
$$
 \tfrac12\|\mathcal D_i k_{jl}-\mathcal D_j k_{il}\|_2^2
 =\|\mathcal D k\|_2^2+\int\sum_{i<j}\sec_{ij}(\lambda_i-\lambda_j)^2 .
$$
This follows by integrating the cross term and commuting the divergence. Since $\sec_{ij}=\mathbf{sec}_{ij}-\lambda_i\lambda_j$, the extrinsic contribution is $|k|^4-m\sum_i\lambda_i^3$. Absorb by Young, with $\int m^4$ zero or bounded. The left side is bounded by $Cw_0^2$ and the ambient curvature term by $Cw_0\|k\|_4^2$. Gauss gives the Ricci assertion, and Sobolev controls $\|k\|_6$.

In AF we also need $\|k\|_2$. Put $K=1+\|k\|_2$. Testing the lapse equation by $1-n$ gives $\|\mathcal D n\|_2\le K$ (in CMC test by $n$ for a constant bound). Scalar Bochner and interpolation give, with $B$ a controlled quantity allowed to increase by fixed powers,
$$
 X^2=\|\mathcal D^2 n\|_2^2\le B(1+\|\mathcal D n\|_4^2)
 \le B(1+K^{1/2}(X+K)^{3/2}),
$$
so $X\le B(1+K)$. The evolution $\partial_t k=-\mathcal D^2 n+n(\mathrm{Ric}+mk-2k^2)$ implies $K'\le (C L+B)K$ in AF. The integral of $B$ is bounded by a data constant for small enough $\epsilon$, since $B=O_{\rm data}(\tau^{-1/2})$ suffices here. Hence $K$ and $X$ are controlled. In CMC $K$ already follows from volume.


## 2. Logarithmic lapse derivatives without a lower lapse bound

Put $q=\log n$, $w=|\mathcal D q|^2$, $V=|k|^2$. Then $\Delta q=V-c/n-w$. In CMC integration gives $\int w+\int n^{-1}=\int V$. In AF integrate on large coordinate balls. The outward flux of $q$ has nonnegative limit because the flux of $n$ equals $\int Vn$ in the limit and the difference tends to zero by decay. Thus $\|\mathcal D q\|_2$ is controlled in either case.

The scalar Bochner identity gives
$$
 \tfrac12\Delta w=|\mathcal D^2 q|^2+\mathcal D q\cdot\mathcal D V+
 (c/n)w-\mathcal D q\cdot\mathcal D w+\mathrm{Ric}(\mathcal D q,\mathcal D q).
$$
Test by $w^3$. The drift integrates to $\frac14\int w^4(V-c/n-w)$. Use $|\mathcal D^2 q|^2\ge(\Delta q)^2/3$ and $(w+c/n-V)^2\ge(7/8)(w+c/n)^2-7V^2$. The coefficient $7/24-1/4$ is positive. The $c/n$ drift is absorbed by the positive $(c/n)w$ term. Dropping positive terms,
$$
 \|\mathcal D(w^2)\|_2^2\le C\int
 \left(V^2w^3+|\mathcal D V|w^{7/2}+|\mathrm{Ric}|w^4\right).
$$
Consequently writing $u=\sqrt w$,
$$
 \|u\|_{24}^8\le B\left(\|u\|_{18}^6+\|u\|_{21}^7+
                 \|u\|_{16}^8+\|u\|_8^8\right).
$$
Indeed $V\in L^3$, $\mathcal D V\in L^{3/2}$ with controlled norms, and the final term is needed only on closed slices. Interpolate each between 2 and 24, so every power of $\|u\|_{24}$ on the right is strictly below 8. This proves controlled $\|H\|_6$.

In particular under (I) the lapse is bounded below. In AF apply $W^{1,6}\to L^\infty$ to $q$ using $\|q\|_6\le B\|\mathcal D q\|_2$. In CMC the same bounds hold after subtracting the initial-metric mean by Poincaré and metric comparison. There is a point with $n$ bounded below by the integral bound on $1/n$ and volume lower bound. This controls the constant too. Under (II) we do **not** exponentiate a growing bound for $q$ at this stage.

We also need
$$
 \|\dot n\|_\infty\le B(1+L),\qquad \dot n=\partial_t n. \tag{2}
$$
Differentiate the lapse equation. Using $\partial_tg=-2nk$, $\operatorname{div}k=0$, spatial constancy of $m$ and the evolution of $k$ yields
$$
 (\Delta-V)\dot n=-4n k:\mathcal D^2 n-2k(\mathcal D n,\mathcal D n)
 +m|\mathcal D n|^2+2n^2\mathrm{Ric}:k+2n^2 V m .
$$
The right hand side $F$ has $\|F\|_{6/5}\le B$ by Hölder (use $k\in L^3$, $\mathcal D n\in L^4$, and the preceding bounds) and $\|F\|_2\le B(1+L)$ by taking $nk$ or $\mathcal D n$ in supremum. Testing by $\dot n$ and using Sobolev, with $V\ge t_*^2/3$ in CMC, gives controlled $\|\mathcal D\dot n\|_2+\|\dot n\|_6$. Thus $\|\Delta\dot n\|_2\le B(1+L)$ using $\|V\|_3$. Bochner and interpolation as for $X$ give $\|\mathcal D^2\dot n\|_2\le B(1+L)$, proving (2). All integrations above can first be done on proper compact time strips using spatial cutoffs. In particular the AF boundary term from testing by $\dot n=O(r^{-1})$ is $O(r^{-1})$. For Bochner on $\dot n$ integrate the divergence of $\mathcal D^2\dot n(\mathcal D\dot n,\cdot)-(\Delta\dot n)d\dot n$ with a squared cutoff of radius $r$, absorb the Hessian error at cost $C r^{-2}\int|\mathcal D\dot n|^2$ and a fraction of its square, and then exhaust. For the Ricci term use $\int |\mathrm{Ric}|\,|\chi_r\mathcal D\dot n|^2\le B\|\chi_r\mathcal D\dot n\|_4^2$. Interpolate between 2 and 6 and apply Sobolev to $\chi_r\mathcal D\dot n$ with derivative error $C r^{-1}\|\mathcal D\dot n\|_2$. Young absorbs a further small fraction of the cutoff Hessian square, with bounded remainder independent of the radius. This needs no assumed decay of the second derivative at infinity.

## 3. The constant-time-weight curl estimate for (II)

In this section assume (II). For $Z=|W|_G$ the spatial estimates imply
$$
 \|Z\|_6\le B(1+w_1),\qquad \|Z\|_{18/5}^3\le B(1+w_1)^2. \tag{3}
$$
Indeed $|\mathcal D Z|\le C(|\nabla W|_G+H Z)$, and $\|H Z\|_2\le B\|Z\|_3$ is absorbed by interpolation with the controlled $\|Z\|_2$. Use the regularization $\sqrt{|W|_G^2+\delta^2}-\delta$ for scalar Sobolev and pass to zero, preserving decay at infinity. There is no pointwise $H$ cost in (3).

For $I=[s,s+l]$ in a block $\tau\in[d,2d]$ take
$$
 X_I^2=l\int_I\|n Z^2\|_2^2 dt,\quad
 a^2=l\int_I(1+L)^2dt,\quad M=1+\sup_I w_1.
$$
The key estimate is
$$
 X_I^2\le C a M X_I+B_d\,l(1+a)M^2. \tag{4}
$$
The first constant is numerical. Here $B_d$ is bounded by a controlled quantity at the block end and may increase by fixed powers.

Use $A_{abc}=W_{abcd}T^d=\pm(\operatorname{curl}\nabla T^\flat)_{abc}$. Then $|A|_G\asymp Z$ by vacuum reconstruction in three spatial dimensions. Integrate this curl by parts in spacetime against $l n Z^2 A^{\sharp_G}$ with no time cutoff. Each endpoint term is bounded by
$$
 C l\int n H Z^3\,d\mu_g\le C l\|n\|_\infty\|H\|_6\|Z\|_{18/5}^3
 \le B_d l M^2.
$$
The spacetime volume is $n\,dt\,d\mu_g$. Differentiating curvature costs at most
$$
 C l\int_I L\|n Z^2\|_2 w_1\,dt\le C a M X_I .
$$
Differentiating observer or metric contractions costs $C l\int_I\int n^2H^2 Z^3$. Extract one $nH$ in supremum and use $\|H\|_6\|Z^3\|_{6/5}$, with $\|n\|_\infty$ in $B_d$. The spatial derivative of $n$ costs the same since $|\mathcal Dn|\le nH$. The normal derivative costs $C l\int_I\int |\dot n| H Z^3$. By (2), (3) all these terms together are bounded by $B_d l a M^2$. This proves (4) with no lower lapse input.

By (1) and Cauchy-Schwarz, $M\le1+w_1(s)+C a M+C X_I$. From (4), for $a\le a_0\le1$,
$$
 M\le 1+w_1(s)+C(a+\sqrt{B_d l})M.
$$
Choose $a_0$ sufficiently small numerically, and work sufficiently late so $B_d d$ is small by the absolute choice of $\epsilon$. Absorption gives
$$
 M\le (1+C a+C\sqrt{B_d l})(1+w_1(s)). \tag{5}
$$
There is no fixed factor greater than one at each new scale.

On the block put $a_d^2=d\int(1+L)^2$. Subdivide into $m_d=\max(1,\lceil a_d^2/a_0^2\rceil)$ equal pieces, so $a\le a_0$ on each. Since $\sum a^2=a_d^2/m_d$, we have $\sum a\le a_d$. Up to a last block with $N=1+\log(R/d)$, hypothesis (II) gives $\sum a_d^2\le C_{\rm data}+C\epsilon^2 N$. Hence $\sum a_d\le C_{\rm data}(\epsilon)+C\epsilon N$ by Cauchy-Schwarz and Young, fixing the absolute $\epsilon$ first. Also $\sum_I\sqrt{B_d l}=\sqrt{B_d d m_d}$ on that block, and these terms are summable since $B_d\le C_{\rm data} d^{-1/2}$ for sufficiently small $\epsilon$ and $m_d\le C_{\rm data}(1+\log(R/d))$. Iterating (5) gives
$$
 1+w_1(t)\le C_{\rm data}(R/\tau)^{C\epsilon}. \tag{6}
$$

## 4. Closing the continuation argument

First suppose (II). We show that $L$ is square integrable, returning to (I) with a uniform lapse bound. In what follows a fixed polynomial of controlled quantities and $1+w_1$ is bounded by $C_{\rm data}(R/\tau)^{C\epsilon}$, allowing numerical exponents to change finitely many times.

For a covariant tensor $Y$ with one designated one-form slot, integration by parts and commuting on the other slots gives
$$
 \|\mathcal D Y\|_2^2\le C\left(\|\operatorname{div}Y\|_2^2+
 \|\operatorname{curl}Y\|_2^2+\int|\mathrm{Rm}(g)|\,|Y|^2\right).
$$
Here curl denotes antisymmetrization of the derivative and the designated slot. The curvature term absorbs into half the left plus $B\|Y\|_2^2$ by spatial dimension three, the Ricci bound and $L^4$ interpolation. Apply to $Y_{ajl}=\mathcal D_a k_{jl}$ with slot $j$. Its divergence is a curvature commutator with $k$, its curl the derivative of Codazzi plus curvature commutators. Their norms are bounded by
$$
 C\left(w_1+\|H Z\|_2+\|\mathrm{Rm}(g) k\|_2\right)
 \le B(1+w_1).
$$
Indeed the derivative of a projected spacetime tensor costs $k W$, and Gauss gives $\|\mathrm{Rm}(g) k\|_2\lesssim\|Z\|_3\|k\|_6+\|k\|_6^3$. Hence $\|\mathcal D^2 k\|_2+\|k\|_\infty\le B(1+w_1)$ by Sobolev. Apply the same inequality to $Y_{aj}=\mathcal D_a\mathcal D_j n$. The curl and divergence are controlled by $\mathrm{Rm}(g)\mathcal D n$ and $\mathcal D(Vn)$, using $\|\mathrm{Rm}(g)\|_3\le B(1+w_1)$, $\|\mathcal Dn\|_6\le B$, $\|k\|_\infty$ and $\|\mathcal Dk\|_2$. Thus $\|\mathcal D n\|_\infty\le B(1+w_1)$. This proves the asserted square integrability by (6) for small enough absolute $\epsilon$. In particular $Q$ is bounded. Section 2 now gives the uniform lapse lower bound, so $\sup H$ is square integrable. Apply Wang Theorem 1.1 in CMC or Parlongue Theorem 1.1.4 in AF. In the latter application (15) is initial, (16) has just been proved, and the unweighted square integral obtained here controls (17) even with the lapse weight by $n\le1$. The geometric condition (G1) and initial-data class are hypotheses at the original initial slice. The same checks apply to the uniform bounds below.

For (I), §§1–2 already give bounded $Q$ and a uniform lapse lower bound. Hence $\sup H$ is integrable, which directly suffices in CMC. In AF, to avoid presuming a first-power AF extension theorem we supply the remaining upgrade. The single global transported $\mathbb R^3$ chart has uniform metric bounds from §1. In this paragraph write $H_*(t)=\sup H$. Take a late tail with $\int H_*\le\gamma$, sufficiently small relative to the now fixed uniform geometric bounds. On its latter half use a fixed $r_0>0$ smaller than half its length. The straight-path and transported-test estimates (3)–(4) of TransportedCurvature.md apply without any side boundary, since each test has compact spatial support and all its backwards times are in the tail. In particular $|W|(t,x)\le C(m_r/r^2+rP_r)$ as there, with $m_r=\int_{t-r}^t H_*$. Use scales $r_j=2^{-j}r_0$ through $J$ and $W_1=1+\sup_{[t_0,t]}w_1$. The first crossing argument of (6) there, with only the integrable part, gives
$$
 \|Z^2\|_2\le C w_0 m_{r_0}/r_0^2+
 C W_1\left(\sum_{j=1}^J m_{r_j}/r_j+r_J\|Z\|_\infty\right)
$$
since $\|P_r\|_2\le C W_1$ by the ball averages. Fix $t'<t_*$ late and $A=1+\sup_{[t_0,t']}\|Z\|_\infty$. Choose $J=\lceil\log_2(2A)\rceil$. By Fubini each average integrates to at most $\gamma$ on the latter half. Equation (1) gives $W_1(t')\le C_{\rm tail}\exp(C J\gamma)$ where the coefficient in the exponent is independent of the tail.

For completeness, if $D=1+\sup_{[t_0,t']}w_2$, use (3) of the companion at length $\min(r_0,D^{-1/2})$. This gives $A\le C_{\rm tail}(1+W_1(t'))D^{3/4}$. Also $D\le C_{\rm data}(1+A W_1(t'))$ by (1). These imply $A\le C_{\rm tail}(1+W_1(t'))^7$ by substitution. Choosing $\gamma$ sufficiently small absorbs the resulting logarithmic term and bounds $W_1$ uniformly. The spatial argument above gives uniform $k,\mathcal Dn$, so Parlongue applies again. This completes the proof.

## Audit and provenance

* The critical root is used via elementary trace control. Large negative isotropic $k$ with unrestricted trace shows why the reduction is unavailable for arbitrary foliations. No estimate on the shift or lapse in a different gauge is inferred. Under the present trace conditions (I) is equivalent to time integrability of $L$. In the compact case this is close to the observation on p. 17 of Burtscher–Grant–LeFloch. The new estimates to scrutinize particularly are the AF removal of the inverse lapse assumption and the nonintegrable logarithmic regime.
* Parlongue §1.2 discusses why the AF maximum principle alone supplies only an upper bound. Under (II), polynomial control of $\log n$ does not give polynomial control of $n^{-1}$. The order of §2, (4), (6), §4 avoids this error. Wang §§2–3 motivate the elliptic arguments. We have not used estimates conditional on Wang's (A1) to derive (A1). Reiris [arXiv:0705.3070, Theorem 6](https://arxiv.org/abs/0705.3070) assumes future geodesic completeness and bounded first-order Bel–Robinson energy in the nonpositive Yamabe setting.
* [Reiris, Theorem 5(3)](https://arxiv.org/abs/0705.3070) gives a closer closed CMC continuation test using bounded inverse volume radius, reduced volume, and first-order Bel–Robinson energy. These are not initially uniform under (II). Under (I) the closed finite-integral case is close to Wang and the observation at the end of BGL. Wang also mentions the AF adaptation in footnote 1. In AF the fixed-scale KRS theorem already applies under (I) once the order-zero energy and metric distortion are controlled. In contrast, under (II) the naive bounds on energy and reciprocal volume ratio are allowed to grow polynomially. Sections 2–4 recover uniform estimates without needing a quantitative dependence of KRS or Reiris on degenerating volume. No independent novelty claim for (I) alone is intended.
* The profiles $P=c/\tau$ for small $c>0$ and disjoint smooth spikes of height $2^{4j}$, width $2^{-5j}$ centered at $\tau=2^{-j}$ distinguish (II) and (I) in the two directions as function spaces. They are not claimed to be vacuum breakdown examples. A theorem implying smooth continuation cannot simultaneously have a smooth solution actually blowing up in the controlled norm at the same regular gauge endpoint. Flat maximal data give an exact regular AF example. For nonflat admissible initial data, the compactly supported transverse traceless construction of §6 of TransportedCurvature.md has $k=0$ outside a compact set, $g=(1+4A/r)I+O(r^{-2})$ with differentiated remainders and $|\mathcal D^j\mathrm{Ric}|=O(r^{-3-j})$, hence the required initial weighted norms and metric bounds. Compact hyperbolic Milne quotients with metric $-ds^2+s^2 h_{-1}$ and $t=-3/s$ give closed CMC examples with $D$ negative scalar and $P=0$.
* This does not treat loss of a maximal foliation at infinite coordinate time, a shrinking subdomain with a moving boundary in this gauge, all AF decay rates, or generic initial data. The terminal application of published extension theorems is a paper dependency, not a formalized hypothesis that can be inserted into a result type.
