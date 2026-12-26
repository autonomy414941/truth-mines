# A stretched exponential curvature obstruction to incomplete null infinity

**Paper argument.** We prove a strengthening of the full affine test in WaveZone.md. The new step is a pointwise estimate for a null second form through a region where even the curvature itself can be extremely large. It uses vacuum twice, in a four-dimensional frame estimate and in the evolution of the trace. The estimate does not use a small absolute curvature flux. The final cut argument still has to deal with distinct generators at arbitrarily small separation.

## 1. Result

Consider the maximal globally hyperbolic development of smooth complete vacuum data on $\mathbb R^3$. In Cartesian coordinates on the end assume
$$
 g-I=O_8(|x|^{-\lambda}),\qquad k=O_7(|x|^{-1-\lambda}),\qquad \lambda>1/2, \tag{1}
$$
with each indicated derivative gaining one power. On the future of the initial surface assume a smooth Cauchy temporal foliation $0\le t<\infty$ beginning there. Transport the initial labels normally, write $\mathbf g=-n^2 dt^2+g$, and put
$$
 T=n^{-1}\partial_t,\quad G=\mathbf g+2T^\flat\otimes T^\flat,\quad
 W=\mathbf{Rm},\quad F_m=|\nabla^m W|_G .
$$
All the derivatives here are spacetime covariant derivatives. Assume only on the exterior $|x|\ge a(1+t)^\alpha$, with $a>0$ and $0\le\alpha<1$, that
$$
 b_0\le n\le b_0^{-1},\qquad |\nabla T|_G\le K/(1+t),\qquad b_0>0,\quad K<\infty. \tag{2}
$$
In particular $K$ need not be small. For $\sigma>0$ use
$$
 \mathcal A_s=\{s^{1-\sigma}\le |x|\le s^{1+\sigma}\},\qquad
 \mathcal D_s=\{s\le t\le s^{1+\sigma},\ x\in\mathcal A_s\}.
$$

**Theorem.** Under (1)–(2), if the development does not have complete future null infinity in [Christodoulou's sense, A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf), then for every $\sigma>0$, every $0<\beta<1/2$, and every integer $m\ge2$,
$$
 \sup_{\mathcal D_s} F_0\ \ge\ \exp(s^\beta),\qquad
 \|F_m(s)\|_{L^2(\mathcal A_s,g(s))}\ \ge\ \exp(s^\beta)
 \quad\text{for all sufficiently large }s . \tag{3}
$$
The starting scale can depend on the indicated parameters. Either upper bound by $\exp(s^\beta)$ on an unbounded sequence for just one choice of parameters suffices for completeness. In fact a single sufficiently large initial coordinate ball has a complete outgoing boundary $C_0$, and for each $A>0$ there is a larger initial coordinate ball for which every incoming generator of its positive-time dependence boundary intersects $C_0$ and continues **on the boundary** through at least $A$ further affine length with the initial normalization $T-N$. Here $N$ is the outward unit normal. The guaranteed length for the sequence in the proof grows like a positive power of $s$.

One consequence using the second alternative is given in §9. The result is a necessary growth law for failure. There is no claim here that (2) holds for a residual class or that curvature growth alone produces a trapped surface. The distinction between the generator condition and the transverse geodesic existence condition is essential. The latter already follows from (1)–(2) by WaveZone.md §§2–3.

**Method.** On a box of radius comparable to $\sqrt{s}$ at the crossing, we construct a frame with connection of size
$$
 C s^{-1/2}+ C s^{-1} \log(2+\sup F_0).
$$
The geometry with $T$ reflected to positive signature has a harmonic radius estimate using the covariant curl of $\nabla T$. For the frame itself one solves a linear divergence equation. A second logarithm occurs in going from mean oscillation of the null second form to its pointwise norm. It is important to control the **oscillation** of the quadratic term in Raychaudhuri before taking this logarithm. Estimating that term by the square of the pointwise bootstrap bound and then paying the logarithm would give a smaller range of exponents.

## 2. A four-dimensional frame estimate

The following local statement only uses the vacuum equations and first derivatives of a timelike observer. On a smooth coordinate ball $B_L$ in four spacetime dimensions suppose
$$
 c^{-1}I\le G\le c I,\qquad |\nabla T|_G\le h,\qquad Lh\le1,\qquad |W|_G\le M,
$$
where $T$ is any smooth unit timelike field. There is a smooth Lorentz orthonormal frame with first vector $T$ on $B_{c_* L}$ satisfying
$$
 \max_i|\nabla E_i|_G
 \le C\left[L^{-1}+h\log(2+L^2M)\right]. \tag{4}
$$
The positive constants depend only on $c$. In particular the size of a derivative of the coordinate coefficients in the given chart is immaterial.

Use length units $L$ first, so $L=1$, $h\le1$. In four-dimensional vacuum the algebraic tensor $W$ is recovered by bounded contractions from $W_{abcd}T^d$. In an adapted frame all components with a time index are known, and the purely spatial curvature tensor in dimension three is determined by its Ricci trace, known by vanishing spacetime Ricci. These maps depend smoothly and algebraically on $\mathbf g,T$. By the Ricci identity the time contraction is a covariant curl of $B=\nabla T^\flat$. Write $D$ for the Riemannian connection of $G$. The difference $D-\nabla$ is algebraic in $B$ with smooth coefficients in $\mathbf g,T$, and bounded by $Ch$ by the metric difference formula. The curvature difference formula therefore gives
$$
 \mathrm{Rm}(G)=D\mathcal B+\mathcal Q,\qquad
 |\mathcal B|_G\le Ch,\quad |\mathcal Q|_G\le Ch^2. \tag{5}
$$
Here and below the derivative represents a fixed sum with permutations and contractions, which can be written as divergences of tensors with extra slots. Move a derivative onto the whole product, using $|D T|_G+|D\mathbf g|_G\le Ch$ for the errors. The same formula holds for the original curvature $W$. No derivative of $B$ needs a norm bound in (5).

Here is a component verification. Use index order with $W_{abcd}=\langle R(e_a,e_b)e_d,e_c\rangle$ so that in the adapted frame the spatial trace is $P_{ij}=\sum_k W_{ki kj}=W_{0i0j}$ by vacuum. The purely spatial entries are
$$
 W_{ijkl}=\delta_{ik}P_{jl}+\delta_{jl}P_{ik}
        -\delta_{il}P_{jk}-\delta_{jk}P_{il}
        -\tfrac12(\operatorname{tr}P)(\delta_{ik}\delta_{jl}-\delta_{il}\delta_{jk}).
$$
Indeed the right side has the same contraction and in three dimensions the six contracted entries determine the six entries on two-forms. Together with the usual symmetries and
$W_{abcd}T^d=\nabla_a B_{bc}-\nabla_b B_{ac}$ this is $W=\mathcal L(\nabla B)$ with a bounded algebraic tensor map made from the spatial projection, $T$ and the metric, with $|D\mathcal L|\le Ch$. For $A=D-\nabla$,
$$
 2G_{kd}A^d{}_{ij}=\nabla_i G_{jk}+\nabla_j G_{ik}-\nabla_k G_{ij},
 \qquad
 \nabla_i G_{jk}=2(B_{ij}T_k+T_j B_{ik}).
$$
For the curvature as an endomorphism-valued two-form the difference is
$R(D)-R(\nabla)=d_D A-A\wedge A$. Convert $\nabla B$ to $DB+O(h^2)$ and use the product rule on $\mathcal L(DB)$, including any algebraic change of the lowering metric. Each contraction of $D_a B$ is the divergence in $a$ of its coefficient times $B$ up to $O(h^2)$, and $d_D A$ is already a difference of two such divergences. This proves the tensorial (5) including the bounds. In coordinate divergence each connection correction costs $O(h|\partial G|)$ in a chart of bounded metric comparison.

### 2.1. Harmonic charts for the positive metric

We give details of the compactness assertion needed with the distributional bound (5). Fix $p=12$. At the center there is a $G$-harmonic chart of radius bounded below in terms of $c$, with metric and inverse uniformly bounded and with a uniform $W^{1,p}$ bound there.

Define the radius at an interior point as the supremum of $r\le 1$ for which harmonic coordinates centered there have image the Euclidean ball of radius $r$, relatively compact domain, metric comparison between $I/4$ and $4I$, and $r^{1-4/p}\|\partial G\|_{L^p}\le1$ in those coordinates. The radius is positive locally uniformly by smoothness and shrinking ordinary harmonic charts. Restriction to smaller concentric balls works. If the assertion fails, point pick in the original half ball by taking a point where the ratio of this radius to Euclidean distance to its boundary is within a factor two of the infimum. The chosen radii $r_i$ tend to zero and the boundary distances divided by $r_i$ tend to infinity. Rescale by $r_i^{-1}$, also enlarging the original coordinates by this factor at the chosen points. On every fixed original-coordinate ball in these new units the rescaled radii are eventually at least $1/4$. The original coordinates still have comparison $c$. The bounds on the right of (5) now use $h_i\le r_i\to0$.

Here is the compactness and radius improvement argument in these coordinates.

1. Cover by harmonic charts at a countable dense set of centers in the enlarged original coordinates, including zero, using a fixed radius less than $1/4$. Each chart and its inverse have bounded differential in original coordinates. The domains of the harmonic charts contain original-coordinate balls of a fixed smaller radius by lifting straight lines up to first exit. After restriction to fixed smaller disks one can take uniform limits of the charts and inverses on these neighborhoods by a diagonal subsequence. In particular one can work with charts on fixed original balls and inverse charts on fixed harmonic balls, taking restrictions in overlaps. To see that the limits are locally bi-Lipschitz, use smaller disks with a fixed margin so the straight segment in either set of coordinates remains in the larger controlled chart. The limit manifold has underlying space $\mathbb R^4$. On each smaller harmonic disk the metric components converge weakly in $W^{1,p}$ and strongly in $C^{0,\gamma}$ for $0<\gamma<1-4/p$ after further extraction. Transitions are harmonic functions for the metric in the source chart. The interior elliptic estimates for $G^{ij}\partial_i\partial_j$ with these Hölder coefficients give uniform $C^{2,\gamma}$ bounds on compact suboverlaps (decrease $\gamma$ as necessary), because the source coordinates are harmonic. Thus the limits give compatible charts and metric.

2. In harmonic coordinates the divergence-form equation of each metric coefficient has leading operator $\partial_i(G^{ij}\partial_j)$ and right side a quadratic expression in $\partial G$ with smooth metric coefficients, plus a constant multiple of Ricci. This follows by expanding Ricci and using $G^{ij}\Gamma^k_{ij}=0$. By (5) the right side is the sum of a bounded sequence in $L^{p/2}$ and the coordinate divergence of tensors tending to zero in $L^p$. Connection errors in replacing $D$ by partial derivatives cost $O(h_i|\partial G|)$. The convergence improves locally to strong $W^{1,p}$. For clarity, multiply the equation by a fixed interior cutoff in the sense of applying the operator to the cutoff times the coefficient. The added terms are bounded in $L^{p/2}$. In particular $\partial_k(G_i^{kl} u_i \partial_l\chi)$ for a coefficient $u_i$ and fixed cutoff $\chi$ is bounded even in $L^p$ by the $W^{1,p}\cap L^\infty$ bounds on both factors. This space embeds compactly into $W^{-1,p}$ on the disk by dual Sobolev compactness, since $p>4$. On sufficiently small fixed disks, freeze the principal coefficient at the center of the limit. The constant-coefficient Dirichlet $W^{-1,p}$ to $W^{1,p}_0$ estimate bounds the difference of two cutoff solutions by the difference of right sides plus a small multiple of its own norm and a term bounded by $C\|G_i^{-1}-G_j^{-1}\|_\infty$. Absorb the small multiple and extract for the right sides. This proves the strong convergence on smaller disks. In particular the quadratic first derivative terms converge, and (5) shows that the full Riemannian curvature of the limit vanishes in distributions. The limit is smooth by the harmonic Ricci equation. For example apply the interior $W^{2,p/2}$ estimate to the nondivergence equation with right side in $L^{p/2}$, then use $p/2>4$ and Schauder estimates. Equivalently first solve this equation with cutoff and zero boundary on small disks by freezing the coefficients in $W^{2,p/2}$, and identify with the weak solution by the small-disk energy inequality for the difference, since the coefficient derivative is in $L^p$.
3. The limit is complete since its metric distances are uniformly comparable to Euclidean distances in the enlarged original coordinates by the two chart comparisons locally and then by length. The limiting charts give the original topology on the exhausted $\mathbb R^4$ by the local bi-Lipschitz bounds. In particular it is simply connected, so completeness and flatness imply it is globally Euclidean. To see explicitly the contradiction with radius one, use its Euclidean coordinates on a closed ball of radius ten about the origin. Patch them on a neighborhood of this compact set using finitely many smaller harmonic charts. Take a smooth partition supported in the limit charts, and in each approximating chart use the same coordinate functions and weights as in its limit, dividing the sum by the sum of weights. On compact suboverlaps these maps converge in $C^2$ in harmonic coordinates by the transition convergence. The denominator stays away from zero there. Use the original coordinates to identify the underlying compact set. The maps are uniformly close to the limit in those coordinates and are local diffeomorphisms with uniformly injective smaller neighborhoods by the derivative bounds and local inverse theorem. On a slightly smaller closed ball they are injective for large $i$, since a colliding pair would have the same limit and violate this local injectivity. Their images contain the ball of radius seven by degree, or lifting lines from the center. In these coordinates the metrics tend strongly to $I$ in $W^{1,p}$ on the ball of radius six. Solve the harmonic Dirichlet problem there with boundary the coordinate functions. The correction tends to zero in $W^{2,p}$ by perturbing the Euclidean Dirichlet inverse. Indeed the leading coefficient error tends to zero uniformly and the contracted Christoffel symbols tend to zero in $L^p$, with $W^{2,p}$ controlling the supremum of the first derivative. These new coordinates are injective and after recentering contain a chart of radius two satisfying the strict radius bounds. This contradicts the normalized supremum one.

This proves the asserted harmonic chart size. All the elliptic estimates used here are the usual interior Schauder and $L^p$ estimates and the constant-coefficient divergence estimate on a ball. The argument uses the comparison on a whole coordinate ball, not just volume at a single center.

### 2.2. An almost parallel frame

In these harmonic coordinates the Lorentz connection matrices $A$ satisfy $\|A\|_p\le C$ by (5)'s connection comparison. On a fixed sufficiently small subball solve, in ordinary Euclidean coordinate operators,
$$
 q=dP+A P,\qquad \partial_i q_i=0,\qquad P|_{\partial}=I .
$$
Here $P$ is a matrix whose columns are vector fields. Indeed $\Delta(P-I)=-\partial_i(A_iP)$ with zero boundary is a contraction for the gradient $L^p$ norm since $\|P-I\|_\infty\le C r^{1-4/p}\|dP\|_p$ on a ball of radius $r$. The solution is smooth inside, has bounded $W^{1,p}$ norm, and is uniformly close to $I$. Now
$$
 dq=F P-A\wedge q,\qquad F=dA+A\wedge A .
$$
The curvature $F$ has norm at most $C M$. Also $FP=\partial B_1+B_2$ by (5), with permutations allowed, $\|B_1\|_\infty\le Ch$, $\|B_2\|_p\le Ch$, using $dP,\partial G$ in $L^p$ and $h\le1$.

Multiply $q$ by an interior cutoff. Recover its components on a still smaller ball by the Euclidean identity expressing a compactly supported one-form in terms of its divergence and curl via first derivatives of the Newton potential. The kernel is bounded by $C|z|^{-3}$ and its derivative by $C|z|^{-4}$. All terms with a cutoff derivative and $A\wedge q$ cost at most $C$ in supremum by $p/2>4$. For the $FP$ term split smoothly at scale $\rho=c'/(2+M)$ for a small fixed $c'$. The inner part costs $CM\rho$. Outside that scale integrate $\partial B_1$ by parts. The cutoff near $\rho$ costs $Ch$, and the kernel derivative costs $Ch\log(C/\rho)$. The $B_2$ term costs $Ch$. Thus $\|q\|_\infty\le C(1+h\log(2+M))$. In an adapted positive metric the frame columns have bounded norms and inverse. Choose three linear combinations at the center whose spatial projections are well conditioned. They stay so on a fixed smaller disk by the uniform $C^{0,\gamma}$ bounds on $P,G,T$ (for $T$ use $\nabla T$ and $A$). Project perpendicular to $T$ and apply spatial Gram–Schmidt. Differentiating costs $C(|q|+h)$ by Lorentz metric compatibility. This proves (4) after rescaling and returning to a smaller ball in the original chart.

## 3. Placing the estimates at the crossing

Suppose for some $0<\beta<1/2$, $\sigma>0$ and arbitrarily large $s$ one of the quantities in (3) is at most $\exp(s^\beta)$. Fix $\beta<\beta_1<1/2$ and let
$$
 M=\exp(s^{\beta_1}),\qquad
 0<\kappa<1/2-\beta_1,\qquad
 0<\theta<\min(1/80,\kappa/30,(1/2-\kappa)/10),\quad D=s^{4\theta},\quad B_*=s^{-\kappa}.
$$
In particular $4\theta<1/2-\kappa$, needed separately for the $D$ term in (20). After fixing these exponents and $K,b_0$, fix the shift constant $C_0(K,b_0)$ of §6 and the exponent coefficients in the boost, energy and projection bounds. Now take $\xi>0$ sufficiently small compared with all strict gaps, including after multiplication by $6C_0$ for the shift and all fixed powers in the enlarged box comparison. Only then choose $w_b$ and keep the same reference cone throughout. The initial norm and first angular derivative bounds used from Shen are also spelled out in NarrowBands.md §2. Factors $s^{O(\xi)}$ allow a fixed constant times $s^{C_*\xi}$ with $C_*$ independent of $\xi$. The constants of estimates on normalized two-dimensional disks below can be taken uniform in $s$. Any power losses are written separately.

Use the construction of WaveZone.md §§2–4, with [Shen, arXiv:2405.00735v2, Theorem 3.3](https://arxiv.org/abs/2405.00735v2) and the input verification in IntegrableExterior.md §1.1. Write $u,v$ for the optical functions initially equal to minus and plus the area radius $w$ of coordinate spheres, $L=-\nabla u$, $e_3=-2\nabla v$, $e_4=2\Omega^2 L$, normalized by $\mathbf g(e_3,e_4)=-2$. Put $T_0=e_4+e_3/4$ and use $G_0$ for its observer metric. On the known past side $u\le-w_b$ take the complete reference sheet $C_0$ at $u=-w_b$, and the test cut
$$
 S_R=\{u=-w_b,\ v=R\},\qquad R=s^{1+2\xi}.
$$
Use precisely the following facts from those sections.

* The incoming null normals of unit energy of the initial ball of rim $w=R$ reach $S_R$ along $v=R$, on the actual boundary and without cut. They have velocity $e_3/(2N(w)_{\rm initial})$. The denominators and their inverses are bounded. On this cut $|\nabla e_i|_{G_0}\le C R^{-1+\xi}$ for $i=3,4$, and $G,G_0$ have comparison factors $s^{O(\xi)}$. Also
$$
 |\mathrm{tr}\,\underline\chi| \le s^{-1+O(\xi)},\qquad
 \|\mathcal D_{S_R}\mathrm{tr}\,\underline\chi\|_{L^4(S_R)}\le s^{-3/2+O(\xi)}. \tag{6}
$$
Here $\underline\chi$ is the second form of $e_3$ and the last norm uses ordinary area. Indeed subtract the constant principal trace on this sphere and use the normalized fourth-power estimate for one scaled angular derivative in Shen Definition 3.1, §3.1.3 and Lemma 4.2. Multiplying by $O(R^{1/2})$ unnormalizes the norm. In particular the scalar trace has a Hölder modulus with exponent $1/2$ on bounded disks by two-dimensional Morrey. No individual derivative of the initial shear is needed.
* The sphere has charts of radius $cR$ with metric uniformly comparable to Euclidean, using initial angles scaled by $R$ and transported by the incoming flow. On $C_0$ transport these angles $y=(y^1,y^2)$ by $e_4$. On $|v-R|\le R^{2/3}$ the angular metric remains uniformly comparable. Coordinate boxes of radius a small multiple of $R^{1/2}$ about the cut in coordinates $(t,v,y)$, with $v,y$ kept as labels of crossings under normal transport, have comparison factors $s^{O(\xi)}$ for $G$. The change of crossing time has differential bounded by $s^{O(\xi)}$. The boxes lie in $s<t<s^{1+6\xi}$ and (2) holds there. They are in the plateau of the causal cutoff of WaveZone.md §4. The same statements hold with $R^{1/2}$ replaced by $s^{3/5}$. Indeed $s^{3/5+O(\xi)}$ is smaller than both $R^{2/3}$ and the plateau width, and is $o(s)$ in the normal-transport comparison. On the whole boxes the initial labels satisfy $s^{1-\sigma}<|x|<s^{1+\sigma}$ by the bounds $w(x)\ge w_b+c t v^{-O(\xi)}$, $w(x)\le v$ at their crossings. Take $6\xi<\sigma$ and reduce $\xi$ for the radial inequalities.

Consequently
$$
 |W|_G\le M \tag{7}
$$
on these enlarged boxes, taking fixed interior fractions. For the first alternative in (3) this is immediate. For the second, the energy argument (10)–(15) of WaveZone.md uses no upper bound on the initial energy in its derivation. Its growth factor through $s^{1+6\xi}$ is $s^{O(\xi)}$, with at most polynomial additive error. Hence the weighted top norm is at most a polynomial times $1+\exp(s^\beta)$. Apply (17) there at radius one, within the plateau, to obtain (7) for large $s$. This use of (17) requires only $m\ge2$. There is no restriction on the sign of the final power in the earlier small-curvature argument.

**A uniform chart.** The comparison loss in the above charts is convenient for speed estimates but insufficient for applying (4) directly. Replace the spatial label $v$ by the crossing time $c$ of its normal line. At fixed $y$, $dc/dv=dt(e_4)=-\mathbf g(T,e_4)/n$ and this and its reciprocal are at most $s^{O(\xi)}$. Thus the new charts contain boxes of radius $c_1\sqrt{s}$ at each central crossing, using the enlarged boxes just obtained. At the crossing a $y$ variation at fixed $c$ is tangent to both the $t$ slice and $C_0$. Adding an $e_4$ component in changing the variation does not alter its angular metric. The $c$ variation is $e_4/dt(e_4)$ on the sheet, with time speed one. Projecting to a fixed $t$ slice subtracts $nT$ from this variation, leaving spatial length $n$ and orthogonality to both angular variations. This gives uniform spatial comparison there. The bound on $\partial_t g=-2nk$ relative to $g$ propagates it over distances $O(\sqrt s)$ in time, and $n$ is comparable to one. Thus in $(t,c,y)$ the metric $G$ is uniformly comparable to Euclidean, independently of $s$. By (4), (7) and $h\le K/s$, each central crossing has a frame $E_0=T,E_1,E_2,E_3$ on a fixed smaller such box with
$$
 |\nabla E_i|_G\le C s^{-1/2}=: \eta . \tag{8}
$$
This is the only use of the four-dimensional elliptic construction.

## 4. Normalized propagation on a null sheet

From $S_R$ evolve the original generators with affine velocity $P=e_3$ at the cut. Use the time parameter $\tau$, zero on this cut, defined by
$$
 p=\partial_\tau=P/a_1=T+\nu,\qquad a_1=-\mathbf g(P,T),\qquad |\nu|_g=1.
$$
Thus $dt/d\tau=1/n$ and $\nabla_p p$ is a multiple of $p$ of size at most $C/s$ in $G$. Each individual ray exists in the boxes through $\tau=D$ by the speed bound, (2) and geodesic continuation as in WaveZone.md §3. Also $a_1^{\pm1}\le s^{O(\xi)}$ by its initial values and $|\partial_\tau\log a_1|\le C/s$. Use the parametrized sheet even before global injectivity has been established. We prove it remains immersed.

Modulo the line of $p$, the orthogonal space $p^\perp$ is a Euclidean two-plane, represented by the plane in $T^\perp$ perpendicular to $\nu$. Write $\chi$ for the null second form for $p$ in this plane, $b=\mathrm{tr}\,\chi$. For a vector $Y$ along a cut write $Z=Y+\mathbf g(T,Y)p$ for its screen representative. The variation $Y$ is orthogonal to $p$ by null geodesic variation. The projection of $\nabla_Yp$ onto the screen is $\chi(Z)$, and the remaining multiple of $p$ has size at most $C s^{-1}|Y|_G$ since $\mathbf g(T,p)=-1$. The form is symmetric by the hypersurface property. These facts hold wherever the ray map is immersed. At $\tau=0$, $a_1\chi=\underline\chi$ as a form on the quotient, so $|\chi|\le s^{-1+O(\xi)}$.

Bootstrap immersion and $|\chi|\le B_*$ through an interval $0\le\tau\le D'\le D$. For a connecting field $Y$ at fixed $\tau$ one has $\nabla_pY=\nabla_Yp$ and
$$
 \partial_\tau\mathbf g(Y,Y)=2\chi(Z,Z).
$$
Since $D B_*=o(1)$, the cut metric pulled back to the labels stays uniformly comparable to the original sphere metric, in fact with distortion $1+o(1)$. Also
$$
 |Y|_G\le s^{O(\xi)} |Y(0)|_{S_R},\qquad
 |\nabla_pY|_G\le s^{O(\xi)}(B_*+s^{-1})|Y(0)|_{S_R}. \tag{9}
$$
Use the initial comparison and Gronwall, differentiating the observer norm with cost $C/s$. Any packet of rays from a disk of fixed bounded radius on $S_R$ therefore remains together in one frame box about the central starting point. This is also true directly by the initial chart comparison and their bounded $G$ speeds. All fixed radii below are much smaller than the chart margins for large $s$.

Use spatial frame components for $\nu$, and represent $\chi$ by the symmetric $3\times3$ matrix $C$ on $T^\perp$ extended by zero on $\nu$. On each packet the change of $\nu$ along one generator is at most $C_1\eta D$ by (8) and the equation for $p$. Its initial oscillation on a bounded packet is at most $s^{O(\xi)}\eta$ by the initial derivative of $e_3$ and normalization. Also (9) controls its spatial derivative in the initial metric. For labels $x_1,x_2$ at distance at most $r$ in a common bounded disk, at fixed $\tau$ we have
$$
 |\nu(x_1)-\nu(x_2)|\le s^{O(\xi)}
 \min\{\eta(1+D),\,(\eta+B_*)r\}. \tag{10}
$$
The estimates can be used on slightly larger disks to include shortest joins. In measuring $|C|$ the norm is the Euclidean Hilbert–Schmidt norm, equal to $|\chi|$.

The affine expansion has equation
$$
 \partial_\tau(a_1 b)=-a_1 |C|^2 . \tag{11}
$$
Indeed the affine form has trace $a_1 b$, shear included in its full square, and the Ricci term vanishes. We need two estimates of $a_1$. On bounded disks its variation is bounded by $s^{O(\xi)}(1+D)/s$ by its initial derivative and its transport. On small disks we also have
$$
 \operatorname{osc}_{r} a_1\le s^{O(\xi)}(1+D)(1+M)r. \tag{12}
$$
To see this, commute $\nabla_p$ with $\nabla_Y$ on $P$. Since $[p,Y]=0$ as parameter fields and $\nabla_pP=0$, one gets $\nabla_p\nabla_Y P=W(p,Y)P$ in endomorphism notation, with either curvature sign convention. Use (7), (9), the initial derivative of $e_3$ and $|\nabla T|\le K/s$. Thus (12) has no derivative of curvature or of the observer acceleration.

## 5. The two-dimensional estimate

We work on the **initial** sphere $S_R$ for all parameters, using its fixed metric for disks and area. It has uniform area comparison on bounded disks by §3. For a scalar or matrix field $f$ on a disk $B_r$ write
$$
 [f]_{B_r}=\inf_A\left(\fint_{B_r}|f-A|^2\right)^{1/2},
$$
using constant scalars or matrices. The average minimizes this expression. Use the frame for the entire packet centered at the disk's center. On nested disks keep the same frame. Let $E(r)$ be the supremum of $[C]_{B_b}$ over all centers, $0<b\le r$ and $0\le\tau\le D'$, with a fixed choice of packet frame at each center. Spatial rotations constant on the packet do not change the quantity. Write $\mathcal T(r)$ for the corresponding supremum for the scalar $b=\mathrm{tr}\,C$, where in subscripts we use a radius variable distinct from this trace.

For $0<r\le1$ equation (11) gives
$$
 \mathcal T(r)\le s^{O(\xi)} D B_* E(r)
     + \min\{s^{-1+O(\xi)},\, M^3 r^{1/2}\}. \tag{13}
$$
Indeed use the integrated formula for $a_1 b$ with initial trace (6) and divide by the final $a_1$. In the integrand the oscillation seminorm of $|C|^2$ is at most $2B_*[C]$ by comparison with the squared norm of the mean. The weight $a_1(\tau')/a_1(\tau)$ is bounded and varies by at most $s^{O(\xi)}(1+D)/s$ on bounded disks. Its contribution is bounded by $s^{O(\xi)}D B_*^2(1+D)/s\le s^{-1+O(\xi)}$. For the other bound use (12), the initial scalar Hölder estimate in (6) and $M$ dominating all fixed powers of $s$. This argument compares values on the same labels, without differentiating the change of cuts.

### 5.1. Coordinates for estimating divergence and curl

Fix a center, a parameter and a label disk of radius $r\le1$. Rotate the spatial frame by a constant rotation so that $\nu=(0,0,1)$ at the center at this parameter. Use one of the uniformly comparable initial coordinate disks, chosen with center at the given point. For the cut map $F$ on the labels set
$$
 \omega^i=\mathbf g(E_i,dF)\quad(1\le i\le3),\qquad
 h_0=-\mathbf g(T,dF),\qquad
 \pi^i=\omega^i-\nu_i h_0 .
$$
Thus $\pi$ is the column of screen components, $\sum \nu_i\pi^i=0$, and its squared Euclidean length gives the cut metric. The forms $\omega^i,h_0$ are at most $s^{O(\xi)}$ by (9), while $\pi$ is bounded uniformly. By the torsion-free identity and (8), $|d\omega^i|\le s^{O(\xi)}\eta$ in these coordinates. Define two functions $z^1,z^2$ on a Euclidean label disk by radial line integrals of $\omega^1,\omega^2$ from the center. The ordinary homotopy formula gives
$$
 |dz^i-\omega^i|\le s^{O(\xi)}\eta r,\qquad i=1,2. \tag{14}
$$
In view of (10), the pair $(\pi^1,\pi^2)$ is uniformly invertible from the label plane to $\mathbb R^2$ and (14) gives the same for $dz$. More explicitly for a label tangent $v$, $c|v|\le|\pi v|\le C|v|$ with constants independent of $s$. Since $\nu\cdot\pi=0$ and $|(\nu_1,\nu_2)|\le s^{O(\xi)}\eta(1+D)$, one has $|\pi^3v|\le o(1)|v|$. Also
$$
   |(dz-(\pi^1,\pi^2))v|
       \le s^{O(\xi)}\eta(r+1+D)|v|=o(1)|v|.
$$
Thus $(c/2)|v|\le|dz\,v|\le2C|v|$ uniformly in the radius, in particular $\|(dz)^{-1}\|\le 2/c$.

Here and below the disk in $z$ can be taken with a radius $c_2 r$ for a fixed $c_2>0$, using a single inverse branch inside $B_r$, and its half disk contains the image on that branch of $B_{c_3r}$ for a fixed $c_3>0$. For detail start with a Euclidean label disk of radius a fixed small multiple of $r$ inside $B_r$. Lift radial $z$ segments by the inverse differential, staying in the disk by its uniform bound. The lifts give a smooth inverse branch since solutions depend smoothly on the segment endpoint and composition with $z$ is the identity. The derivative of this inverse and the derivative of $z$ are bounded. A small ball in the label disk lies in the inverse image patch by first exit along straight lines from its center, since the edge maps to the $z$ circle. This proves the assertions including uniform measure comparison. No injectivity of the null sheet in spacetime is required.

In these coordinates let $u_0=(\nu_1,\nu_2)$ and let $C_2$ denote the first two rows and columns of $C$. Define a column of two one-forms, with components in $dz^j$ forming a matrix in the same order as $\partial_{z^j}U_i$, by $q_i=\mathbf g(\nabla_{dF}p,E_i)$ for $i=1,2$. There are two estimates:
$$
 \begin{split}
 |D_z u_0-C_2|+|C-\mathrm{diag}(C_2,0)|&\le s^{O(\xi)}\eta,\\
 |q-C_2|+|C-\mathrm{diag}(C_2,0)|&\le s^{O(\xi)}r,\qquad
 |d q|\le s^{O(\xi)}(1+M).
 \end{split} \tag{15}
$$
In fact $q_i=\sum_j C_{ij}\pi^j+ f\nu_i$ with $|f|\le s^{-1+O(\xi)}$ by §4. In replacing $\pi$ by the two coordinate differentials and zero, the error is bounded by $s^{O(\xi)}(\eta r+|u_0|)$, multiplied by $B_*$ in the product. Also $C\nu=0$. Use first the coarse bound of (10), with $D B_*\le1$, then the radius bound there. The difference of $q_i$ from $d\nu_i$ costs $s^{O(\xi)}\eta$ by differentiating the frame. Finally $d q_i$ contains the curvature commutator on $p$ and products of $\nabla p$ with $\nabla E_i$. These prove (15). In particular a potentially large derivative of the angular metric of the cut has not been estimated.

It follows on the $z$ disk that one can choose a two-vector $U$ with
$$
 |D_z U-C_2|+|C-\mathrm{diag}(C_2,0)|
 \le \epsilon(r):=\min\{s^{O(\xi)}\eta,\, M^2 r\}. \tag{16}
$$
For the first bound take $u_0$. For the second integrate the rows $q_i$ radially, paying $O(r)\sup|dq|$. Pick the better bound. This replacement at the smallest scales is necessary, since derivatives of the chosen frame need not have a controlled modulus of continuity.

### 5.2. Large disks and oscillation decay

We first show, with component norms on the left independent of the packet frame, that
$$
 Y_0:=\sup_{\tau,\text{ centers}}\left(\fint_{B_1}|C|^2\right)^{1/2}
     \le s^{O(\xi)}\eta(1+D). \tag{17}
$$
Apply (15) on $r=1$ using $u_0$ itself. Its supremum on the disk is bounded by $s^{O(\xi)}\eta(1+D)$ by (10). Its Euclidean divergence differs from $b$ by at most $s^{O(\xi)}\eta$ and its scalar curl has the same bound by symmetry. With a fixed cutoff supported on the $z$ disk and equal to one on its half, use $\int |D U|^2=\int(|\operatorname{div}U|^2+|\operatorname{curl}U|^2)$ for compactly supported plane vectors. By (11) and the bound on $a_1^{\pm1}$ the root mean square of $b$ on $B_1$ is at most $s^{-1+O(\xi)}+s^{O(\xi)}D B_* Y_0$. Thus on a fixed smaller label disk we have the desired bound plus $s^{O(\xi)}D B_* Y_0$. Cover a unit disk by a bounded number of such disks (recenter and rotate for each). Absorb this last term since $s^{O(\xi)}D B_*=o(1)$. This proves (17).

Next there are fixed constants $C_2',C_3'$ such that for sufficiently small fixed $0<\rho<c_3$,
$$
 E(\rho r)\le C_2'\rho E(r)+C_3'\rho^{-1}(\mathcal T(r)+\epsilon(r)),
 \qquad 0<r\le1 . \tag{18}
$$
We detail the local estimate to ensure there is no iteration of the comparison losses. On the $z$ disk use $U$ in (16). Its divergence minus the average trace over the **label** disk and its curl have root mean square bounded by $C(\mathcal T(r)+\epsilon(r))$ there, by uniform measure comparison. Thus $\Delta U$ is the sum of a gradient and a rotated gradient of functions with this bound. Solve for that right side in the $z$ disk with zero Dirichlet values. The correction has gradient of the same root mean square bound by testing the equation. What remains of $U$ is harmonic. The oscillation of its gradient on a central subdisk of relative radius $O(\rho)$ is at most $C\rho$ times its root mean square deviation from **any** constant matrix on the full $z$ disk by the interior harmonic estimate. Compare it with the mean of $C_2$ on $B_r$. The full disk cost is at most $C(E(r)+\mathcal T(r)+\epsilon(r))$. On $B_{\rho r}$ the correction gradient costs at most $C\rho^{-1}(\mathcal T(r)+\epsilon(r))$ by area comparison. Add the errors (16) in going back to the full matrix. This gives (18) on the indicated disk. Taking the supremum for all smaller radii gives the same inequality by monotonicity. Only the uniform two-dimensional comparisons entered $C_2',C_3'$.

Choose $\rho$ so that $C_2'\rho\le1/4$, then $\xi$ sufficiently small and $s$ large to absorb the contribution from $D B_* E(r)$ in (13) into a further $E(r)/4$. Thus
$$
 E(\rho r)\le \tfrac12 E(r)+
 \min\{s^{-1/2+O(\xi)},\,M^4 r^{1/2}\}. \tag{19}
$$
All averages and low-frequency terms here are on the fixed labels. In particular (17) also bounds oscillations at radii bounded below. The bounded bootstrap gives $E(1)\le 2 B_*$, and for radii below $\rho$ the same argument as (18), taking the supremum and using (17) on $[\rho,1]$, gives $E(1)\le s^{O(\xi)}\eta(1+D)$. Indeed
$E(1)\le\max\{C_\rho Y_0,E(\rho)\}$ and (19) applies at $r=1$.

Sum (19) on the geometric sequence $r=\rho^j$. For any $N$,
$$
 \sum_{j=0}^{N} E(\rho^j)
 \le 2 E(1)+2\sum_{j=0}^{N-1}
            \min\{s^{-1/2+O(\xi)},M^4\rho^{j/2}\}.
$$ Through the first $C_\rho(1+\log M)$ indices pay the first error, and then sum the second by making $C_\rho$ sufficiently large. The tail can be bounded by $M^{-1}$. Since the change of the mean between nested disks costs at most $C_\rho E(r)$ by area comparison, smoothness gives at every center
$$
 |\chi|\le s^{-1/2+O(\xi)}(1+D+\log M) . \tag{20}
$$
By the choices of exponents this is less than $B_*/2$ for large $s$. The comparability of the cut metric under the bootstrap ensures that immersion cannot first fail while the bound holds. Compactness of the parameter sphere, smooth geodesic dependence and continuity therefore give (9)–(20) and immersion through all of $0\le\tau\le D$. We used the Jacobi equation neither with a small $L^1$ curvature coefficient nor with a small curvature supremum.

## 6. A competing arrival

We exclude a cut on the original boundary through affine increment $s^\theta$ after $S_R$, using the normalization $P=e_3$ at the crossing. Suppose a generator on this short segment is met by a different generating label at $q$. Denote its starting point on $S_R$ by $x'$ and that of the competitor by $x$. The latter has also passed $S_R$ by the known exterior and its past saturation. At the crossing uniqueness already holds. We recall how one controls the initially unrestricted length of the second segment, since a short immersion estimate on its own would not suffice.

The comparison of WaveZone.md §7.1 uses only the exterior and (2), through (8) and (10) there. It gives for the second affine increment $l$ and the distance on $S_R$
$$
 l<s^{3\theta},\qquad d_{S_R}(x,x')\le s^{2\theta+O(\xi)}. \tag{21}
$$
In detail the two crossing times and endpoint are in $[s,s^{1+6\xi}]$. The causal cutoff of WaveZone.md §4 equals one along the whole competitor from its crossing since it is one at $q$ and nonincreasing on future causal paths. Hence this arc is in the exterior of (2). Move the arc to the past on $T$ lines by proper time $s^{2\theta}(t_q/t)^{C_0}$, for large fixed $C_0$. The displacement is $s^{2\theta+O(\xi)}$. Its negative time derivative absorbs the error in the cone from the differential of the fixed-displacement flow, bounded by $C(K,b_0)$ times displacement divided by $t$ by (2). Thus the moved arc is future causal and ends strictly timelike before $x'$ by the short arc's displacement bound. It can be joined to $x'$ within the known past side, which also contains the displacement up to $x$. In that side the change of $u+v$ controls time and observer length up to $s^{O(\xi)}$ on causal paths with $v\le R$. Both comparison paths have the same optical change since $x,x'$ are on one sphere, so this change is at most $s^{2\theta+O(\xi)}$. Restoring the shifts and using the affine speed bound gives the length claim. Projecting both paths first along $e_4$ and then along $\Omega^2 e_3$ to the cut costs only $s^{O(\xi)}$ by the Ricci coefficient estimates over these short optical changes, proving the distance claim. These comparisons do not estimate the curvature beyond the reference sheet.

## 7. Excluding close labels

By (21) both elapsed parameters $\tau_1,\tau_2$ are at most $s^{3\theta+O(\xi)}<D$. Join the two labels by a shortest arc on $S_R$ of length $a_*>0$, with parameter $y\in[0,1]$ and constant speed. At each label take the point at parameter $(1-y)\tau_1+y\tau_2$. This is a closed curve $\Gamma$ in spacetime. The initial arc and the swept rays lie in one of the frame boxes of §3 by (21), the initial label comparisons and the trial length. They lie in a smaller convex coordinate subbox there. Write $d_*=a_*+|\tau_2-\tau_1|$. By (9) the $G$ length of the loop is at most $s^{O(\xi)}d_*$.

Choose a covector of unit $G$ norm at the starting label with pairing at least $s^{-O(\xi)}d_*$ against
$$
 a_* e+(\tau_2-\tau_1)p ,
$$
where $e$ is the unit arc tangent. Indeed the Lorentzian square of the displayed vector is $a_*^2$ and the triangle inequality, $|e|_G\le s^{O(\xi)}$ and $|p|_G=\sqrt 2$ give the bound for the other component too. Extend this covector as $\zeta$ with constant frame components. Thus $|\nabla\zeta|_G\le C\eta$. Along the initial arc $|\nabla_e e|_G\le s^{-1+O(\xi)}$ by its geodesic property and the two initial null second forms. The same estimate holds for $\nabla_e p$ there. Consequently the pairing along the arc changes by at most $s^{O(\xi)}\eta a_*d_*$. Passing up the rays to the velocity of $\Gamma$ changes it by at most
$$
 s^{O(\xi)}D(\eta+B_*+s^{-1})d_*
$$
by differentiating the pairing, using (9) and the equation for $p$. These errors are smaller than half the initial lower bound for all sufficiently large $s$, uniformly for $d_*>0$. It follows that
$$
 \int_\Gamma\zeta\ge s^{-O(\xi)}d_*.
$$
But the straight coordinate cone from a point of this loop has parametrized area at most $s^{O(\xi)}d_*^2$ by uniform metric comparison. Stokes and (8) give an upper bound $C s^{O(\xi)}\eta d_*^2$, a contradiction by (21). This argument includes arbitrarily near labels, without differentiating a curvature bound along their separation.

## 8. The full boundary

The local last-point argument of WaveZone.md §7.2 now applies. For the open initial ball the positive-time boundary of dependence is the achronal boundary of the chronological future of its closed initial complement. Compactness of past shadows gives a causal segment from that complement to every boundary point. The absence of a timelike shortcut forces an orthogonal null generator from the rim, on the inward branch. At a proposed last point in the short interval there is no other generating label by §§6–7 and no failure of immersion by §5. In a timelike flow box the achronal boundary and the local immersed branch are graphs. A sequence of nearby boundary points generated outside that branch would give a limiting generator by compactness of the past slab of a slightly later point, with uniform velocity control on that compact set by smoothness and the time-energy inequality. The label agrees by uniqueness, and the parameter by temporality, contradicting avoidance of the branch. Thus the graphs agree in a neighborhood and continuation on the boundary follows. Restoring the initial affine normalization costs a bounded factor. This proves the stated theorem.

## 9. A criterion using only first derivatives throughout

Here is a case in which even the stretched exponential input can be dropped. Retain (1) and (2) on the exterior. Suppose on the whole development to the future of the initial slice that the lapse is comparable to one, and
$$
 \sup_{\Sigma_t}|\nabla T|_G\le C(1+t)^{\delta-1},\qquad
 0<\delta<1/2. \tag{22}
$$
Only the interior needs this additional test. Then the full conclusion of Christodoulou A26 holds. In particular (22) permits power growth, of any fixed exponent below $1/2$, in the bound on the time integral of the interior supremum. No curvature input, spatial metric comparison or asymptotic decay on later time strips is required.

To prove this, use the rank-two estimate of WaveZone.md §5 with length unit one and only an outer cutoff. For each large target $s$ this cutoff is one inside $C_0$ and out to $v=V=s^2$ on the known side, then a smooth nonincreasing function of $v/V$ vanishing at $2V$. The reference sheet has $v\le w_b+Cs$ through $t=s$. The cutoff is smooth on that slab, has causal outflow and has $G$ differential bounded by one for large $s$ by the boost estimate there. Its support lies within initial labels $|x|\le C V$, since on the known side $w(x)\le v$, and every interior label was originally inside or crossed $C_0$ by $t=s$. It has compact support on the slab. For the annulus in (3) with, for example, $\sigma=1/4$ it equals one at $s$, since $v\le w(x)+Ct$ on the known side. Initial rank-two energy is uniformly finite by (1) and the vacuum evolution equations for the initial jets, independently of this cutoff.

Use scalar volume transport and (22) to bound the slice volume of the support by
$$
 C V^3\exp(C(1+s)^\delta).
$$
On each time doubling block $[d,2d]$ for $d$ large, divide into intervals of length comparable to $c d^{1-\delta}$ with small fixed $c>0$. On each such interval the time integral of the supremum in (22) is small, so the normal-line comparisons in the interpolation proof are uniform. With $H_*=C d^{\delta-1}$, the factor multiplying the supremum of the top flux norm on the right of (15) of WaveZone.md is less than $1/2$ by choice of $c$, and all lengths are at least one. The proof uses only bounded lapse ratios, time-integrated deformation on each such piece, $H_*\le1$ and the cutoff properties there. The constants do not depend on $d$ or on the number of pieces in the doubling block. If needed cover the last piece by continuing through the end of its block, using the same cutoff and the volume estimate through $2s$ instead of $s$. There are $O(1+s^\delta)$ pieces.

For the fixed initial interval with possibly larger deformation use a fixed smaller length unit, so that the rescaled deformation is at most one and the equal subdivisions absorbing the last term are each at least one rescaled unit. This costs fixed factors only. More explicitly first subdivide in physical time so the product of length and the physical supremum is small, and then choose the length unit $\ell_0$ no larger than one and the shortest piece. This preserves the cutoff derivative bound because the new norm is $\ell_0|d\phi|_G$. Compactness of the support follows also directly from the initial label bound, since normal transport is defined on the full finite strip by the Cauchy property. This product is invariant under the rescaling. The additive term from the volume on any piece is bounded by a polynomial in $s$ times $\exp(C(1+s)^\delta)$. Iteration gives
$$
 \|F_2(s)\|_{L^2(\mathcal A_s,g(s))}
 \le C(1+s)^C\exp(C(1+s)^\delta).
$$
Choose $\delta<\beta<1/2$ in (3), obtaining a contradiction if A26 fails.

The whole-space corollary would be too restrictive as an assumption for freezing a black hole interior by a collapsing lapse. The main theorem keeps both foliation estimates exterior and does allow uncontrolled inner evolution. Neither result assumes that the spacetime is future null complete. The proof specifically concerns large incoming fronts normalized on the original data.

## 10. Comparison and checks

* [Klainerman–Rodnianski, On the radius of injectivity of null hypersurfaces, Theorems 2.7–2.9](https://arxiv.org/abs/math/0603010) control null boundaries from points in a finite spacetime region, using in particular curvature and deformation bounds. Compare also their [sharp trace theorem on null hypersurfaces with finite curvature flux, Theorem 4.5](https://arxiv.org/abs/math/0309459). Here the fronts start on spheres of large radius, and the argument bounds their full null second forms pointwise via two mean oscillation estimates and the vacuum equations. Applying a conjugacy radius bound with an uncontrolled curvature parameter at each point would not give (20). We make no claim of a new lower bound for arbitrary vertex cones under the hypotheses of those theorems.
* [Li–Zhu, arXiv:1406.0048, Theorems 1–2](https://arxiv.org/abs/1406.0048) study local extension from characteristic data with decay. A fixed retarded-time extension by itself would not yield divergent transverse lengths, and divergent transverse lengths by themselves do not exclude cuts. Even in Minkowski space the inward front of a round sphere cuts at its center although each generator continues forever. The present proof uses large spheres, uniform immersion and the actual common dependence boundary.
* The nonflat trapped examples in ExteriorAffine.md §6 with a static far end and the genuinely radiating examples in WaveZone.md §8 satisfy the assumptions including the upper bound in (3) for some order, by considerably stronger bounds. In the former the global assumption (22) with uniform lower lapse is not used. The allowance for large curvature in (3) is a theorem about how little a priori control suffices. No construction of a solution realizing the proposed lower growth in a failed test, or assertion of sharpness of the power $1/2$, is intended.
