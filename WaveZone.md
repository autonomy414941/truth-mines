# An affine completeness criterion allowing large inverse-time deformation in the wave zone

**Paper theorem for scrutiny.** This addresses two distinctions in weak cosmic censorship. Outgoing radiation can contribute order $1/t$ to the normal deformation, so even its logarithmic mean need not be small. And existence for a long affine interval need not mean that the geodesic generates a boundary on that interval. We give separate conclusions for transverse existence and the full initial-sphere test. The estimates for the latter use a single curvature derivative order on a sequence of annuli. The order can be chosen arbitrarily high. NarrowBands.md gives a stronger localization and includes the polynomial endpoint. It also gives a shorter, direct comparison of competing arrivals.

## 1. The two conclusions

Let smooth complete vacuum data on $\mathbb R^3$ satisfy, in Cartesian coordinates on the end,
$$
 g-I=O_8(|x|^{-\lambda}),\qquad k=O_7(|x|^{-1-\lambda}),
 \qquad \lambda>1/2. \tag{1}
$$
Each spatial derivative up to the indicated order gains one inverse power. In the future of the initial surface in its smooth maximal globally hyperbolic development take a smooth Cauchy temporal foliation $0\le t<\infty$ beginning on that surface. In normal transport of the initial labels write
$$
 \mathbf g=-n^2dt^2+g,\quad T=n^{-1}\partial_t,\quad
 G=\mathbf g+2T^\flat\otimes T^\flat,\quad F_j=|\nabla^j\mathbf{Rm}|_G .
$$
All curvature derivatives are spacetime covariant derivatives. Use induced spatial volume on time slices. Assume only on $X_t=\{|x|\ge a(1+t)^\alpha\}$, for fixed $a>0$, $0\le\alpha<1$, that
$$
 b_0\le n\le b_0^{-1},\qquad
 H(t)=\sup_{X_t}|\nabla T|_G\le K/(1+t),\qquad b_0>0,\quad K<\infty . \tag{2}
$$
Thus the deformation in (2) is the square root of $|k|^2+|\mathcal D\log n|^2$ for $k=-\partial_tg/(2n)$ and spatial connection $\mathcal D$. No smallness condition on $K$ or on an average of $tH$ is imposed. There is no spatial metric comparison hypothesis in the transported labels. There is no assumption about the region inside the moving tube.

**Theorem.** Under (1)–(2) the following hold.

1. There is a large initial coordinate ball $B_0$ whose outgoing boundary $C_0$ is complete. For any smooth future transverse null field on its initial rim, parallel transported up the outgoing generators, the maximal future affine length in that transverse direction tends to infinity **uniformly** along the cone. This is the transverse affine-length clause of [Shlapentokh-Rothman, Definition 1.2](https://doi.org/10.5802/crmeca.284), used here also with weaker asymptotic data. For the geometry of the reference cone we use precisely Shen's complete foliation and estimates in §2. In particular we do not assert convergence of its optical lapse to $1/2$ at fixed retarded time, or the strongly asymptotically flat hypothesis in that definition for all (1). The same long existence holds for the inward normal rays of all sufficiently large initial coordinate balls, measured from their crossings of $C_0$, with unit initial energy.
2. Fix any $\sigma>0$ and integer $m\ge2$. Suppose
$$
 \liminf_{s\to\infty}
 \frac{\log\left(2+\|F_m(s)\|_{L^2(\mathcal A_s)}\right)}{\log s}
 < m-\tfrac32,\qquad
 \mathcal A_s=\{s^{1-\sigma}\le |x|\le s^{1+\sigma}\}. \tag{3}
$$
Then the development has complete future null infinity in the sense of [Christodoulou, A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf). For every $A>0$ there is a larger initial coordinate ball $B$ such that **every** incoming generator on the positive-time boundary of dependence of $B$ crosses $C_0$ and remains a generator for at least $A$ further affine length, normalized at $\partial B$ by $T-N$, with $N$ outward unit normal. In fact on a subsequence witnessing a fixed strict gap in (3) the guaranteed length grows as a positive power of $s$.

In assertion 2 choose a witness to (3), including the strict gap and the order, before fixing the sufficiently far-out reference sphere from assertion 1. That one sphere is then fixed for the entire affine-length test, independently of $A$ and of the sequence index. No simultaneous choice for all possible witnesses is required.

In particular if (1)–(2) hold and the full affine test fails, then on **every** such annulus for **every** $m\ge2$ and every $\delta>0$ one has
$$
 \|F_m(s)\|_{L^2(\mathcal A_s)}\ge s^{m-3/2-\delta}
 \quad\text{for all sufficiently large } s
$$
when the exponent is positive. Frames and units are fixed as above. A fixed polynomial growth bound independent of derivative order on a sequence suffices even if the power is large. For $m=2$ the threshold is $1/2$ and no zeroth order curvature bound is assumed. For a radiation profile of bounded width on a shell of area $O(t^2)$, even an arbitrarily large fixed multiple of $1/t$ for $F_m$ costs only a constant in (3). This scaling check alone is not an existence assertion for a prescribed profile. No genericity of the hypotheses is asserted.

**Proof strategy.** The early part of an incoming ray is controlled by the proper time available in the known double-null exterior, and the boost comparison on the later part runs over a time ratio bounded by an arbitrarily small power of the radius. Projection of the known sheet along the normal gives the needed local coordinates beyond it. A weighted interpolation inequality for spacetime covariant derivatives propagates just the top energy through the short ratio of times. Near the sheet a local curvature estimate uses the curl of the normal derivative. Finally a comparison of potential arrivals excludes both far and near pairs of generating labels.

## 2. Locating the exterior without a small logarithmic mean

Use [Shen, arXiv:2405.00735v2, Theorem 3.3](https://arxiv.org/abs/2405.00735v2), with the conventions, initial smallness verification and open-domain identification of IntegrableExterior.md §1.1. We recall the precise input. The initial coordinate spheres have area radius $w$, asymptotic to $|x|$, with radial derivative and $N(w)$ tending to one. Starting sufficiently far out, use optical functions $u,v$ with initial values $-w,w$, and put
$$
 L=-\nabla u,\quad \underline L=-\nabla v,\quad
 \mathbf g(L,\underline L)=-1/(2\Omega^2),\quad
 e_3=2\underline L,\quad e_4=2\Omega^2 L,\quad T_0=e_4+e_3/4.
$$
Here $e_4(v)=1$, $e_3(u)=\Omega^{-2}$, $\mathbf g(e_3,e_4)=-2$, $T_0$ is future unit, and $G_0$ its observer metric. In the known exterior $v\ge |u|\ge w_0$, $u<0$, its spherical sections $S(u,v)$ have area radius $r$. For arbitrarily small fixed $\xi>0$, taking $w_0$ sufficiently large, use
$$
 r\asymp v,\quad (2\Omega)^{\pm2}\le C(v/|u|)^\xi,\quad
 |\nabla e_3|_{G_0}+|\nabla e_4|_{G_0}
       \le C v^{-1}(v/|u|)^\xi. \tag{4}
$$
These are the bounds from the Ricci formulas and the first angular Sobolev estimates specified in the cited section. In particular along each $e_3$ ray the integral of $|\nabla_{e_3} T_0|_{G_0}$ in its parameter $\Omega^2du$ is at most
$$
 C\int_{-v}^{-w_0} v^{-1}(v/|u|)^{2\xi}\,du\le C .
$$
No bound by that constant along outgoing generators is used. The closed side $\mathcal S=\{u\le-w_b\}$ for $w_b>w_0$ is past saturated down to the initial slice. Its sheet $C_0=\{u=-w_b\}$ has complete outgoing generators and is the future boundary from the initial ball with rim $w=w_b$. Its sections on compact time strips are compact. All statements are in the original development. The Cauchy property applies to every inextendible timelike integral curve of the normal, giving full finite-strip transport by smooth dependence. For the sheet, escaping $v$ gives escaping initial feet of the incoming generators, impossible in the compact initial causal shadow of a point just to the future of an alleged endpoint. The inextendible generators thus cross all Cauchy levels. Parametrization by time and compact initial angles proves the stated compactness. The moving tube on any initial compact strip has compact closure in these transported coordinates and compact initial causal shadow, so sufficiently far-out sheets avoid it. See also NarrowBands.md §2 for the precise radial initialization, size norm and coefficient check in Shen (2.1)–(2.7), (2.13)–(2.14), §3.1.4, (3.3), Lemma 4.2 and Proposition 4.11.

The notation $v^{O(\xi)}$ in upper bounds allows a constant depending on the data and $\xi$ times $v^{C_*\xi}$, with exponent coefficient independent of $\xi$ and $w_b$. Lower bounds use the reciprocal convention. The coefficient may depend on $b_0,K$. Constants outside exponents below can be chosen independently of $w_b$ after $w_0$ is fixed, for the first contact argument.

Suppose provisionally that $\mathcal S$ is in $X$ up to a first contact with its inner tube. This holds on an initial strip if $w_b$ is large. Put $z=u+v$. On this portion
$$
 c z\le t\le C v^\xi z . \tag{5}
$$
For the lower bound follow $e_4+\Omega^2 e_3$ backwards to the initial slice. In the forward direction both $u,v$ increase at rate one and proper time at rate $2\Omega$. The parameter length is $z/2$. On the earlier half $|u|/v$ stays bounded below, since $|u|$ there is at least its terminal value plus $z/4$. Thus the proper time is at least $cz$. This forces the lower bound since $n\le b_0^{-1}$. For the upper bound use the normal line. There $dz/dt=n(-\mathbf g(T,L+\underline L))\ge b_0/\Omega$, since $-(L+\underline L)^2=\Omega^{-2}$ in Lorentzian norm. Use (4) and nondecreasing $v$.

We claim
$$
 b=-\mathbf g(T,T_0)\le C\quad(|u|\ge v/2),\qquad
 b\le v^{O(\xi)}\quad\text{everywhere on this portion}. \tag{6}
$$
On the earlier region $|u|\ge v/2$, the whole past normal segment remains in that region and has $v'$ between $v/2$ and $v$. On its last half in $t$, the integral of $|d\log b|$ is bounded. Indeed its density is bounded by $C n H\,dt+C v^{-1}|T|_{G_0}n\,dt$ by (4) and observer comparison. The first term has bounded integral on $[t/2,t]$ by (2) and the second costs at most $C v^{-1} dz$ since $\Omega^{\pm1}$ are bounded. Also $dz/dt\ge c b$ there. Consequently $z\ge c t b$ at the endpoint, and $z\le Ct$ by (5). This proves the first bound. On the remaining part use the incoming $e_3$ ray from $u=-v/2$. The contribution to $|d\log b|$ from differentiating $T_0$ has bounded integral by (4). That from differentiating $T$ costs $C n H\,dt$, since $|e_3|_G=\sqrt2 n\,dt/d\ell_3$ in its parameter $\ell_3$. Here $c v\le t\le C v^{1+\xi}$ by (5), so this integral is at most $C+C(b_0,K)\xi\log v$. This proves (6). It is important that the potentially large $K$ did not multiply the full logarithmic interval from the initial slice.

Along a normal line $du/dt\ge c v^{-O(\xi)}$ by (4), (6) and the null observer comparison. Thus
$$
 w(x)\ge w_b+c t v^{-C_*\xi},\qquad v\le w(x)+C t . \tag{7}
$$
The latter follows from $v-|u|=z\le Ct$ and the initial value of $u$. Since $w(x)\asymp |x|$ and $1-C_*\xi>\alpha$ after decreasing $\xi$, (7) precludes contact at $|x|=a(1+t)^\alpha$ for large $t$ and then for all $t$ upon increasing $w_b$. The first contact argument uses the compact separating sheet on every bounded time strip, with the unbounded side initially outside the tube. Thus (5)–(7) hold on all of $\mathcal S$. In particular the sheet at late times satisfies $v\le w_b+Ct$, $|x|\ge c t^{1-C_*\xi}$. Its nearby normal segments of length $o(t)$ remain in $X$ with a margin, since $x$ is constant on them and the lapse has the bounds (2) as long as they stay in $X$.


## 3. Coordinates near the crossing and transverse affine existence

Let $R$ be large and $S_R=S(-w_b,R)$. On $C_0$ near each point of $S_R$ use coordinates $(v,y^1,y^2)$ with $y$ transported along $e_4$. At $S_R$ one can use a disk of radius $cR$ in $y$ with the sphere metric uniformly comparable to Euclidean. Indeed start on the initial sphere $w=R$ with the usual angular coordinates multiplied by $R$, and follow the incoming generators, using $u$ as parameter. The norm of an angular variation has logarithmic derivative bounded by $\Omega^2|\underline\chi|$ with $\underline\chi$ the second form of $e_3$. The derivative on the factor $\Omega^2$ contributes zero by orthogonality. The integral is bounded by (4), so the original comparison persists. Along $e_4$ over $|v-R|\le R^{2/3}$ the corresponding cost is $O(R^{-1+\xi}R^{2/3})$. The restriction of $G_0$ to the sheet is therefore uniformly comparable to $dv^2+|dy|^2$ there.

Project along the lines of $T$ and keep $v,y$ as **labels of the crossings** on subsequent or preceding slices. This change of labels is one-to-one by achronality, and locally smooth with smooth inverse by transversality. Each of the lines has the given range of Cauchy times. Use $t$ as time coordinate. The differential of crossing time along the sheet has size at most $R^{O(\xi)}$ in the preceding coordinates by (6). For a sheet variation $J$ the fixed-$t$ differential at the crossing is $J+\mathbf g(T,J)T$. Its squared norm is $\mathbf g(J,J)+\mathbf g(T,J)^2$, comparable to $|J|_G^2$ since $J$ belongs to a null hyperplane. Therefore in a coordinate box centered at a crossing with each side of order $R^{1/2}$ the metric $G$ and its inverse are bounded by $R^{O(\xi)}$. To see this throughout, the crossing time on these labels differs from the central value by at most $R^{1/2+O(\xi)}$. This gives a relative $o(1)$ time interval by (5). It is in $X$ by (7). Integrate $\partial_t g=-2nk$ on these lines to keep spatial comparison and use (2) for the time direction. This argument requires no derivative bound on the transported coordinate coefficients.

For any affine null velocity $P$ in $X$, $e=-\mathbf g(T,P)$ obeys
$$
 |d\log e/dt|\le 2n H,\qquad dt/dl=e/n \tag{8}
$$
in affine parameter $l$. An initial future null velocity at $S_R$ of $G$ norm at most $R^{C_*\xi}$ for a fixed $C_*$ therefore gives an actual null geodesic through at least $R^{1/4}$ further parameter, for sufficiently small $\xi$. Indeed the coordinate displacements up to first exit are at most $R^{1/4+O(\xi)}$ by (8) and the box comparison. Position and velocity stay in a compact part of a smooth chart for fixed $R$, which gives continuation.

The null velocities of the incoming sheet are $e_3/(2 N(w)_{\rm initial})$ with initial energy one. The conversion factors and inverses are bounded by (1), since $e_3$ is affine, and (6) controls $e_3$ at the crossing. We also check the parallel transverse prescription. Let $P$ be parallel along an outgoing generator with initial value from a smooth future transverse null field. Write $P=a_3 e_3+a_4 e_4+Z$ with $Z$ angular. Since $L$ is affine, $-\mathbf g(P,L)=a_3/\Omega^2$ is a positive constant bounded above and below uniformly for these data on the reference sphere. In particular $a_3$ and its inverse grow at most as $C v^\xi$. In the projected equation for $Z$ only $a_3(\nabla_{e_4} e_3)_{\rm angular}$ contributes to the variation of length, since $\nabla_{e_4} e_4$ is parallel to $e_4$. Thus
$$
 |Z|\le C+C\int_{w_b}^v y^{-1+2\xi}\,dy,\qquad a_4=|Z|^2/(4a_3).
$$
The $G$ norm at $S_R$ has the required bound by (6), proving assertion 1. Along each outgoing generator $v\to\infty$ at infinite affine time, by completeness and the regular finite optical triangles. No curvature estimate beyond the reference sheet has entered so far.

## 4. A finite outflow region about the wave zone

For assertion 2 choose a fixed $0<\delta<m-3/2$ and arbitrarily large $s$ such that
$$
 \|F_m(s)\|_{L^2(\mathcal A_s)}\le s^{m-3/2-\delta}. \tag{9}
$$
Take $R=s^{1+2\xi}$ and $s\le t\le s^{1+6\xi}$. The whole cut $S_R$ lies strictly in this time range with room for the boxes of §3 by (5). Take $\xi$ sufficiently small in terms of $m,b_0,K,\alpha,\sigma,\delta$, before fixing the reference end. The notation $s^{O(\xi)}$ has the same convention as before, now allowing exponent constants depending also on $m$. All losses below are finitely many such powers. In energy propagation uniform constants used once per dyadic time block will depend only on $m,b_0,K$.

Immediately inside $C_0$ let $c(x)$ be the time its normal label crossed the sheet and put
$$
 h(t,x)=\int_{c(x)}^t n(t',x)\,dt',\qquad
 D(t)=s^{3/4}(t/s)^{-D_0},\qquad \zeta=h/D(t).
$$
Use the construction only for $c(x)>t/2$. On this band the lines stay in $X$ by (7). At the crossing $|\mathcal D h|=1$ by nullity, and $\partial_t h=n$. On $0\le h\le 2D(t)$, differentiating at a fixed label and using (2) yields
$$
 \big||\mathcal D h|-1\big|\le C(b_0,K)D(t)/t,\qquad
 |dh|_G\le C(b_0,K).
$$
Indeed the spatial differential varies by $\mathcal D n$ and the metric by $-2nk$, for time at most $2D/b_0$. Choose $D_0$ sufficiently large in terms of $b_0,K$ so that
$$
 \partial_t\zeta\ge n|\mathcal D\zeta|\quad(1/2\le\zeta\le1).
$$
Choose $\xi$ small enough that $D\ge s^{2/3}$ throughout. Take a smooth nonincreasing cutoff $\phi$ of $\zeta$ equal to one through $1/2$ and zero from 1 on, extended by zero deeper inside and by one on $\mathcal S$. The seam $c=t/2$ is beyond the support. Crossings persist smoothly, and limits on any compact time strip are crossings by compactness of the relevant piece of sheet.

On the known side cut off also at large $v$ by a smooth nonincreasing function of $v/V$ equal to one through 1 and zero from 2 onwards, $V=s^{1+8\xi}$. This is one on $C_0$ throughout the time interval by (5) for large $s$. Denote the final cutoff still by $\phi$. It has compact support on the strip, is nonincreasing on every future causal path, takes values in $[0,1]$ and satisfies
$$
 |\nabla\phi|_G\le s^{-1/2} \tag{10}
$$
eventually. For the outer cutoff use $|dv|_G\le C v^{O(\xi)}$ from (6). The other gradient is bounded by $C/D$. The support is in $X$, and on the initial slice at $t=s$ of this estimate it is contained in $\mathcal A_s$ by (7) and $w(x)\le v$ for the preceding normal line on the known side. In the added collar apply those bounds at its crossing time, at least $s/2$. Decreasing $\xi$ absorbs both constants and powers in the fixed annular margins. The boxes of §3 about $S_R$ lie where $\phi=1$. Indeed within them the time lag from the known crossings is at most $R^{1/2+O(\xi)}$ and $v\le w_b+Ct$ at the crossings. In the box portion on the known side $v$ is bounded by its value at the crossing along the normal.

The spacetime volume of the whole support is at most $C s^{4+O(\xi)}$. For the known part integrate $C\Omega^2 r^2\,du\,dv$ using (4) and $v\le 2V$. For the collar use the normal flow starting on the sheet. Its spacetime volume density in proper time is the $T$ flux density of the volume form on the sheet multiplied by the exponential of the integrated $\operatorname{div}T$, which is bounded by (2) here. The sheet density is $|\mathbf g(T,e_4)|$ times sectional area times $dv$, with the first factor bounded by $v^{O(\xi)}$. Integrate to $v\le 2V$ and through proper time at most $s^{3/4}$. No Euclidean volume comparison on the initial transported coordinates was used.


## 5. A weighted estimate at arbitrary derivative order

We prove the estimate including the time endpoints. It is local to the support in §4. On a time interval $I$ in a dyadic block $[d,2d]$ use length units $\ell=s^{1/2}$, meaning the metric is multiplied by $\ell^{-2}$, time by $\ell^{-1}$, and the unit normal by $\ell$. Within this section all norms and derivatives use those units. Assume $I$ has rescaled length $l\ge1$. Let $H_*$ be a positive upper bound for the rescaled $|\nabla T|_G$ on the support, with $H_*\le1$. We may take $H_*=\ell(1+K)/d$. We have $|\nabla\phi|_G\le1$ and $\int_I \sup_{\operatorname{supp}\phi} |\nabla T|_G\,dt\le C K$ with supremum zero on empty sections.

Use the measure $l^{-1} dt\,d\mu_g$ for spacetime norms on $I$, writing
$$
 P=2(m+1),\qquad p_j=P/(j+1),\qquad
 A_{j,p}=\|\phi^{j+1} F_j\|_p,\quad
 U=A_{0,P},\quad M=A_{0,2}+A_{m,2}.
$$
Write $\mathcal V$ for the measure of the support in these units. We prove
$$
 \begin{split}
 A_{j,p_j}&\le C U^{1-j/m} M^{j/m},\\
 U^{1+1/m}&\le C H_* M^{1/m},\qquad
 M\le C\big(A_{m,2}+H_*\sqrt{\mathcal V}\big).
 \end{split} \tag{11}
$$
Constants depend only on $m,b_0,K$. No spatial Sobolev constant or spatial metric comparison will enter.

### 5.1. Interpolating all derivative slots

For $1\le j<m$ and $2/p=1/q+1/r$ in the finite range of exponents used below, we have
$$
 A_{j,p}\le C\left((A_{j-1,q}A_{j+1,r})^{1/2}+A_{j-1,p}\right). \tag{12}
$$
For the outermost spatial derivative of $\nabla^{j-1}W$, $W=\mathbf{Rm}$, integrate its squared norm on slices against $\phi^{p(j+1)} F_j^{p-2}$. Differentiate the weight and spectator contractions as well. Covariant integration by parts in the projected slots costs $C|k|$, and the scalar derivative of $F_j$ costs $C(F_{j+1}+H_*F_j)$, with regularization at zero. For $2<p<4$ use $(F_j^2+\epsilon^2)^{(p-2)/2}$ and $F_j^2(F_j^2+\epsilon^2)^{(p-4)/2}\le(F_j^2+\epsilon^2)^{(p-2)/2}$ before passing to the limit. Thus the integral in spacetime is bounded by
$$
 C A_{j,p}^{p-2}\left(A_{j-1,q}A_{j+1,r}+A_{j-1,p}A_{j,p}\right).
$$
Indeed in differentiating $\phi$ one loses at most one power, paid by the weight $\phi^j$ in $A_{j-1,p}$. This estimates the spatial part of the full integral $A_{j,p}^p$.

The time slot needs a different argument, to avoid boundary terms or commutations. Work on a normal line in proper time, and use a parallel trivialization to differentiate $Z=\nabla^{j-1}W$. On lengths at most one the comparison cost is bounded. There
$$
 |Z''|\le C(F_{j+1}+H_* F_j)
$$
by the acceleration term. At a point with $\phi=\phi_0>0$ use either a forward or a backward segment of length $0<h\le c\phi_0$, within the time interval, with a single choice of direction for all such $h$. This is possible by $l\ge1$, the lapse bounds on the support and $|\nabla\phi|\le1$ in observer norm. The cutoff stays comparable to $\phi_0$ up to that length. Indeed take $c<\min(1/2,b_0/2)$ and the direction with at least half the coordinate interval available. The segment cannot leave $\phi\ge\phi_0/2$ by the derivative bound. Positivity on the normal line is a single interval by monotonicity. The elementary one-dimensional estimate for a twice differentiable vector function is
$$
 |Z'(0)|\le C h^{-1}\fint_{\rm seg}|Z|+C h\fint_{\rm seg}|Z''|.
$$
Subtract the constant by integrating Taylor's formula against a bounded rescaled signed weight with mean zero and nonzero first moment.

Denote by $D_i$ the one-dimensional maximal average on that line of $\phi^{i+1}F_i$, restricted to the time interval and the connected portion of positive cutoff. After multiplication by $\phi_0^{j+1}$ the bound is at most
$$
 C\left[\frac{\phi_0}{h}D_{j-1}+
           \frac h{\phi_0}(D_{j+1}+D_j)\right].
$$
Optimizing over $h$ gives $C D_{j-1}+C\sqrt{D_{j-1}(D_{j+1}+D_j)}$. These maximal operators are bounded in every finite $L^p$ used, uniformly on the spacetime measure. In fact the slice volume density in transported labels changes by the exponential of $\int\operatorname{div}T$ in proper time, bounded on each such interval by the dyadic bound, and the lapse is comparable to one. Apply the one-dimensional maximal inequality separately on these intervals and integrate in labels. Hence the $L^p$ norm of the weighted time slot is bounded by the right side of (12) plus $C\sqrt{A_{j-1,p} A_{j,p}}$. Combining with the spatial estimate and absorbing by Young gives (12). All calculations took place on compact pieces for each fixed scale.

First (12) with exponents 2 gives $A_{j,2}\le C M$. Next take $(q,p,r)=(p_{j-1},p_j,p_{j+1})$. For the lower term interpolate
$$
 A_{j-1,p_j}\le A_{j-1,p_{j-1}}^{1-\theta} A_{j-1,2}^\theta,
 \qquad \theta=1/(m+1-j).
$$
It follows that $A_{j,p_j}\le C U^{1-j/m} M^{j/m}$. For details of the finite interpolation step, in the first case normalize the sequence by $M$ and in the second by $U^{1-j/m} M^{j/m}$. Zeros can be treated by limits. For either normalized sequence $a_j$, endpoints are bounded, and
$$
 a_j\le C\big(\sqrt{a_{j-1}a_{j+1}}+1+a_{j-1}\big).
$$
Divide by $L^{j(2m-j)}$ with fixed $L$ large. At an interior maximum of the new sequence the two terms involving other entries cost at most $2C/L$ times that maximum. This proves the claims, including the first inequality of (11).

### 5.2. The curl and the endpoint terms

Set $B_{abc}=W_{abcd}T^d$. Its norm in $G$ controls $F_0$, since the purely spatial three-dimensional algebraic curvature is determined by its Ricci trace, fixed by the time components in vacuum. It is also the covariant curl of $\nabla T^\flat$ up to sign. Integrate this identity by parts over the slab with test tensor $\phi^P F_0^{P-2}B^{\sharp_G}$. The volume terms divided by $l$ cost at most
$$
 C H_*\left[U^{P-2} A_{1,p_1}
       +\|\phi F_0\|_{P-1}^{P-1}\right]
 \le C H_* M^{1/m} U^{P-1-1/m}. \tag{13}
$$
Indeed $1/p_1=2/P$. The lower term uses Hölder between 2 and $P$, with exponent $1/m$ on the $L^2$ norm after taking the $(P-1)$st power. This pays for derivatives of the cutoff and of $T$ in all observer contractions.

Both time endpoints cost at most $C H_* Y/l$ there, with
$$
 Y(t)=\int \phi^P F_0^{P-1}\,d\mu_g.
$$
The mean of $Y$ on $I$ and the mean of $|Y'|$ are each at most $C M^{1/m} U^{P-1-1/m}$. Differentiate in normal transport, using $\partial_t=nT$, the volume derivative and the same two Hölder terms as in (13), without the outer $H_*$. Thus each endpoint divided by $l$ has that bound since $l\ge1$. No time derivative of the lapse occurs. The left side of the tested identity divided by $l$ controls $U^P$, so (13) proves the second inequality of (11). Finally
$$
 A_{0,2}\le \mathcal V^{1/2-1/P} U
 \le C\mathcal V^{m/(2m+2)} H_*^{m/(m+1)} M^{1/(m+1)}.
$$
Young's inequality gives the last inequality of (11). This is how the zeroth-order energy input is avoided.

### 5.3. Energy growth through the indicated range

For $i+j=m-1$ the exponents $p_i,p_j$ give the product in $L^2$, and (11) gives
$$
 \|\phi^{m+1} F_i F_j\|_2\le C U^{1+1/m} M^{1-1/m}
 \le C H_* M. \tag{14}
$$
Use the square root $w_m(t)$ of the weighted Maxwell flux of $\nabla^m W$ through the slices, applied to a curvature pair with multiplier $T$ and $G^{-1}$ on spectator slots and weight $\phi^P$. This is uniformly equivalent to $\|\phi^{m+1}F_m(t)\|_{L^2(g)}$. The Maxwell tensor for a two-form $A$ is $A_{ac}A_b{}^c-\mathbf g_{ab}A_{cd}A^{cd}/4$. Its energy current is future causal by the electric and magnetic formula, also on summing spectator slots. Hence the derivative of the cutoff has favorable sign. The divergence differentiates all observer slots at cost $C_m H_*$. The other terms pair the two-form with its exterior derivative and divergence, bounded at rank $m$ by $C_m\sum_{i+j=m-1} F_iF_j$ by vacuum Bianchi and the Ricci identity. Integrating the energy inequality with the lapse bounds, regularizing the square root at zero, then applying Cauchy-Schwarz in time and (14), gives
$$
 \sup_I w_m\le w_m(\inf I)+
 C l H_*\big(\sup_I w_m+H_*\sqrt{\mathcal V}\big). \tag{15}
$$
For partial endpoints of $I$ use the whole-interval bounds for the nonnegative terms. This avoids an estimate on an interval of length below one.

Subdivide each time doubling block into a fixed sufficiently large number of equal pieces in physical time, so $C l H_*<1/2$ and $l\ge1$ for large $s$. One may use complete doubling blocks until first covering the required range. For this purpose enlarge the final time by at most a factor two in §4, leaving all strict exponent margins. The physical length of each piece is comparable to $d\ge s$ with constants depending only on $m,b_0,K$. Thus in rescaled units
$$
 \mathcal V\le C s^{4+O(\xi)}/(s\ell^3)=s^{3/2+O(\xi)}.
$$
The factor for converting a physical slice norm of $\nabla^m W$ to these units is $\ell^{m+1/2}$. Consequently the additive term $H_*\sqrt{\mathcal V}$ converted back is at most $s^{-m/2+O(\xi)}$. Through each whole block (15) in physical units gives a bounded growth factor depending only on $m,b_0,K$, plus this additive error times a fixed constant. There are at most $C+C\xi\log s$ blocks. The cutoff is the same throughout. By (9) we obtain, in physical units,
$$
 \sup_{s\le t\le s^{1+6\xi}}
 \|\phi^{m+1}F_m(t)\|_{L^2(g)}
 \le s^{m-3/2-\delta+O(\xi)}. \tag{16}
$$
In particular the unknown derivative norms on the inner tube have never entered.


## 6. Pointwise curvature near the crossing

Use the middle half of the coordinate boxes from §3, within the range where $\phi=1$. For $p$ there and any $0<r'\le 1$, let
$$
 M_m=\sup_{s\le t\le s^{1+6\xi}}\|\phi^{m+1} F_m(t)\|_{L^2(g)} .
$$
We show the bound
$$
 F_0(p)\le s^{O(\xi)}
 \left(\frac{1}{s r'}+(r')^{m-3/2} M_m\right). \tag{17}
$$
The power losses use only fixed algebraic powers of the box comparison constants.

Write $h=r'$. In a coordinate four-ball of radius $h$ about $p$ choose a bump $\chi$ equal to one on its half ball, with $|d\chi|_G\le s^{O(\xi)}h^{-1}$. Define
$$
 Q_j=\left(h^{-4}\int \chi^{2(j+1)} h^{2j} F_j^2\,d\mu_{\mathbf g}\right)^{1/2}.
$$
On this ball $|\nabla T|_G\le C/s$. Integration by parts of the full spacetime derivatives, with positive contractions in $G$ and spacetime divergence, gives
$$
 Q_j^2\le s^{O(\xi)} Q_{j-1}(Q_{j+1}+Q_j)\quad (1\le j<m),\qquad
 Q_0^2\le \frac{s^{O(\xi)}}{sh}(Q_0+Q_1).
$$
The last bound tests the curl in §5.2 with $\chi^2 B^{\sharp_G}$, differentiating the bump, $W$ and the observer factors. The normalized four-volume is bounded by $s^{O(\xi)}$. In the first bound one derivative on a bump is paid by the weight of $Q_{j-1}$. The finite maximum argument used for (12) gives $Q_j\le s^{O(\xi)}(Q_0+Q_m)$ with polynomial dependence because $m$ is fixed. Substitution gives $Q_j\le s^{O(\xi)}((sh)^{-1}+Q_m)$. Also $Q_m\le C h^{m-3/2} M_m$ by time integration.

To recover the central value, use straight paths $(t_p-z,x'_p+zv')$ with $|v'|\le1/2$ in these **local** spatial coordinates $x'$. Timelikeness is unnecessary. Along them the scalar derivative of $F_j$ costs $s^{O(\xi)}(F_{j+1}+s^{-1}F_j)$, by metric compatibility. Iterate the first-order inequality on $0\le z\le h'\in[h/5,h/4]$ for $j<m$, with the terms involving $s^{-1}$ giving bounded integrating factors. This bounds $F_0(p)$ by $s^{O(\xi)}$ times
$$
 \sum_{j=0}^{m-1} h^j F_j(h')+\int_0^{h'} z^{m-1} F_m(z)\,dz
$$
in path notation. Average in $v'$ and $h'$. The terminal terms cost $s^{O(\xi)}\sum Q_j$. The integral costs at most $s^{O(\xi)}M_m\int_0^h z^{m-1-3/2}\,dz$ by slice Cauchy-Schwarz. This is finite precisely in the range of integers used. This proves (17).

Take $\beta=\delta/(2(m-3/2))$ and $r'=s^{-1+\beta}$. The two terms in (17) including (16) cost $s^{-\beta+O(\xi)}$ and $s^{-\delta/2+O(\xi)}$. Thus for some fixed $\gamma>0$ depending only on $m,\delta$ and for sufficiently small $\xi$,
$$
 F_0\le s^{-\gamma} \tag{18}
$$
throughout these smaller boxes. All comparisons remain valid if the boxes are reduced by additional fixed factors.

## 7. Proving the full boundary assertion

Let $B$ have rim $w=R$ on the initial surface. Its inward rays are the generators of $v=R$ until $S_R$. They are on the actual dependence boundary there by past saturation of $\mathcal S$ and increase of $v$ on every timelike path in that side. The known foliation precludes a focal point or second label before or at $S_R$. Work from this cut with common affine velocity $e_3$ and zero parameter there. This is a smooth triangular parameter change on the original family and preserves immersion, since $e_3=2N(w)_{\rm initial}(T-N)$ initially and the elapsed affine parameter to the cut depends smoothly on the label.

Choose $0<\theta<\min(1/40,\gamma/20)$ and take $\xi$ small compared with all resulting strict exponent gaps. We seek to exclude any cut through increment $s^\theta$, using estimates through $s^{3\theta}$. By (8), the box comparison and (6), all these longer trial rays exist and have time and spatial displacements in their respective charts at most $s^{3\theta+O(\xi)}$. Their $T$ energies and reciprocals are bounded by $s^{O(\xi)}$.

### 7.1. A competitor with no initial upper bound on its length

Suppose a short ray from $p'\in S_R$ reaches $q$ with increment at most $s^\theta$ and another generating label arrives there. The second ray has also passed its crossing $p\in S_R$ since a point strictly after the first crossing is off the known side, by transversality and past saturation. At a crossing itself the known exterior gives uniqueness. On the second arc from $p$ to $q$, the cutoff $\phi$ is identically one. Indeed $\phi(q)=1$ and $\phi$ is nonincreasing on all future causal paths in this time range. In particular (2) holds along that entire arc, even if its length is initially unknown. In fact $s\le t(p)\le t\le t(q)\le s^{1+6\xi}$ on the arc by the box margins and temporality, so the ratio of endpoint times is at most $s^{O(\xi)}$.

Parametrize the competitor by $t$ and shift it to the past along $T$ for proper time
$$
 \Delta(t)=s^{2\theta}(t_q/t)^{C_0}.
$$
Here $C_0$ is a large fixed constant depending only on $K,b_0$. The shift is at most $s^{2\theta+O(\xi)}$ and stays in $X$ because labels are fixed and the tube shrinks backwards. The displaced path is future causal. For fixed shift the differential of the flow of $T$ changes a vector of unit time speed from its parallel translate by at most $C(b_0)K\Delta/t$ in $G$ norm. This follows from $\nabla_TJ=\nabla_J T$ and (2) on the displacement segment at times at least $t/2$. The original norm is bounded by $\sqrt2/b_0$. The additional term $-\Delta'T=C_0(\Delta/t)T$ absorbs this error in the future cone. At the end, the shifted point $q^-$ is timelike before $p'$. The short ray has coordinate displacements at most $s^{\theta+O(\xi)}$ in the box about $p'$, while the backwards time shift is at least $b_0 s^{2\theta}$. A straight timelike segment there gives the claim.

Consequently the displaced path from $p^-$ to $q^-$ followed by that short join to $p'$ is in $\mathcal S$. So is the displacement segment from $p^-$ to $p$. For the estimates on this pair of paths it suffices initially that $v\le R$, by optical monotonicity. Indeed throughout $\mathcal S$ at $v\le R$, on future causal vectors we have
$$
 s^{-O(\xi)}dt\le d(u+v)\le s^{O(\xi)}dt,\qquad
 |\,\cdot\,|_{G_0}\le s^{O(\xi)}d(u+v). \tag{19}
$$
Indeed write the vector as $a_4e_4+a_3e_3+Z$ with $a_i\ge0$, $|Z|^2\le4a_3a_4$. Then $d(u+v)=a_4+a_3/\Omega^2$ and (4), (6), (2) give the bounds. In particular the displacement segment changes $u+v$ by at most $s^{2\theta+O(\xi)}$, since its proper length has that bound and the lapse is comparable. This gives $v\asymp R$ on both paths by monotonicity of $u,v$ separately. Both comparison paths have the same total change in $u+v$ since $p,p'$ are on one sphere. Their $t$ lengths are therefore at most $s^{2\theta+O(\xi)}$. Restoring the displacements bounds the original competitor's elapsed $t$ by this same power. By (8) and (6) its affine increment is strictly less than $s^{3\theta}$.

We also get an intrinsic distance bound on $S_R$. Project the two comparison paths along $e_4$ to $v=R$ and then along $\Omega^2 e_3$ to $u=-w_b$. Both optical changes are at most $s^{2\theta+O(\xi)}$. For the first projection first subtract $dv(Y)e_4$ from a tangent $Y$ and then apply the $e_4$ flow differential. The subtraction costs a bounded factor in $G_0$. The flow costs at most $\exp(C R^{-1+\xi}s^{2\theta+O(\xi)})$ by (4) including the derivative of $G_0$. On $v=R$ subtract $du(Y)\Omega^2e_3$ to leave an angular tangent, at bounded cost by $du=-\mathbf g(e_4,\cdot)/(2\Omega^2)$. Its length changes under the second flow by a factor at most $\exp(C R^{-1+2\xi}s^{2\theta+O(\xi)})$ as in §3. Both factors are bounded. Thus (19) gives two projected paths on the sphere with common starting point, proving
$$
 d_{S_R}(p,p')\le s^{2\theta+O(\xi)}. \tag{20}
$$

### 7.2. Short distinct labels, focal points and the final graph

Parallel frames along the rays initially adapted to $T_0$ have comparison cost at most $s^{O(\xi)}$ with $G$ through increment $s^{3\theta}$ by (6), (2) and (8). A unit angular variation has initial value $e$ and initial derivative $\nabla_e e_3$ of size at most $C R^{-1+\xi}$ in $G_0$. By (18) the Jacobi field satisfies
$$
 |J(l)-\operatorname{PT} e|\le
 C s^{3\theta}R^{-1+\xi}+s^{6\theta-\gamma+O(\xi)} \tag{21}
$$
in parallel components. Integrate twice and absorb the same small curvature coefficient times the supremum of $|J|$. In particular the ray map is an immersion throughout this trial range, with spacelike angular part modulo the null tangent. The errors still tend to zero after the comparison factors.

For distinct labels use a shortest arc on the compact sphere, of length $a_*>0$ as in (20). Parametrize it on $[0,1]$ at constant speed. Suppose the affine increments are $l_1,l_2$. Evaluate the ray at each arc point at the interpolated increment $(1-y)l_1+yl_2$. This gives a closed curve $\Gamma$. The arc and the whole swept family are in one box about the first label. Indeed an arc of the indicated length cannot leave the sphere chart by its metric comparison in §3. The coordinate displacement estimate for the rays applies in this common box by first exit. All these paths lie in a convex coordinate subbox of side $s^{3\theta+O(\xi)}$. By (21) the coordinate length of $\Gamma$ is at most $s^{O(\xi)}d_*$ where $d_*=a_*+|l_2-l_1|$.

Choose an initial covector of unit $G_0$ norm pairing with $a_*e+(l_2-l_1)e_3$ at the starting point to at least $c d_*$, using orthogonality. Extend it to $\eta$ by parallel transport along straight coordinate segments from there. Then
$$
 |\eta|_G\le s^{O(\xi)},\qquad
 |\nabla\eta|_G\le s^{3\theta-\gamma+O(\xi)} .
$$
Indeed all subsegments have $G$ length at most $s^{3\theta+O(\xi)}$ and $\nabla T$ is bounded by $C/s$. Differentiating transport by its endpoint gives the integral of curvature times the segment velocity and the variation field by the commutator, with zero initial variation. Use (18) and the coordinate comparisons. Along the shortest sphere arc $\nabla_e e$ and $\nabla_e e_3$ have $G_0$ norm at most $C R^{-1+\xi}$ by (4) and the two null second forms. Thus the pairing changes by $o(d_*)$ along the arc. By (21) and the derivative estimate for $\eta$ it changes by $o(d_*)$ in passing to the velocity of $\Gamma$ at the corresponding parameter. Hence $\int_\Gamma\eta\ge c d_*/2$. But Stokes on the straight coordinate cone filling this loop from a point of the loop gives
$$
 \left|\int_\Gamma\eta\right|\le s^{3\theta-\gamma+O(\xi)}d_*^2=o(d_*).
$$
Its parametrized area is bounded by a constant times the squared coordinate length, with the indicated metric losses. This contradiction includes arbitrarily near distinct labels.

Finally, above the base the dependence boundary for open $B$ is the boundary of $I^+(\Sigma\setminus B)$. Every point of this boundary is reached from the closed complement by compactness of past shadows. The path must be null geodesic with no shortcut. Varying its starting point in the base forces it to start at the rim and orthogonally, on the inward branch. Suppose a ray had a last boundary point before the required increment. In a timelike flow box there the achronal boundary is a continuous graph over a disk, by the strict past and future on the central line. The local immersed null branch also projects diffeomorphically along timelike lines. All nearby boundary points must come from this local branch. Otherwise take their generating segments in the compact past slab of a slightly later point. Initial labels have a converging subsequence, and velocities and reciprocal time speeds are bounded by integrating (8) with the finite bounds on this compact slab. Continuous dependence gives a limiting generator to the point. It has the same label by the preceding exclusion and the same parameter by temporality. This contradicts avoidance of the local branch. Therefore the two graphs agree locally, contradicting the alleged last boundary point. This gives the required interval on every generator. Reinstating the initial normalization costs at most a fixed factor. This proves assertion 2.


## 8. A radiating check on smooth one-ended vacuum data

We verify that (2)–(3) can hold with genuine nonzero radiation and with $\int H$ diverging logarithmically even without adding an oscillatory gauge. This is a check of the hypotheses using small-data theory. The conclusion of completeness for small data is already known.

### 8.1. Choice of data and radiation

Choose a nonzero smooth compactly supported Euclidean transverse trace-free tensor $p$ on $\mathbb R^3$. For example with $Q=|\zeta|^2 I-\zeta\otimes\zeta$ take the constant coefficient operator with polynomial symbol
$$
 (Qv)\otimes(Qv)-\tfrac12 (v\cdot Qv)Q
$$
for a fixed unit vector $v$. It is nonzero, divergence-free and trace-free by $Q^2=|\zeta|^2Q$ and $\operatorname{tr}Q=2|\zeta|^2$. Apply to a suitable compactly supported smooth function. For small $\epsilon>0$ solve
$$
 \Delta u=-\epsilon^2 |p|^2 u^{-7}/8,\qquad u\to 1.
$$
The positive Newton integral formula is a contraction on the support for $1\le u\le 2$ and gives a smooth positive global solution by elliptic regularity, $u=1+c/r+O_\infty(r^{-2})$, $c>0$ of order $\epsilon^2$. Here $r$ in §8 is Euclidean radius. Put $g=u^4 I$, $k=\epsilon u^{-2}p$. The scalar conformal curvature formula gives $R_g=|k|_g^2$, and the trace and divergence vanish by the trace-free conformal transformation. These are smooth complete data satisfying (1).

Apply [Lindblad–Rodnianski, arXiv:math/0411109v2, Theorem 1.1](https://arxiv.org/abs/math/0411109v2) with zero scalar field and [Lindblad, arXiv:1606.01591v4, Propositions 2–4, 11 and 12](https://arxiv.org/abs/1606.01591v4). We use the mass parameter $M$ of their metric expansion, here $M=4c$ by $u^4=1+4c/r+O(r^{-2})$ and Lindblad (1.3). Proposition 11 explicitly uses the coefficient $M$ of (1.3). The weighted initial norms after subtracting the mass term are small to every fixed required order for a fixed decay exponent strictly between zero and one. Indeed the remainders and their derivatives are $O(\epsilon^2 r^{-2-j})$ at infinity, and the second form is compactly supported. Choose the finite differentiability index large, for instance $N\ge16$, and then $\epsilon$ sufficiently small, enlarging the smallness parameter by a fixed factor if needed for the mass condition. The global future solution in wave coordinates $(\tau,x)$ is the full future in the maximal development. The wave times are Cauchy by the uniform cone comparison. Any additional future point in a larger Cauchy development would be reached by a timelike normal from the initial surface by maximization. This is precluded by future timelike geodesic completeness of the solution.

Write $\mathbf g=\eta+h$ with $\eta$ Minkowski. Use $\omega=x/r$, $L=\partial_\tau+\partial_r$ in this section only. By Propositions 4 and 11 of Lindblad and (1.29) there, the angular radiation profile $H_{AB}^{\infty}(q^*,\omega)$ has
$$
 \frac12\int_\mathbb R\int_{S^2}
 \frac12|\partial_{q^*} H_{AB}^{\infty}|^2\,\frac{d\omega}{4\pi}\,dq^*
 =M>0.
$$
Here $A,B$ are unit tangents in the Euclidean sphere frame, the trace of the radiation profile is constant, and $q^*=r^*-\tau$, $r^*=r+M\log r$ near the wave front. In particular one can fix $(q^*,\omega)$ with nonzero angular radiation derivative. Along the curve with these parameters $r^*\partial_\tau h_{AB}$ tends to the negative of that derivative.

### 8.2. Removing a logarithm from the time foliation

The wave coordinate time itself need not give (2) directly. We check the change of time explicitly. For a fixed small $\nu>0$, say $\nu=1/20$, decrease $\epsilon$ so that all weak decay exponents and the energy growth exponent used below are at most $\nu$. We use the following consequences of the cited estimates on $r\asymp\tau\gg1$:
$$
 \begin{split}
 |Z^I h|&\le C \tau^{-1+\nu}\quad(|I|\le2),\\
 |D_i h|&\le C\tau^{-2+\nu},\quad
 |D_iD_j h|\le C\tau^{-3+\nu},\qquad
 D_i=\partial_i+\omega_i\partial_\tau,\\
 |\partial h_{TU}|&\le C/\tau \quad(T=L,A,B,\quad U=L,\underline L,A,B).
 \end{split} \tag{22}
$$
In the last line $\underline L=\partial_\tau-\partial_r$. In the first line use translations, rotations, boosts and scaling as in the wave coordinate estimates. The middle line follows by expressing $D_i$ as a combination of the outgoing direction and angular derivatives, using $L=(\tau\partial_\tau+r\partial_r+\omega^i(x_i\partial_\tau+\tau\partial_i))/(\tau+r)$ and rotations divided by $r$. Differentiating a coefficient costs one extra power on this region. For the last line use the translation case of Proposition 2 (1.22), which explicitly allows the second slot $U=\underline L$, the change from $r^*$ to $r$ with bounded derivatives, and the mass term. Changing angular frame costs only $O(|h|/r)$. Outside a fixed neighborhood of the wave front, $|r-\tau|\ge c_0(\tau+r)$, one has $|\partial h|\le C(1+\tau+r)^{-2+\nu}$, by (2.1) of Lindblad. All estimates involving fixed angular frames are local on a finite cover.

For $\tau$ large and $r/\tau$ near one consider
$$
 f(\tau,x)=-\tfrac12\int_{r/2}^\tau h_{00}(s,x)\,ds .
$$
Multiply by a smooth cutoff in $r/\tau$ supported in $(3/4,5/4)$ and one on $[7/8,9/8]$, and by a smooth late-time cutoff that vanishes on an initial strip and is one at sufficiently late times. Continue to call the result $f$. On the late region where the spatial cutoff is one,
$$
 \begin{split}
 |f|&\le C\tau^\nu,\qquad |\partial f|\le C\tau^{-1+\nu},\\
 \partial_\mu\partial_\lambda f
 &=-\tfrac12 l_\mu l_\lambda\partial_\tau h_{00}
       +O(\tau^{-2+\nu}),\qquad l=(1,-\omega).
 \end{split} \tag{23}
$$
Indeed at fixed $x$ write $\partial_i=D_i-\omega_i\partial_s$ under the integral. For two spatial derivatives use
$$
 \partial_i\partial_j h_{00}
 =D_iD_j h_{00} -\omega_i\partial_s D_j h_{00}
 -\omega_j\partial_s D_i h_{00}-(\partial_i\omega_j)\partial_s h_{00}
 +\omega_i\omega_j\partial_s^2 h_{00}.
$$
The first term integrates to $O(\tau^{-2+\nu})$ and the next three are endpoint differences of that size. The first spatial derivative of $f$ includes $+\omega_i h_{00}(r/2,x)/4$. The next derivative of this term gives $(\partial_j\omega_i)h_{00}/4+\omega_i(\partial_j+\omega_j\partial_s/2)h_{00}/4$ there. Differentiation of the remaining integral has another boundary term $\omega_j\partial_i h_{00}(r/2,x)/4$. All have the required decay by the away-from-front estimate and (22). The mixed and pure time derivatives follow directly. On the late transition region the second derivatives are $O(\tau^{-2+\nu})$ by the cutoff derivatives and the same calculation.

In this frame the component not covered by the last line of (22) is the double incoming one. Equivalently for each derivative index $\beta$,
$$
 \partial_\beta h_{\mu\lambda}
   =l_\beta l_\mu l_\lambda\partial_\tau h_{00}+O(\tau^{-1})
$$
near the front. To see it subtract $(\partial_\beta h_{00})l\otimes l$, whose tangential slots vanish, to cancel the time-time component of the difference. Together those slots and the time-time component determine a symmetric tensor. Use (22) and $\partial_\beta h_{00}=l_\beta\partial_\tau h_{00}+O(\tau^{-2+\nu})$. Hence
$$
 \Gamma^0_{\mu\lambda}
 =-\tfrac12 l_\mu l_\lambda\partial_\tau h_{00}+O(\tau^{-1}).
$$
By (23) the time $t=\tau+f$ satisfies $|\nabla^2 t|\le C/(1+\tau)$ everywhere, with the norms here in Cartesian components. Products of $|\partial f|$ or $|h|$ with $|\partial h|$ cost $O(\tau^{-2+2\nu})$. Taking the cutoff sufficiently late makes the new gradient uniformly timelike, with comparable lapse. The new levels are Cauchy since $t=\tau+O((1+\tau)^\nu)$ and $t$ agrees with the original time initially. Consequently $T=-n\nabla t$ satisfies (2) on the whole region, since normalization of the gradient costs a constant times its covariant Hessian.

In fact on the selected radiation ray the two angular slots of $\nabla^2 t$ equal $-\partial_\tau h_{AB}/2+O(\tau^{-2+2\nu})$. The angular terms with spatial derivatives of $h_{0i}$ in $\Gamma^0$ are tangential derivatives, estimated by the middle line of (22). Projecting the angular frame to the new time slice and normalizing changes the leading estimate by $o(\tau^{-1})$. The initial labels of these points have radius comparable to $\tau$, since the normal coordinate speed in wave labels is $O((1+\tau)^{-1+\nu})$, by the bounds on $h$ and $df$. The continuous function $t$ on the radiation ray tends to infinity and hence meets every sufficiently late time. Thus $\liminf t H(t)>0$ for every one of the sublinear tubes of (2). The finite-integral criterion would miss this example on this foliation.

### 8.3. Curvature on the changed slices

The energy bound (1.12) of Lindblad–Rodnianski and the translation commutators bound the $L^2(dx)$ norms of $\partial^i h$, $1\le i\le 5$, by $C(1+\tau)^\nu$, including time derivatives. The explicit cut-off mass tail has the same bounds by differentiation. On the graphs $\tau=\tau(t,x)$ with $|\tau-t|\le C(1+t)^\nu$ use the one-dimensional inequality bounding the squared value by a constant times the integral of the squared function and its squared time derivative on a unit interval about that value of $\tau$. Integrate in $x$ and enlarge to the whole common time strip of width $C(1+t)^\nu+2$. This gives $L^2$ bounds $C(1+t)^{3\nu/2}$ on the graphs through order four. The volume and observer metric there are comparable to Euclidean ones. The lower derivatives in products in $\nabla^2 W$ have uniform sup bounds by the cited pointwise estimates, so (3) follows for $m=2$ even on the entire slice.

If one wants arbitrarily large $\liminf tH$ as a test of the absence of a threshold, one can add to $t$ the time correction $A_0 r^{-1}\chi(r-\tau)$ with a fixed smooth compactly supported function having nonzero second derivative at zero, turning it on sufficiently late depending on the fixed $A_0>0$. The first derivatives tend to zero, the Hessian is $O_{A_0}(\tau^{-1})$, and on $r=\tau$ its radial-radial component has leading term $A_0\chi''(0)/r$. Projection to the changed slice costs $o_{A_0}(\tau^{-1})$ there. The preceding curvature argument is unchanged. This additional enlargement is a slicing effect. The nonzero radiation in §8.1 is a separate geometric fact, and this construction makes no claim of producing arbitrarily large physical news in a fixed asymptotic frame.

## 9. Scope

[Li–Zhu, arXiv:1406.0048, Theorems 1 and 2](https://arxiv.org/abs/1406.0048) give a local extension in retarded time from a complete characteristic cone with suitable decay. This is distinct from the growth of the transverse intervals and the global cut assertion above. The argument here also differs from finite-time breakdown criteria. It uses no curvature input for assertion 1 and just the one order in (3) for assertion 2. The analytical obstacle for passing from transverse existence to boundary generation is real even in flat geometry for general fronts, where an inward congruence can develop a cut while all its rays continue indefinitely.

Nonflat trapped examples for (1)–(3) are separately given by the one-ended caps of ExteriorAffine.md §6. Use any $1/2<\alpha<1$ there and the static slicing on the retained end. Section 8 here gives actual radiating examples on the same topology. These are two checks, with no claim that one of these two particular constructions supplies both features at once. In general (2) and (3) remain hypotheses about the evolution. No density of their validity, or mechanism forcing a trapped surface from their failure, has been proved.
