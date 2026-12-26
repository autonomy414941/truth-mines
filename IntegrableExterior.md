# An exterior integral criterion for the full incoming affine test in vacuum

Research theorem with a paper proof. This gives a separate proof of the finite-integral alternative of DoubleNullEnd.md **with the inverse-time pointwise hypothesis removed**. The incoming surfaces in this proof are allowed to be nonround. It does not address genericity by itself.

## Statement

Consider the maximal globally hyperbolic development of smooth complete vacuum data on $\mathbb R^3$. Suppose in Cartesian coordinates on the end
$$
 g-I=O_8(|x|^{-\lambda}),\qquad k=O_7(|x|^{-1-\lambda}),\qquad \lambda>1/2. \tag{1}
$$
Each indicated spatial derivative gains a power of inverse radius. On the future of the initial slice take a smooth Cauchy temporal foliation $0\le t<\infty$, starting on that slice. Use normal transport of the initial labels, so
$$
 \mathbf g=-n^2dt^2+g,\qquad T=n^{-1}\partial_t,\qquad k=-\partial_t g/(2n).
$$
Assume ordinary decay on compact time strips, for instance (1) with orders $5,4$ and $n-1=O_5(|x|^{-\lambda})$, with strip-dependent constants. The decay exponent can be reduced, retaining $\lambda>1/2$.

Let $a:[0,\infty)\to(0,\infty)$ be continuous, nondecreasing, and $a(t)=o(t)$ at infinity. Only on $X_t=\{|x|\ge a(t)\}$ use
$$
 G=\mathbf g+2T^\flat\otimes T^\flat,\qquad
 H(t)=\sup_{X_t}|\nabla T|_G
     =\sup_{X_t}(|k|_g^2+|\mathcal D\log n|_g^2)^{1/2}.
$$
Here $\nabla$ is spacetime covariant differentiation and $\mathcal D$ is spatial.

**Theorem.** Assume
$$
 0<b_0\le n\le b_0^{-1}\quad\text{on }X_t,\qquad
 \int_0^\infty H(t)\,dt<\infty . \tag{2}
$$
Then the original development has complete future null infinity in the sense of [Christodoulou, *On the global initial value problem and the issue of singularities*, A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf). One sufficiently large fixed initial coordinate ball $B_0$ has a complete future outgoing boundary $C_0$. For each $A>0$ there is a relatively compact smooth domain $B$ containing $B_0$. Every generator of the positive-time boundary of dependence of $B$ intersects $C_0$ and continues on that boundary for at least $A$ further affine length with the initial normalization $T-N_{\partial B}$.

There is no bound on time peaks of $H$, curvature growth, or the flux entering $X$ from the interior. For example, the one-ended complete vacuum caps of ExteriorAffine.md §6 have future trapped spheres, with the static exterior slicing satisfying (2) for $a(t)=a_0(1+t)^{3/4}$. Thus the conclusion is compatible with future null geodesic incompleteness. For this kind of foliation (2) excludes any nonintegrable lower profile, in particular $H(t)\ge c/t$ at all sufficiently large times as occurs with the nonzero radiation and time choice in WaveZone.md §8. We do not infer the absence of news from (2) independently of the foliation. The theorem supplies no claim that a foliation with this property exists for a residual set of initial data.

**Proof strategy.** We use the following three facts.

1. On a fixed-width enlargement of the initial exterior cone with causal outflow, the twice commuted curvature energy grows slower than any positive power of time. A transported spacetime curl test and spatial interpolation on earlier balls are needed at the time-integrable endpoint.
2. There are long time intervals with small curvature throughout that region. No uniform decay rate at all late times is needed. The initial larger sphere will be obtained by shooting **backwards** from a simultaneous cut on an auxiliary cone chosen a growing distance before $C_0$.
3. For the backward portion a small integrated tidal bound follows from exterior stability applied with a moving initial radius, with a logarithmic angular interpolation. For the forward portion both the small curvature interval and the fact that all labels start simultaneously matter. A long second arrival from the interior and an arbitrarily close second label must both be excluded.

Constants in the proof may depend on the solution, the chart and the fixed width. The notation $R^{o(1)}$ in upper bounds means at most $C_\nu R^\nu$ for every fixed $\nu>0$, for all sufficiently large $R$. We take $A$ fixed before sending $R$ to infinity.

## 1. Geometric domain of the estimates

In $X$ there are uniform bounds on the spatial metric and its inverse in transported coordinates. Indeed at fixed $x$ integrate $\partial_tg=-2nk$ back to the initial slice, staying in $X$. Hence $G$ is comparable to the Euclidean coordinate metric, causal coordinate speeds are bounded and there is $c>0$ such that slopes $|dx/dt|\le 10c$ are timelike in $X$. Compact-strip bounds cover the early history. For every causal geodesic of velocity $K$ in $X$,
$$
 \left|\frac d{dt}\log(-\mathbf g(T,K))\right|\le C nH. \tag{3}
$$
This follows by differentiating and using $|K|_G\le\sqrt2(-\mathbf g(T,K))$. Normal transport covers full finite strips because the time levels are Cauchy.

### 1.1. The reference exterior

Use [Shen, *Exterior stability of Minkowski spacetime with borderline decay*, arXiv:2405.00735v2, Theorem 3.3](https://arxiv.org/abs/2405.00735v2). We specify the conventions and the domain-of-dependence issues. Foliating the initial end by coordinate spheres, take $w$ their area radius. Then $w/|x|=1+O(|x|^{-\lambda})$, and $dw/d|x|$ and $N(w)$ have the same asymptotic, with $N$ the initial outward unit normal. Use Shen's optical functions $u,v$ initially $-w,w$ and put
$$
 L=-\nabla u,\quad \underline L=-\nabla v,\quad
 \mathbf g(L,\underline L)=-1/(2\Omega^2),\quad
 e_3=2\underline L,\quad e_4=2\Omega^2 L,\quad T_0=e_4+e_3/4 .
$$
The gradients are affine with initial values $N(w)(T+N)$ and $N(w)(T-N)$. We have $e_4(v)=1$, $e_3(u)=\Omega^{-2}$, $\mathbf g(e_3,e_4)=-2$, and $T_0$ is unit future timelike. Let $G_0$ denote its observer metric. The null spheres $S(u,v)$ have area radius $r$.

In the exterior with $v\ge |u|\ge w_0$, $u<0$, the hypotheses of Shen hold for all sufficiently large $w_0$, with initial size at most $C w_0^{-\lambda}$. To check this, measure lengths initially in units of $w_0$ and apply Definition 1.2 with indices $(1,3)$. On any initial annulus of radius $l\ge w_0$ rescale further to unit annular size. The rescaled fields are $O(l^{-\lambda})$ close in $C^8\times C^7$ to standard flat data and $w/l$ is equally close to the radial function. In Gaussian proper time the equations $\partial_tg=-2k$ and $\partial_t k=\mathrm{Ric}+(\operatorname{tr}k)k-2k^2$ determine spacetime jets there. Each eikonal equation determines the first time derivative by the positive spatial norm, bounded away from zero in this rescaling, and then the higher jets by differentiation. The differentiated area radius follows by differentiating the integral of the area form on the transverse sections. Thus the connection errors with up to three scaled derivatives and curvature with up to two in §3.1.4 have normalized size $O(l^{-\lambda})$, as in the flat annulus all errors vanish. These require at most five derivatives including the optical jets. The sphere norms in Definition 2.10 are normalized, and initially $2r=v-u$. This proves the assertion for the supremum in (3.3) there. More explicitly, §3.1.4 takes only $r$ times the normalized connection norms and $r^2$ times the normalized extreme curvature norms, with each differentiation weighted by $r$. The last term $|1-(v-u)/(2r)|$ vanishes initially. There is no additional radial integration in this initial size. The auxiliary losses in the evolution may be taken with $0<\delta_0\ll\delta\ll\lambda-1/2$.

We use Shen Theorem 3.3 as stated, with general second form. The introductory sentence on p. 2 calls $k$ traceless, but both constraints there include $\mathrm{tr}\,k$, Definition 1.1 separately imposes zero trace for a **maximal** initial slice, and neither Theorem 1.6 nor Theorem 3.3 includes that condition. The proof of Theorem 3.3 in §3.4 starts the double-null bootstrap with the local Cauchy solution and the specified initial norms, then uses Theorems 3.4 and 3.5 for that double-null system. Its connection and curvature equations in Propositions 2.12–2.13 are spacetime vacuum identities. No maximal lapse equation or maximal-slicing estimate occurs there. In particular the initial jet verification above does not set the trace to zero. This application is to that precise double-null theorem, not to a maximal-gauge stability result.

The resulting optical domain lies inside the original maximal development. We recall the underlying uniqueness argument. For an open initial subset $U$, let $D(U)$ be its open Cauchy development inside the full development, and $N_U$ its own maximal globally hyperbolic development. By Choquet-Bruhat–Geroch, $D(U)$ embeds into $N_U$ fixing $U$. Its image is past saturated down to the base for future points by the Cauchy property, with the reverse assertion in the past. In fact the embedding is onto. Glue along it. If a common sequence had two nonseparated limits outside the overlap, a future limit in $N_U$ would put the initial footprints of this sequence in a fixed compact subset of $U$, by taking the past of a slightly later point on the Cauchy surface's future side. Every initial point strictly timelike before the full-development limit is in this compact set. Its closure contains the whole causal footprint, by moving a null initial endpoint slightly along the spacelike base. Hence the full-development limit is in $D(U)$, a contradiction. Signs of noninitial limits agree by persistence of strict timelike relations to the base, and paired initial limits agree by the initial embedding. Reverse time for past limits. In this Hausdorff gluing the original full initial surface is Cauchy, by past saturation above it and future saturation below it. Maximality and uniqueness of the embedding fixing the base now give the assertion. Apply this argument to the initial exterior with a margin. The portion of Shen's development used here has all its past down to the base in that exterior, so the same saturation applies. The optical functions for nested exteriors agree by uniqueness along the initial null geodesics.

For $w_b>w_0$ the closed side $\mathcal S=\{u\le-w_b\}$ above the initial surface is past saturated by optical monotonicity. Its sheet $C_0=\{u=-w_b\}$ has complete outgoing generators. Finite optical triangles with their initial edges are compact in the larger exterior, and escaping $v$ is impossible at a convergent sequence since the initial feet $w=v$ along $\underline L$ would escape from a compact initial shadow. Thus this is also a closed side in the full development. Each generator reaches every positive Cauchy level, giving embedded spherical sections. The unbounded side agrees with $\mathcal S$ on each level since the sheet on a compact strip is compact and normal lines sufficiently far out stay on that side. Extend the generator velocity of unit time speed to a causal field by extending the unit spatial direction in a collar and interpolating with the normal elsewhere. Its trajectories preserve sides by uniqueness and reach the initial slice backward. Together with strict optical monotonicity on timelike curves and past containment, this identifies $C_0$ with the future boundary from the initial ball $B_0$ bounded by $w=w_b$.


Take $w_b$ large enough that the **whole** reference side is in $X$. Indeed, until a first contact, (3) on $L,\underline L$ gives uniform upper and lower energies independent of the starting $w_b$. Along the normal line back from a contact, $du/dt=n(-\mathbf g(T,L))\ge c_1>0$. Thus $w(x)\ge w_b+c_1t$. This is incompatible with $|x|=a(t)$ upon increasing $w_b$ once, since $a(t)=o(t)$. The first contact argument uses compactness of the separating sheet on each bounded time strip. We have proved throughout $\mathcal S$
$$
 |x|\ge c_2(w_b+t),\qquad
 c_3\le du/dt,\ dv/dt\le C_3\quad\text{on normal lines}. \tag{4}
$$

The frame estimates needed initially are, for an arbitrarily small fixed $\xi>0$,
$$
 r\asymp v,\quad (2\Omega)^{\pm2}\le C(v/|u|)^\xi,\quad
 |\nabla e_3|_{G_0}+|\nabla e_4|_{G_0}\le C v^{-1}(v/|u|)^\xi . \tag{5}
$$
They follow from Shen (2.13)–(2.14), §3.1.3, (4.2)–(4.3), Lemma 4.2 and Proposition 4.11. The connection errors have normalized fourth-power bounds with one scaled angular derivative. The main angular forms for $e_4,e_3$ are $(2r)^{-1}\gamma$ and $-2r^{-1}\gamma$ with $\gamma$ the sphere metric. Choose the small losses $\delta_0\ll\delta$ there and then initial size sufficiently small. The derivative $\nabla_{e_3}T_0$ uses only errors. Since the $e_3$ parameter has differential $\Omega^2 du$, its integral in $G_0$ on each incoming ray costs at most
$$
 C\int_{-v}^{-w_b}v^{-1}(v/|u|)^{2\xi}\,du\le C.
$$
Along that ray the logarithmic derivative of $-\mathbf g(T,T_0)$ costs this term plus $C nH\,dt$, by observer comparison and $|e_3|_G=\sqrt2 n\,dt/d\ell_3$ in the $e_3$ parameter. This gives bounded boost, and then bounded $\Omega^{\pm1}$ by (3) on $L$ and $e_4=2\Omega^2 L$. In particular on future causal vectors in $\mathcal S$,
$$
 dt\asymp d(u+v),\qquad |V|_{G_0}\le C\,dt(V). \tag{6}
$$
This uses the nonnegative $e_3,e_4$ components and the causal bound on the angular part. On every region $v\asymp R$, $|u|\ge R^{1/100}$, $T-T_0=o(1)$ in $G_0$ as $R\to\infty$. In fact one can start Shen's estimates at $w_0=R^{1/100}/2$, with size tending to zero, in the integral of $\nabla_{e_3}T_0$. The integral of $|\nabla T|$ on the incoming ray also tends to zero, by (2) on a late tail and compact-strip decay on the early segment whose initial feet have $w=v$. The initial difference tends to zero. This gives the small comparison by parallel transport, or by the relative rapidity inequality.

### 1.2. An outflow region of fixed thickness

Given a large fixed $L_0$, take a sufficiently late $s$ and solve
$$
 L(s)=L_0,\qquad -L'(t)=C_2\int_{t-C_1 L(t)}^t H(y)\,dy,\qquad t\ge s,
$$
where $C_1>3/b_0$ and then $C_2$ is sufficiently large. The suprema are continuous by compact-strip decay. Then $L_0/2\le L\le L_0$. Indeed the total decrease while $L>0$ is at most $C_2 C_1 L_0\int_{s-C_1 L_0}^\infty H$ by Fubini.

Use the crossing time $c(x)$ of the normal line with the reference sheet. Near it, to its inside, put
$$
 h(t,x)=\int_{c(x)}^t n(y,x)\,dy,\qquad z=h/L(t).
$$
Use this expression for $c(x)>t/2$. The crossing persists locally and is unique by transversality and past containment. The intervening line is in $X$ by (4) and sublinearity of $a$, so all bands used below end well before the seam $c=t/2$. Limits of crossings on compact strips are crossings by compactness. At the sheet $|\mathcal D h|=1$ by nullity. Evolving at fixed $x$ uses $\partial_t\partial_x h=\partial_x n$ and $\partial_t g=-2nk$. For $0\le h\le2L$ it follows that
$$
 \big||\mathcal D h|-1\big|\le C\int_{t-C_1L(t)}^t H,\quad
 |dh|_G\le C,\qquad
 \partial_t z\ge n|\mathcal D z|\quad (1/2\le z\le2).
$$
The constants in the first two bounds are independent of $L_0$ by taking $s$ late. The last inequality follows by the choice of $C_2$. Use the **unweighted** region $D$ consisting of $\mathcal S$ and $0\le z\le1$, $t\ge s$. It lies in $X$, has past containment down to $s$ and has nonnegative outward flux for every future causal current. Its spatial boundary is regular by the spatial gradient bound. Every previous narrow coordinate cone of slopes $\le 5c$ from a point of $D$ is in $D$ back to time $s$. For this one can continue the straight paths up to the first possible exit, using (4) and the fixed-width margin from the tube. All estimates below include points on the lateral boundary.

## 2. A curvature estimate using the time integral only

Write $W=\mathbf{Rm}$ and $F_j=|\nabla^j W|_G$. Let $w_j$ be the square root of the Maxwell flux of $\nabla^j W$ on $D_t$, uniformly equivalent to $\|F_j(t)\|_2$. Use $G^{-1}$ in all spectator slots and $T$ as multiplier on the first curvature pair. We use slice measure or coordinate measure interchangeably in norm inequalities. The energy inequalities needed are
$$
 w_0'\le C H w_0,\qquad
 w_2'\le C H w_2+C\|F_0 F_1\|_2 . \tag{7}
$$
Indeed the two-form stress $S_{ab}=F_{ac}F_b{}^c-\mathbf g_{ab}F_{cd}F^{cd}/4$ has causal current $-S^a{}_bT^b$, also after polarization and summation with the observer metric in other slots. The divergence pairs the field with its curl and divergence, both zero for $W$ by vacuum Bianchi, bounded by $C F_0 F_1$ on commuting twice. The other terms differentiate observer slots at cost $C H F_j^2$. Integrate using outflow and bounded lapse and regularize the square root at zero. Exhaustion in space is justified by the compact-strip decay, Gauss, Codazzi and Bianchi, which also express the temporal curvature derivatives in terms of spatial derivatives and lower orders. In particular $w_0$ is bounded.

Here are the main estimates, for $t\ge s+10$, $0<r'\le1$, with $m_l(t)=\int_{t-l}^t H$ and $M(t)=1+\sup_{s\le y\le t}w_2(y)$:
$$
 \begin{split}
 F_0+r' F_1 &\le C\,m_{4r'}(t)/(r')^2+C(r')^2 P_{r'}[F_2](t,x),\\
 F_0(t,x)&\le C\,m_{4r'}(t)/(r')^2+C(r')^{1/2}M(t). \tag{8}
 \end{split}
$$
The nonnegative expressions $P_l$ satisfy
$$
 \|P_l[F_2](t,\cdot)\|_{L^2(D_t)}\le C M(t).
$$
We give details because pointwise spatial Sobolev with the observer $T$ at an arbitrary terminal time can cost $H(t)$, which is not bounded in (2).


### 2.1. A local transported test

For local estimates write $l$ for the scale. Set
$$
 \mathcal B_l f(t,x)=\frac1l\int_{t-l}^t\fint_{B(x,cl)} f(y,x')\,dx'\,dy.
$$
Use zero extension on spatial slices. In actual averages below we restrict to points in the past cone, using a smaller ball or a time-dependent radius as indicated. We only enlarge to whole averaging cylinders for upper bounds. Each positive average used, including $\mathcal B_l$, has operator bound at most a fixed constant for the norm $\sup_y\|f(y)\|_2$, by Minkowski and translation. Averages of spatial root mean squares have the same bound by Fubini.

For $t-l\ge s$, choose a slice $b\in[t-3l/4,t-l/2]$ with $H(b)\le C m_l/l$ and with the spatial average of $F_1(b)$ on $B(x,cl)$ bounded by $C\mathcal B_l F_1(t,x)$ with the cylinder restricted to $y\le t-l/2$. The ball lies strictly inside the past cone. Take a nonnegative spatial cutoff $\chi$ supported there, equal to one on the half ball, $|d\chi|\le C/l$. Put
$$
 A_{abc}=W_{abcd}T^d,\qquad
 Q_b=\frac{A^{\sharp_G}}{(|A|_G^2+\mu^2)^{1/2}},\qquad
 \mu=m_l/l^2+\epsilon,\qquad \epsilon>0 .
$$
Algebraically $|A|_G\asymp F_0$, since the purely spatial part is a three-dimensional curvature tensor determined by its Ricci contraction, fixed by the time components in vacuum. Also $A$ is the skew covariant curl of $\nabla T^\flat$ up to sign. At $b$ we have $A:Q_b\ge c_4 F_0-\mu$, $|Q_b|\le1$ and the spatial covariant derivative is bounded by $C(H(b)+F_1(b)/\mu)$.

Transport $Q_b$ parallel backwards on normal lines over $b-l/8\le y\le b$. Its observer norm stays bounded. In this interval
$$
 |\nabla Q|(y,x')\le C\left(H(b)+F_1(b,x')/\mu+\int_y^b F_0(z,x')\,dz\right).
$$
Indeed $\nabla_T Q=0$ and commuting gives $\nabla_T\nabla Q=W*Q-(\nabla T)*\nabla Q$ with the indicated tensor contractions. There is no derivative of the lapse normalization in this equation. At fixed $x'$,
$$
 F_0(y)\le C\left[F_0(b)+\int_y^b F_1\right],\qquad
 |(A:Q)(y)-(A:Q)(b)|\le C\int_y^b(F_1+H F_0).
$$
All observer comparisons use $\int H$ only.

Take a nonnegative time bump $\theta$ in $(b-l/8,b)$ of integral $l$ with size and derivative bounded by $C,C/l$. Write $I=\int\chi F_0(b)\,dx'$ and $D_1=\mathcal B_l F_1$ with the same restriction. The last estimates, bounded volume densities and positivity of the main term imply
$$
 \int\theta\chi A:Q\,dV_{\mathbf g}
 \ge c_5 l I-C l(\mu l^3+l^4 D_1+m_l I).
$$
Conversely integrate the curl by parts against $\theta\chi Q$. The absolute value is at most
$$
 C m_l\left[l^2+H(b)l^3+l^3D_1/\mu+l(I+l^4D_1)\right].
$$
The last term keeps the cutoff along each normal line, and $m_l/\mu\le l^2$. Take $s$ sufficiently late for absorption, divide by $l^4$ and send $\epsilon\downarrow0$. This proves $I/l^3\le C(m_l/l^2+l D_1)$.

Along a straight path of slope at most $5c$,
$$
 |dF_j/dt|\le C_j(F_{j+1}+H F_j). \tag{9}
$$
Average this bound from $(t,x)$ backwards over slopes in a ball of fixed radius $\le c/2$, so the endpoints at $b$ use $I$. This yields
$$
 F_0(t,x)\le C m_l/l^2+C l\,\mathcal P_l F_1(t,x), \tag{10}
$$
where $\mathcal P_l$ is a sum of the cylinder average above, restricted to the cone, and
$$
 \frac1l\int_0^l\fint_{B(x,c'v)} f(t-v,x')\,dx'\,dv,\qquad 0<c'\le c/2 .
$$
In the cylinder term one can restrict to $y\le t-l/2$ since this was the only part needed in choosing $b$ and doing the transport. Hence $\mathcal P_l$ uses only past points in $D$ and has the stated uniform operator bound. We have used the actual $m_l$ throughout.

### 2.2. Interior interpolation on past slices

We prove a refinement for $F_1$. In the middle time interval $[t-3l/4,t-l/2]$ use all $b$ with $H(b)\le C m_l/l$, a set of measure $\ge c_6 l$. On $B=B(x,cl)$ at such $b$ write $[f]_{p,B}$ for the normalized $L^p(dx)$ norm. For every small fixed $\theta>0$,
$$
 [F_1]_{2,B/2}\le \theta[F_1]_{2,B}
       +C_\theta\left(l [F_2]_{2,B}+l^{-1}[F_0]_{1,B}\right). \tag{11}
$$
Here and below the constants may absorb fixed factors of $c$. Bianchi bounds $F_1$ by the spatial part of $\nabla W$ as a spacetime tensor, since derivatives in the time index are determined by spatial derivatives using curl and divergence. Integrate its square against a spatial cutoff squared, one on $B/2$ and supported in $B$. Differentiating the spatial projection or observer metric costs $C H(b)$, and the tangential integration by parts of the spacetime derivative also costs at most $C|k|$. Cauchy-Schwarz and absorption give
$$
 [F_1]_{2,B/2}\le C(l[F_2]_{2,B}+l^{-1}[F_0]_{2,B}).
$$
On the full ball the scalar interpolation
$$
 [F_0]_{2,B}\le \epsilon l [F_1]_{2,B}+C_\epsilon [F_0]_{1,B}
$$
follows from scaled Euclidean ball Sobolev, $|d_x F_0|\le C(F_1+H(b)F_0)$, and interpolation of 2 between 1 and 6, absorbing a small multiple of the left side. Norms can always be regularized at zero. This proves (11) without estimates for spatial coordinate Christoffel symbols.

Average (11) on the good times. For the last average on the right apply (10) at scale $\delta l$, with $\delta<1/8$ fixed and small. All the preceding points are within the past domain of $(t,x)$. This gives
$$
 \operatorname{avg}_{b\ {\rm good}}[F_0(b)]_{1,B}
 \le C_\delta m_l/l^2+C\delta l\,\mathcal A_{l,\delta}F_1.
$$
The operator on the right is composed of the preceding averages and $\mathcal P_{\delta l}$. Its bound is **uniform in $\delta$**, as each average has that property. Before defining any iterated operator, majorize an average on the good subset of times by $c_6^{-1}$ times the whole average on $[t-3l/4,t-l/2]$ for nonnegative inputs. Also remove domain restrictions on the averaging kernels after extending input functions by zero. This gives fixed spatially translation-invariant majorants, including for the straight paths whose endpoints translate with $x$. At each time and offset of the preceding time variable, spatial translations preserve $L^2_x$ and averaging the squared translates followed by a square root preserves its bound by Fubini. Ordinary averages use Minkowski. Both operations also preserve the supremum bound. The factors from the time majorant are fixed before $\theta,\delta$ are chosen.

By (9) for $j=1$ averaged over the good endpoints in $B/2$ and straight paths to them, we deduce
$$
 F_1(t,x)\le C_* m_l/l^3+l\,\mathcal E_l F_2
                +\mathcal A_l F_1 . \tag{12}
$$
The error operators can be taken to be positive, sublinear and monotone, formed from spatial root mean squares, time averages and straight-path averages. They use only the past cone up to lag $l$. Their bounds on $\sup_y\|\cdot\|_2$ are $C_*$ for $\mathcal E_l$ and at most $1/32$ for $\mathcal A_l$. Indeed first choose $\theta$ and then $\delta$ sufficiently small, since the last coefficient costs $C\theta+C_\theta\delta$. They have the same bounds, after adjusting the choices, on bounded functions in supremum norm, by exactly the same averaging properties.

Iterate the last term of (12) at scales $l/2,l/4,\ldots$ on its input points. Their total lag is at most $2l$ including the first step. Each mass term costs at most $C_* 2^{3j}m_{2l}/l^3$ before the $32^{-j}$ factors. The $F_2$ terms after composition have summable operator norms with their common factor $l$ removed. The residual tends to zero in supremum norm on each fixed compact time strip by smoothness and decay. We obtain
$$
 F_1(t,x)\le C m_{2l}/l^3 + l\,\mathcal Q_l F_2(t,x),
 \qquad \|\mathcal Q_l F_2(t)\|_2\le C M(t). \tag{13}
$$
For this formula require $t\ge s+2l$. Substituting in (10) proves the first inequality of (8) with the asserted operator bound.

To prove the second inequality of (8), apply (9) twice along the straight paths to lag $l$. Bound $F_1$ at an intermediate lag by its value at $l$ and the integral of $F_2$ between the two, then average in slopes. This gives a bound by a constant times
$$
 \fint_{B(x,c'l)} (F_0+l F_1)(t-l,x')\,dx'
 +\int_0^l v\fint_{B(x,c'v)} F_2(t-v,x')\,dx'\,dv .
$$
For the first term use the first estimate of (8) at the same scale, noting its actual lag there was at most $3l$. The average of the operator term costs $C l^{2-3/2}M(t)$. The second term costs $C M(t)\int_0^l v^{-1/2}dv$. This proves (8).


### 2.3. Time summation and good windows

For a fixed end time $T_f$ write $M_f=M(T_f)$ and take
$$
 J=\left\lceil\log_2(2+T_f M_f)\right\rceil,\qquad l_j=2^{-j}.
$$
At a point set $Z_j=F_0+l_j F_1$. Stop at the first $j\le J$ where $Z_j\le2C m_{4l_j}/l_j^2$ with $C$ from (8). At $j=0$ the product $F_0 F_1$ is bounded by $C m_4 F_0$. At a later stopping index use $Z_j\le Z_{j-1}\le C l_{j-1}^2 P_{l_{j-1}}[F_2]$ as well. Thus $F_0 F_1\le Z_j^2/l_j$ costs at most $C(m_{4l_j}/l_j)P_{l_{j-1}}[F_2]$. With no stopping index use $F_1\le C l_J P_{l_J}[F_2]$ and $\sup F_0\le C M_f$ by (8) at unit scale. Consequently
$$
 \|F_0 F_1\|_2
 \le C M(t)\left(\sum_{j=0}^J m_{4l_j}(t)/l_j+T_f^{-1}\right). \tag{14}
$$
The constant can include the uniform $w_0$ bound. All constants here are independent of the choice of the lower time of summation once $D$ is fixed.

Given any $\epsilon>0$, begin integrating (7) at $t_\epsilon\ge s+10$ large enough that $\int_{t_\epsilon-4}^\infty H\le\epsilon$. The integral of each mass term divided by its scale in (14) costs at most $4\epsilon$. Gronwall on the running maximum gives
$$
 \log M_f\le C_{\epsilon}+C\epsilon\log(2+T_f M_f).
$$
This holds for arbitrarily small $\epsilon$, so $M(T_f)=T_f^{o(1)}$. No time length factor has been dropped at the last scale.

We record two consequences.

* $\|F_1(t)\|_2+\|F_1(t)\|_4+\sup F_0(t)\le C M(t)$ for late $t$. For the first bound use (9) averaged to a good slice of lag in $[1/2,3/4]$, and the estimate preceding (11) with $[F_0]_{2,B}$. Take the spatial $L^2$ norm in the terminal centers. Normalized local square averages preserve the global bound by Fubini. For the fourth-power norm average (9) again at unit lag. Convolution with a normalized three-ball of radius $c'v$ costs $C v^{-3/4}$ from $L^2$ to $L^4$, integrable in $v$. Use (8) for the final term.
* Put $D_R=R^{1/100}$. For every large $R$ there is $t_0\in[R,2R]$ with $RH(t_0)=o(1)$ and $\int_{t_0-R^{1/20}}^{t_0+R^{1/20}} H\le R^{-4/5}$. This follows by averaging and Fubini, since $\int_{R/2}^\infty H=o(1)$. Then
$$
 \sup_{D_t} F_0\le R^{-1/10}\quad
 \text{if }|t-t_0|\le \tfrac12 R^{1/20}. \tag{15}
$$
Indeed take $l=R^{-1/4}$ in (8). The two terms have orders $O(R^{-3/10})$ and $R^{-1/8+o(1)}$. The time range includes every fixed multiple of $D_R$ around $t_0$ eventually. It is important that the chosen window is common to all spatial labels.

## 3. A small tidal integral well before the reference sheet

We now give the estimates needed to shoot back to the initial slice. Fix any constants $0<c_*<C_*$. Work where
$$
 c_* R\le v\le C_* R,\qquad |u|\ge D_R,\qquad u<0 . \tag{16}
$$
In this section $o(1)$ is uniform in this region. We keep the single optical foliation determined by the original initial spheres. Restriction to a farther initial exterior and simultaneous constant rescaling of lengths and the optical functions preserve these spheres and both geodesic fields in the rescaled unit frame. In particular the double-null estimates for the smaller exterior apply to this same foliation. We claim that
$$
 \begin{split}
 2\Omega&=1+o(1),\quad 2r=(v-u)(1+o(1)),\\
 \chi&=(2r)^{-1}\gamma+o(1/R),\qquad
 \underline\chi=-2r^{-1}\gamma+o(1/R),\\
 |\mathbf{Rm}|_{G_0}&\le \frac{C R^{-\sigma}}{R |u|}\qquad(\sigma>0).
 \end{split} \tag{17}
$$
The other connection errors in (5) are $o(1/R)$. Only a positive $\sigma$ matters.

Apply Shen as in §1 with inner radius $D_R/2$ and initial size bounded by $C R^{-\lambda/100}$. In (4.1) of that work one may use $\epsilon=C' R^{-\lambda/200}$ by its Theorem 3.3. Take the fixed auxiliary losses there so small that losses $R^{10(\delta+\delta_0)}$ are smaller than $R^{\lambda/1000}$. The logarithmic factor from the lapse is harmless as well. The first two lines of (17) and the connection errors follow as in (5). On a sphere let the normalized first angular Sobolev norm be $\|f\|_{2,S}+\|r\not\nabla f\|_{2,S}$, with normalized area measure in each norm. We have
$$
 \big\||\mathbf{Rm}|_{G_0}\big\|_{H^1_{\rm norm}(S)}
       \le C R^{-\sigma_1}/(R|u|),\qquad \sigma_1>0. \tag{18}
$$

Here are details of the inputs to (18), using the null components of Shen (2.12). The notation $F^{(1)}$ in Definition 2.9 uses a scaled Hodge operator. For a trace-free symmetric angular two-tensor use Proposition 4.12(3) at $p=2$ on $d_2 F=\mathrm{div}F$. Multiplication by $r$ and the common area normalization give
$$
 \|r\not\nabla F\|_{2,S}+\|F\|_{2,S}\le C\|r d_2F\|_{2,S}.
$$
Use Proposition 4.12(2) in the same way on $d_1$ for one-forms. For scalar pairs the $L^2$ identity for $d_1^*$ follows by integrating (2.15). Thus the indicated first-order estimates give full first angular derivatives. The estimates for the connection in Definition 3.1 already include the ordinary scaled angular derivative.

* For the outgoing and incoming extreme components the last line of Lemma 4.2 gives denominators $r^{2-\delta}|u|^\delta$ and $r^{1-\delta_0}|u|^{1+\delta_0}$ respectively. The incoming estimate is also the second assertion of Proposition 6.5. At $r\asymp R$ these bound their normalized first Sobolev norms by $C\epsilon(R/|u|)^{\delta+\delta_0}/(R|u|)$.
* For the incoming one-form use the first assertion of Proposition 6.5 with denominator $r^{2-\delta-\delta_0}|u|^{\delta+\delta_0}$, giving the same weaker bound. For the outgoing one-form and renormalized middle scalar pair use $r$ times these components in $\Gamma_g^{(1)}$ and their scaled derivatives in $\Gamma_g^{(2)}$ in Definition 3.1 and Lemma 4.2. Normalized fourth-power bounds imply normalized second-power bounds. The resulting bound is $C\epsilon R^{-2}(R/|u|)^\delta$.
* Undoing the renormalization costs products of the shears. Hölder and the normalized fourth-power bounds on the shears and their first scaled angular derivatives give at most $C\epsilon^2 R^{-2}(R/|u|)^{2(\delta+\delta_0)}$ in the same norm. The weights from $T_0$ in the norm of the null components are constant. Differentiate this positive tensor norm with the sphere metric connection, regularizing at zeros.

With $\epsilon=C'R^{-\lambda/200}$ the exponent loss is strictly below $\lambda/1000$ in all these comparisons. For example $\sigma_1=\lambda/300$ works in (18).

For clarity the outgoing extreme component's first derivative, which is less explicit in the displayed list of auxiliary norms, can also be estimated directly. Along $v$ fixed, $\Omega^2e_3$ carries a starting section to $S(u,v)$. In (16) it has parameter interval of length $O(R)$ and angular metric rates bounded by $C/R$. The incoming transport equation for $\alpha$ is the first equation of Proposition 2.13. Write $\mathfrak d=r\not\nabla$. The integral of the normalized $L^2(S)$ norm of its differentiated principal source and the undifferentiated one is bounded by
$$
 C R^{-1}\int_{-v}^{u}\sum_{j\le2}\|\mathfrak d^j\beta\|_{2,S(u',v)}\,du'
 \le C\epsilon R^{-2+\delta}|u|^{-\delta}.
$$
Indeed the incoming flux in §3.1.2 controls the spacetime $L^2$ measure on this hypersurface with weight $r^{1/2-\delta}|u|^\delta$ and bounded lapse. Normalizing the sphere costs another $R^{-1}$ and Cauchy-Schwarz in $u'$ costs $C R^{1/2}$. For the lower terms, the coefficients of $\alpha$ are bounded by $C/R$, and their scaled angular derivatives in normalized $L^4$ by $C/R$, from (2.14), (4.1), Lemma 4.2 in (16). The same bounds apply to the differentiated angular connection commutator, by Proposition 4.7, with the first-order terms of size $C/R$ and the undifferentiated multiplier in normalized $L^4$ of size $C/R$. For instance differentiating $\Omega^2$ costs $\Omega^2 r(\eta+\underline\eta)$ and the variation of the angular metric uses $2\Omega^2\underline\chi$. The remaining products of a connection with one of $\beta,\rho,\sigma$ cost $C R^{-3-\sigma_2}$ in normalized $L^2$, even after one scaled derivative, for some $\sigma_2>0$ by the cited middle-component bounds. Hölder uses $H^1_{\rm norm}\subset L^4_{\rm norm}$ for the undifferentiated factor. This scalar embedding follows by comparison with the initial sphere along the incoming flow, since its metric rate is $C/R$ on the full interval, and applies to norms of angular tensors. Thus Gronwall from the small initial curvature gives $O(R^{-2-\sigma_3})$ for $\|\alpha\|_{H^1_{\rm norm}}$ with some $\sigma_3>0$. This alternative only needs the first two angular derivatives in the incoming $\beta$ flux.

To pass from (18) to a supremum, identify the sphere with the initial $w=v$ sphere along that incoming flow. The metric divided by $R^2$ is uniformly comparable to the unit round metric by the preceding variation estimate. We claim that $f=|W|_{G_0}$ in these coordinates has $C^{0,1/4}$ norm bounded by a fixed power of $R$. The sup bound follows from (8), (6), bounded boost and compact-strip regularity. Use **physical** arclength $h\le1$ on this sphere, so the spacetime coordinate separation is at most $C h$ by the metric comparisons. Choose a fixed sufficiently large $C'$ for the following construction. When the earlier point is at $t\ge s+11+C'$, take a common earlier slice a distance $C' h$ back in time from it, still above $s+10$. A coordinate ball of radius $c_7 h$ on this slice is reachable to the past from both by straight paths of slopes $\le 5c$. The paths lie in the known side with $|u|\ge D_R$ by past containment and monotonicity, and $v$ stays comparable to $R$ (enlarge the fixed multiplicative range). Along them
$$
 |d f/dt|\le C(F_1+R^{-1} F_0)
$$
by (17)'s connection bounds, whose proof used no curvature supremum. Average the two comparisons to the common ball. The integral of the first term costs at most $C R^{o(1)}\int_0^{C''h}z^{-3/4}\,dz$ by spatial $L^4$ on each slice. The other term costs $C R^{-1+o(1)}h$. If the earlier time is below $s+11+C'$, the path stays in a fixed time strip since its time variation is at most $C h$. Use the compact-strip derivative bounds along that path. For unit round angular separation $d\le c/R$ we can use $h\le CRd\le1$ by the rescaled metric comparison. This costs $C R^{1/4+o(1)}d^{1/4}$. For $d>c/R$ use the $R^{o(1)}$ supremum, giving the same estimate after enlarging the constant. This proves the polynomial modulus in unit sphere coordinates.

For a scalar function on the round sphere such a modulus gives, for any fixed large $P$,
$$
 \|f\|_\infty\le C_P\sqrt{\log R}\,\|f\|_{H^1}+ C R^{-P}.
$$
To see this, in a fixed coordinate disk use a circular average at a fixed-order radius where its absolute value is bounded by $C\|f\|_2$. Compare to the average at radius $R^{-Q}$ by Cauchy-Schwarz on the radial derivative with weight radius, costing $C\sqrt{Q\log R}\|\partial f\|_2$. Choose the fixed $Q$ so large that the small-circle average differs from the center by at most $R^{-P}$. Uniform metric comparison suffices for the $H^1$ estimate. Apply this to (18), absorbing the logarithm into a smaller exponent, to finish (17). No critical $H^1(S^2)$ embedding into the supremum norm is invoked.

## 4. Choosing the test domain by backward null flow

Use the simultaneous cut
$$
 S_*=\{u=-D_R,\ t=t_0\}.
$$
It is a smooth sphere by the complete outgoing foliation. It has $v\asymp R$ by (6), and $|x|\ge c_8 R$ by (4). Let $N_*$ be its outward unit normal in the time slice, so that $T+N_*$ is a positive multiple of $e_4$. Use the inward affine initial velocity
$$
 K=T-N_*=\tfrac12 e_3+o(1)
$$
in $G_0$ by §1. The screen orthogonal to the two null normals is the tangent space of $S_*$. For any unit tangent $e$,
$$
 \nabla_e K=-r^{-1} e+o(1/R),\qquad
 |\mathrm{II}^{\rm spacetime}_{S_*}|\le C/R . \tag{19}
$$
Indeed $\nabla_e T$ is $o(1/R)$ by the good-time choice. The angular projection of $e$ onto $S(u,v)$ differs from $e$ by an $o(1)$ multiple of $e_4$, by the small boost. The outgoing shape form is that of $e_4$ multiplied by $2+o(1)$ and pulled back by this projection, since $e_4$ is pregeodesic. Derivatives of the multiplier disappear against tangents. Use (17), $\mathbf g(N_*,N_*)=1$ and $\mathbf g(N_*,T)=0$ for the remaining components. This also proves (19) for all directions on the surface, independently of derivatives of an angular coordinate shift.

Continue each null normal backwards from $S_*$. It stays in $\mathcal S$ until the initial surface, and in fact where $|u|\ge D_R$ by monotonicity. Its velocity has bounded energy above and below by (3) and its affine duration is $O(R)$. There is no loss by extension to the initial slice, by the Cauchy property or by ordinary geodesic continuation on each finite strip with the coordinate and velocity bounds. We have uniformly on that portion
$$
 v\asymp R,\qquad K=e_3/2+o(1),\qquad du(K)\ge c_9>0. \tag{20}
$$
For the first two, stop if $v$ decreases by half from its starting value. While before the stop, $\nabla_{e_3}e_3=0$ and $|\nabla e_3|_{G_0}\le C/R$. Hence the parallel-transport equation for $K-e_3/2$ preserves its $o(1)$ bound by Gronwall on length $O(R)$, including the $G_0$ variation of size $C/R$ per unit. Thus $dv(K)=o(1)$, excluding the stop. The third assertion follows from (17). In a parallel frame adapted initially to $T$ the tidal matrix on each backward ray satisfies
$$
 R\int|\mathbf{Rm}|\,d\ell\le C R^{-\sigma}\int_{D_R}^{C R}\frac{dq}{q}=o(1)
$$
by (17), (20) and (3), with $\ell$ the affine length to the past. The norm comparison with a parallel frame also follows by integrating $\nabla T$ along the causal ray.

The Jacobi field of a unit change in starting label therefore satisfies
$$
 J(-\ell)=(1+\ell/r_{\rm start})\operatorname{PT} e+o(1),
 \qquad 0\le\ell\le\ell_{\rm initial}. \tag{21}
$$
Integrate the Jacobi equation twice using (19) and absorb $C R\int|\mathbf{Rm}|$. In particular the null map is an immersion. Cutting at fixed $t$ instead of fixed affine parameter adds a multiple of $K$ and preserves rank in the screen.

### Global embeddedness in the past and the initial normalization

On any fixed slice $0\le t\le t_0$ in the known region $|u|\ge D_R$, the levels of $u$ are compact spheres by the outgoing foliation. The unit spatial normal $N_t$ pointing towards decreasing $u$ is defined by $T+N_t$ being proportional to $e_4$. The flow in this direction, normalized by its $u$ speed, gives product coordinates on the slice. Between any fixed pair of levels this uses only a compact interval of compact spheres, since (6) bounds $v$. On the transported backward sheet $\mathbf g(K,N_t)=-1+o(1)$ by (20) and the observer comparison. Projection along this flow to the level $u=-D_R$ thus has invertible differential on the two-dimensional section, because the section is perpendicular to $K$ by the null Gauss lemma. Its domain of labels is a compact connected sphere, so this local diffeomorphism onto a sphere is a single sheet by simple connectivity. This proves embeddedness, not just absence of conjugate points.

At $t=0$ the resulting graph over the initial directions bounds a relatively compact smooth domain $B$ containing $B_0$ (and the initial ball of radius $w=D_R$). The velocity $K$ there is a positive multiple of $T-N_{\partial B}$, by the Gauss lemma and its inward component. This multiplier and its reciprocal are bounded independently of $R$ by (3). The embedded future sheet through $t_0$ is the actual incoming boundary. For example use the closed initial exterior $F=\Sigma_0\setminus B$. The boundary of $I^+(F)$ at positive times is the boundary of $D^+(B)$ and is generated by the inward normals up to their first cut. The graph before $t_0$ has no competing arrivals and is immersive. The precise last-point argument is given in §6 below. A varying initial affine scale and a varying affine offset to $S_*$ change parameters by an invertible triangular map, not the null sheet or the section-rank assertion.


## 5. Crossing the reference sheet and excluding a second arrival

Let $A_1$ be a fixed large constant sufficient for a further affine length $A$ with the initial normalization, by the preceding bound on its conversion factor. The constant uses only the original comparability and (2). Choose the width $L_0$ before the time and scale selections large enough that $C(A_1+1)<L_0/16$, for the fixed velocity and lag bounds below. The constants in those bounds depend on (2) and metric comparisons, not on $L_0$. Increasing the start $s$ as necessary does not change them.

Forwards from $S_*$ the incoming normals meet $C_0$ within affine length $C D_R$. In $\mathcal S$ until this crossing one has $v\asymp R$, $|\nabla e_3|_{G_0}\le C R^{-1+\xi}$ by (5), and $\Omega^{\pm1}$ bounded. The bootstrap in (20) now works over length $C D_R$, since $D_R R^{-1+\xi}=o(1)$. The positive lower bound for $du(K)$ gives the crossing by taking $C$ large. Each ray continues through another $A_1$ units after its own crossing, remaining within $z\le 1/4$ where on the inner side, by the bound for $|dh|_G$ and the bounded velocities in (3). These continuations use only compact coordinate sets for fixed $R$, since the total time and coordinate displacement are $O(D_R)$ and the starting radius is at least $c_8 R$. The finite-strip geodesic equation and the regularity of the larger region give continuation. Thus (15) holds everywhere along these portions. In particular one has simultaneous screen immersion by
$$
 |J(l)-\operatorname{PT}e|\le C D_R/R+C D_R^2 R^{-1/10}=o(1) \tag{22}
$$
along *any* such ray while in $D$ over the stated time range of length $O(D_R)$. This follows from (19) and the Jacobi equation. The result holds for any fixed multiple of $D_R$ in this range, with all parallel-frame norms comparable by (2)–(3).

Suppose two distinct labels on $S_*$ meet at $q$ on one of the required portions, at time $t_q>t_0$. The competing segment cannot be assumed short after its own crossing, but **both** start at $t=t_0$ and all of the past down to $t_0$ from $q$ lies in $D$. Thus the competitor has bounded velocity, time and affine duration $O(D_R)$, and stays where (15) holds. Both starting points $p,p'$ satisfy $|x(p)-x(p')|\le C D_R$.

### 5.1. Intrinsic separation of the starts

The intrinsic distance $a_*$ on $S_*$ between $p,p'$ is also $O(D_R)$. Here is a projection argument avoiding any global coordinate derivative estimate for the optical foliation.

Move the points down their normal lines to $t_-=t_0-C' D_R$, where $C'$ is large enough to put the straight joining segment on that slice in the causal past of $p$, by the uniform timelike slopes. It is therefore in $u\le-D_R$. Take the path consisting of the two vertical segments and this horizontal segment, all in that region, of length $O(D_R)$ in $G_0$. The first bound in (4), the coordinate speed bounds and the thickness compared to radius justify the construction in $X$. Here $v\asymp R$, and $u$ varies by $O(D_R)$ by bounded optical gradients. Project the path along $e_4$ to $t=t_0$, then on that slice along $N_t$ to $u=-D_R$ (using reverse flow as needed). The first flow has travel length $O(D_R)$ by (6), and differential bounded by a constant by (5), the variation of $G_0$, and subtraction of the flow component at the target, where $dt(e_4)$ is bounded below. For the second, $|du(N_t)|$ is bounded below by (4) and nullity. Its spatial covariant derivative has size $O(1/R)$ throughout the projection region, since $N_t=e_4/(-\mathbf g(T,e_4))-T$, (17) controls the frame and $H(t_0)=o(1/R)$. The metric of that slice or the ambient $G_0$ may be used for the comparison. The projection derivative is again bounded, since the travel length is $O(D_R)$ and the transverse speed bounded below. The region remains in the same range $v\asymp R$ by bounded optical gradients. Both projections together fix the ends. This proves the assertion on $a_*$.

### 5.2. A transported covector on the required part of the region

Join the starts by a shortest intrinsic geodesic on $S_*$ of length $a_*>0$, with unit tangent $e$. Its spacetime acceleration is $O(1/R)$ by (19). The loop consisting of this arc and the two null segments lies in a coordinate box of side $C D_R$, and has coordinate length at most $C D_R$. We need estimates for a covector $\zeta$ with any prescribed $G$-unit value at $p$,
$$
 |\zeta|_G\le C,\qquad |\nabla\zeta|_G\le C D_R R^{-1/10}. \tag{23}
$$
We use the bounds on the part of the box inside $D$, including its vertical projection to an earlier slice, not on an uncontrolled spatial filling.

Choose a coordinate spatial ball of radius $C''D_R$ about $x(p)$ containing the box with margin, and an earlier time $t_b$ a sufficiently large fixed multiple of $D_R$ before $t_0$ so the entire ball on that slice is in the past of $p$ in $X$. Choose $t_b$ from an interval of length $D_R$ there so $D_R H(t_b)\le C$, by averaging (2). The whole construction lies inside the time interval of (15). Transport the given covector backwards on the vertical over $x(p)$ to $t_b$, then radially on straight coordinate segments in that slice and finally vertically to each desired point. The radial transports are bounded with bounded inverses since the integral of $|\nabla T|$ on each is at most $C D_R H(t_b)$. The vertical ones and inverses are bounded by (2). The fields are smooth on the box, and every transport used for an estimate stays in $D$ by past containment and the choice of $t_b$.

Vary the radial endpoint. Covariantly commuting the transported field with this variation gives the curvature integral with one vector of size at most $C D_R$ on the unit parameter interval and a variation of bounded size per coordinate displacement, with zero initial variation. This bounds the spatial derivatives at $t_b$ by $C D_R R^{-1/10}$. Commuting along the vertical lines with coordinate variations uses their bounded size, bounded vertical speed and time length $O(D_R)$, giving (23). The vertical derivative is zero. This argument avoids multiplying an instantaneous spike in $H$ by the length of a spacelike segment at that time.

### 5.3. Separated and arbitrarily close labels

Choose the sign of the loop so the starting arc is traversed from $p$ to $p'$ and the ray from $p'$ is followed forward. Prescribe $\zeta(p)$ to pair to $1$ with $e(p)$ and to zero with $K(p)$, using the unit spatial tangent. By (19) and (23) its pairing along the arc with $e$ differs from $1$ by at most $C a_*(R^{-1}+D_R R^{-1/10})$. The initial pairing with the ray velocity at $p'$ is of the same error size. Along either ray its change is bounded by $C D_R^2 R^{-1/10}$ since the ray velocity is parallel. Hence for $a_*\ge1$
$$
 \oint\zeta\ge a_*-C(D_R^2/R+D_R^3 R^{-1/10})=a_*-o(1).
$$
But project the loop vertically down to $t_b$ and fill the projected loop by a straight cone in the chosen ball. These parametrized surfaces lie in $D$, and their total coordinate area is $O(D_R^2)$ by the loop length and the time and spatial diameters. Stokes and (23) give an upper bound $C D_R^3R^{-1/10}=o(1)$, a contradiction.

For $0<a_*<1$, vary the starting point along the arc with **the final time $t_q$ held fixed**. All these rays remain in $D$ through that time. In detail, work by continuity from the required ray, which has inner lag at most $L/4$. Up to a first possible loss of the region, (22) applies to the family. On replacing affine by time sections the derivative of the endpoint in an arclength direction is
$$
 J-\frac{dt(J)}{dt(K)}K . \tag{24}
$$
It is uniformly bounded at every intermediate time by (22), the lapse and the velocity bounds. The variation of the positive inner lag is thus at most a fixed constant along an arc of length one, using $|dh|_G\le C$ and extending its positive part by zero on $\mathcal S$. Take $L_0$ large compared to this constant as well. A first exit is impossible. Compactness and velocity bounds give existence, and the same argument applies on the entire arc. This choice of $L_0$ is independent of $R$, since the error in (22) may be taken smaller than one after fixing $L_0$.

At the final time the endpoints along the arc give a closed curve of length $\le C a_*$. Pair (24) with the same $\zeta$. The pairing with $J$ is $1+o(1)$ by (19), (22) and (23). The pairing with $K$ is $o(1)$ by (19) and (23), and the ratio in (24) is bounded. Hence the integral along the curve is at least $a_*/2$. The vertical projection filling at $t_b$ now has area at most $C D_R a_*$ including the cone at its base. Indeed use the projected point $x(q)$ on the base slice as cone apex, so that the projected loop has radius and length $O(a_*)$ about it and the cone costs $O(a_*^2)$. All these segments remain in the chosen convex spatial ball. Thus Stokes bounds the integral by $C D_R^2 R^{-1/10}a_*=o(a_*)$. This contradicts even arbitrarily small positive separation. Temporality excludes a second parameter on the same label.


## 6. The actual boundary

At positive times $J^+(F)$ is closed by compact initial shadows and causal closedness, and is the closure of $I^+(F)$. For the open-domain convention the future dependence region is its complement at positive times. The same boundary is obtained with the closed-domain convention. Every point of this achronal boundary is reached by a causal segment from $F$, necessarily a null geodesic by push-up. It starts at the rim, since one can vary an interior starting point on the spacelike surface to get a timelike relation. First variation on the rim gives orthogonality, and the outer branch immediately enters $I^+(F)$ using nearby exterior initial points. Every earlier positive point of a generating segment remains on the boundary by the future-set property.

The inward family generates the boundary for small positive time by local null normal coordinates at the smooth compact rim. To spell out the global point, a sequence of other possible causal arrivals approaching a rim point has initial feet converging to that point after passage to a subsequence by compact initial shadows and acausality. Causally convex neighborhoods therefore suffice for the initial assertion. If a ray first ceases to generate before the required duration, at its last boundary point the null normal map is an immersion by (21) or (22), and the point has no competing generating label by §§4–5. In a small timelike flow box the boundary is a continuous graph over a spatial disk, using strict past and future at its center. The local null branch is also a graph by the Gauss lemma and transversality. All nearby boundary points must come from this branch. Indeed their initial labels have convergent subsequences by compactness. On a fixed time strip compact-strip decay and smoothness give finite full-slice bounds for deformation, lapse and inverse lapse. The geodesic energy inequality therefore bounds normalized velocities and time speeds with positive lower time speed. Smooth dependence in the compact portion of the causal past of a slightly later point down to the initial slice gives subsequential convergence of the segments and affine parameters. The limit generates the point, hence gives precisely the unique label and parameter. Thus the two graphs coincide near the last point, a contradiction.

All inward generators have therefore crossed the **fixed** reference sheet and continued on the boundary for at least the requested additional affine length in the original normalization. This proves the theorem.

## Checks and limitations

* In the flat case with standard time, the intermediate cut is round and the backward affine Jacobi factor is exactly $1+\ell/r_{\rm start}$. The final area bound for close labels is proportional to their separation. An absolute small error alone would be insufficient.
* A small time integral does not imply a pointwise decay rate for a nonnegative continuous function. The use of a common good window and the backward construction of $B$ avoid that implication. Taking $B$ to be a round sphere at the outset would not give simultaneous control by (15) in the transported time.
* The stationary end, parity, vanishing ADM momentum, maximal gauge, and a curvature bound on the interior tube are absent. The comparison with a small exterior solution is only made on the initial exterior domain. No extension by that solution across its outgoing boundary is used.
* The exponent $1/100$ governs the **separation of the auxiliary and reference cones**, not a polynomial affine lower bound beyond the reference sheet. First $A$ is arbitrary and fixed, then the width is fixed, and only then are the large scales selected. This order allows uncontrolled high energies on all compact interior pieces of late slices.
* The sufficient condition is stronger than control of individual null geodesics. Conversely, it is not shown that every incomplete future null infinity produces a naked singularity of any particular type, or that failure of (2) diagnoses failure of censorship. Its contrapositive says that if the incoming affine test fails, every such exterior foliation with comparable lapse must have divergent total exterior normal deformation.
