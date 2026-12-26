# From an integrated deformation bound to the entire affine test at infinity

Paper argument for independent checking. This addresses the affine-length conclusion itself for a restricted class. It is not a genericity theorem.

## Statement

Take smooth complete one-ended vacuum data on $\mathbb R^3$, maximal, agreeing outside a compact set with a time-symmetric Schwarzschild exterior of mass $m\ge0$. Suppose the future has a smooth global normal maximal foliation $0\le t<\infty$ starting at these data, with lapse tending to 1 at infinity. Use transported asymptotically Cartesian coordinates $x$ (initial Schwarzschild isotropic coordinates on the end). Assume on each compact time interval $g-I=O_5(|x|^{-1})$, $k=O_4(|x|^{-2})$, $n-1=O_5(|x|^{-1})$, $\partial_t n=O_1(|x|^{-1})$ as in OneSidedContinuation.md, without uniform constants as $t\to\infty$. Here $g$ denotes the spatial metric, $k=-\partial_t g/(2n)$ and $T=n^{-1}\partial_t$. Let $P$ be the positive critical root supremum in QuantitativeMaximal.md.

**Claim.** If $\int_0^\infty P(t)\,dt<\infty$, the maximal development has complete future null infinity in the precise sense of [Christodoulou, A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf). One fixed sufficiently large initial coordinate ball $B_0$ works. For each $A>0$ there is a bounded smooth domain $B\supset B_0$ such that **every** incoming generator from $\partial B$ on the future dependence boundary meets $C_0^+=\partial J^+(B_0)$ above the initial slice and stays on that boundary for affine length at least $A$ after meeting, with initial velocity $T-N_{\partial B}$.

In particular this tests cut points, not just completeness as a geodesic. The hypothesis is a global spacetime condition. It is very restrictive even for radiation and is not asserted to hold for any nonflat radiating example. For the subclass with the stated smooth AF normal evolution up to its maximal time, subject to the continuation hypotheses of QuantitativeMaximal.md, a finite endpoint with finite integrated $P$ is already excluded by that result.

## 1. Uniform low norms

By maximality and the trace argument of OneSidedContinuation.md §1,
$$
 \int_0^\infty L(t)\,dt<\infty,\qquad L=\sup n|\nabla T|_{G_T}.
$$
Here $\nabla$ is spacetime differentiation, $\mathcal D$ spatial differentiation and $G_T$ the metric with the sign reversed on $T$. The transported spatial metric is uniformly equivalent to the Euclidean metric. Moreover $g\to I$ as $|x|\to\infty$ **uniformly in time**, by comparing to a sufficiently late fixed slice using the arbitrarily small remaining integral. Bel–Robinson or Maxwell energy and integrated Codazzi give uniform
$$
 \|W\|_2+\|\mathrm{Ric}(g)\|_2+\|\mathcal D k\|_2+\|k\|_4\le C,
$$
where $W$ is spacetime curvature measured in $G_T$. All spatial norms are equivalent with Euclidean and slice volume here.

To bound the lapse over an infinite time interval we use mass. Write $V=|k|^2=R(g)$. The conformal factor $\psi\to1$ solving $\Delta_g\psi=V\psi/8$ satisfies $0<n\le\psi\le1$ by the maximum principle since $\Delta_g n=Vn$. It exists by Dirichlet exhaustion between $n$ and 1 and interior elliptic estimates. On each fixed slice $1-\psi=O(r^{-1})$ by comparison with $1-n$, with differentiated decay by rescaled exterior elliptic estimates. Thus $\psi^4g$ is a complete scalar-flat AF metric. Its ADM mass equals
$$
 m-\frac1{16\pi}\int V\psi\,d\mu_g\ge0 .
$$
This follows by the ADM flux formula, the divergence theorem and the positive mass theorem. The original ADM mass is unchanged on compact time intervals since $\partial_tg=-2nk=O_1(r^{-2})$. Consequently $\|\mathcal Dn\|_2^2=\int (1-n)Vn\le16\pi m$ and $\|1-n\|_6$ is uniformly bounded by homogeneous Sobolev. The elliptic Harnack inequality on fixed Euclidean balls for the divergence equation with uniformly elliptic metric density and bounded $L^2$ potential $V$ (exponent $2>3/2$) now gives $n\ge c>0$. Indeed choose the ball size sufficiently large, fixed once, so every concentric half ball has a point with $n\ge 1/2$ by the $L^6$ bound. Thus
$$
 \int_0^\infty H\,dt<\infty,\qquad H=\sup|\nabla T|_{G_T}.
$$
Also $\|k\|_2$ is bounded by the weighted mass estimate. Scalar Bochner and Sobolev as in OneSidedContinuation.md §1 bound $\|\mathcal D^2 n\|_2$. We obtain $\||\nabla T|_{G_T}\|_6\le C$ uniformly.

## 2. Long intervals with small curvature

We need intervals of every fixed length on which the **integral of the spatial maximum** of curvature is small, with an initial slice on which $tH(t)$ and the maximum of curvature are small simultaneously. We supply the estimate because geodesic completeness alone gives no control of cuts.

Use the notation $F_j=|\nabla^j W|_{G_T}$ and $w_j$ from TransportedCurvature.md §1, now on full slices. Write
$$
 U=\|F_0\|_6,\quad V_1=\|F_1\|_3,\quad
 Z=\|F_0\|_\infty,\quad M(t)=1+\sup_{0\le s\le t} w_2(s).
$$
We first have uniformly
$$
 U\le C M,\qquad V_1\le C (U M)^{1/2},\qquad Z\le C U^{1/3} M^{2/3}. \tag{1}
$$
Here are details. Vacuum divergence and curl express the time derivative of curvature pointwise by spatial covariant derivatives (Maxwell equations in an adapted frame), so $F_1\lesssim|\nabla_{\rm spatial}W|_{G_T}$. Spatial integration by parts in the squared spatial derivative, also with weight $F_1$, gives
$$
 w_1^2\lesssim w_0 w_2+\||\nabla T|F_0\|_2 w_1,\qquad
 V_1^3\lesssim U V_1 w_2+\||\nabla T|\|_6 U V_1^2 .
$$
Indeed differentiating the spatial projection and the spectator metric costs $C|\nabla T|$ and differentiating $F_1$ costs at most $C(F_2+|\nabla T| F_1)$, with regularization at zero. Boundary terms vanish by decay. As in (3) of OneSidedContinuation.md, $U\le C(1+w_1)$ and $\|F_0\|_3\le C U^{1/2}$. These estimates give $w_1\le C M^{1/2}$ and the first two assertions. Similarly $\|F_1\|_6\le C(w_2+ V_1)\le C M$ by Sobolev. Apply the Euclidean Gagliardo–Nirenberg inequality $\|f\|_\infty\le C\|f\|_6^{1/3}\|df\|_4^{2/3}$ to $F_0$. Its derivative in $L^4$ costs at most $C(M+U^{1/2}Z^{1/2})$ by interpolation and Hölder. Young gives the last assertion of (1).

For every $\sigma>0$ we claim
$$
 M(T')+\int_0^{T'} U^{3/2}\,dt\le C_\sigma(2+T')^\sigma. \tag{2}
$$
In the transported-test estimate (4) of TransportedCurvature.md use $U_{\rm observer}=T$ and the full spatial chart. All constants are uniform. Fix $t_1\ge2$ so that $\int_{t_1-1}^\infty H\le\gamma$, with $\gamma$ arbitrarily small. Use radii $r_j=2^{-j}$ through $J$, $A_j(t)=r_j^{-1}\int_{t-r_j}^t H$. Denote by $P_r[F_1]$ the summed spacetime averages of that estimate. By Minkowski,
$$
 \|P_r[F_1](t)\|_3\le C\,\mathcal M(V_1)(t)
$$
where $\mathcal M$ is the one-sided past time maximal function of averages of length at most 1. Thus, for $t\in[t_1,T']$,
$$
 U^2\le C A_0^{4/3}
       + C\left(\sum_{j=1}^J A_j+2^{-J} Z\right)\mathcal M(V_1). \tag{3}
$$
Indeed stop where $F_0\le2C A_j/r_j$ as in the companion. On the coarse set use $\int F_0^6\lesssim A_0^4\int F_0^2$. At the first finer comparison multiply by the previous derivative bound, using $\|F_0^2\|_3=U^2$. At no crossing use $F_0\le Z$ as one factor.

Set $J=\lceil\log_2(2(2+T')(1+\sup_{[0,T']}Z))\rceil$. Then $B=\sum_{j=1}^J A_j+2^{-J}Z$ satisfies $\int_{t_1}^{T'}B\le J\gamma+1$. Divide (3) by $M^{2/3}$, take power $3/4$ and integrate. Because $M$ is nondecreasing, $\mathcal M(V_1)/M^{2/3}\le\mathcal M(V_1/M^{2/3})$. With $Y=\int_{t_1}^{T'} U^{3/2}/M^{1/2}$, Hölder and the time maximal inequality on $L^3$ give
$$
 Y\le C\gamma + C(1+J\gamma)^{3/4}
       \left(C_{t_1}+Y\right)^{1/4},
$$
since $V_1^3/M^2\lesssim U^{3/2}/M^{1/2}$. Hence $Y\le C_{t_1}'+C J\gamma$ with the latter coefficient uniform. The commuted energy obeys $w_2'\le C H w_2+C U V_1$, so $\log M(T')\le C_{t_1}''+C J\gamma$. By (1), $J\le C+C\log(2+T')+C\log M(T')$. Absorb with $\gamma$ sufficiently small depending on $\sigma$. This gives (2), using $\int U^{3/2}\le C_{t_1}+M(T')^{1/2}Y$ and choosing the intermediate exponent smaller if necessary.

It follows that $\int_0^{T'} Z^{9/2}\le C_\sigma(2+T')^\sigma$ for every $\sigma>0$ by (1)–(2). For any fixed $D>0$ there is a sequence $s\to\infty$ with
$$
 s H(s)+ Z(s)+\int_s^{s+D}(Z+H)\,dt\longrightarrow 0. \tag{4}
$$
Average this expression over $s\in[L,2L]$ and use Fubini, Hölder and integrability of $H$.


## 3. Cutting the exterior by the good slices

The future foliation is used in the maximal development. Equivalently a Cauchy development with the stated global foliation embeds there, and its future cannot be enlarged. Indeed a future causal geodesic of velocity $K$ satisfies
$$
 |d\log(-g(K,T))/dt|\le C L(t),\qquad dt/d\lambda=-g(K,T)/n .
$$
Bounded coordinate speeds and compact-strip smoothness give continuation to every finite $t$, and $n\ge c$ gives infinite affine duration. A proper future boundary in a larger Cauchy development would be reached by a finite timelike geodesic segment from the interior, by taking a first exit along a timelike path from the Cauchy slice and using a convex neighborhood there. The embedded future is a past set relative to the future of the slice by past lifting to that slice.

Choose a large Schwarzschild areal radius $r_b$ strictly within the matching region (with matching on a slightly larger exterior toward the inside). Write $w$ for static time, $X=r\omega$ for areal Cartesian coordinates, and $r_*=r+2m\log(r-2m)$ up to an additive constant, using $r_*=r$ at zero mass. The outgoing cone
$$
 C_0:\quad w=r_*(r)-r_*(r_b)
$$
and its exterior $0\le w\le r_*(r)-r_*(r_b)$ are Schwarzschild by domain-of-dependence uniqueness. More explicitly the development of the larger exterior embeds by using the full initial slice as follows. Inside the future domain of dependence of the initial exterior the two restrictions are developments of identical open data. The full maximal development contains the entire corresponding exterior domain: one can use uniqueness on domains of dependence, or the geodesic continuation argument below. To avoid assuming a maximality statement for partial data, here are details of the latter.

Consider the Schwarzschild open exterior development from the matching radius smaller than $r_b$. On its interior above the initial slice take the union of open past portions admitting an isometric local identification extending the initial germ. They agree by propagation of a local isometry along paths from the initial slice, for instance down the static lines. Each map is injective by lifting a past timelike path to the initial slice, since all past paths stay inside until the base. If a point of this exterior were not covered, use the compact causal past down to the initial slice of that point, and choose a first uncovered point there by minimizing $w$. Its entire strict past above the slice is covered. At any point of its truncated causal past near the first missing time, a normal timelike geodesic from a slightly earlier local spacelike disk in the covered region extends with its image by timelike completeness. For precision, choose a small convex neighborhood of the missing point, a small spacelike disk centered slightly to its timelike past, and a Gaussian chart through the missing point. The part of that disk in the truncated past, including the null rim, is covered by minimality. Shrink the time separation so that the local past to this disk lies strictly inside the chart and disk radius. The image normal flow is defined on a neighborhood of that compact past by timelike completeness and smooth dependence. Its differential is invertible there after shrinking since it is isometric up to the past by continuity from the strict past. Local geometric uniqueness for the vacuum Cauchy problem on the disk gives equality on a slightly larger past (take the past of a point just to the timelike future, still in the chart neighborhood). In Gaussian gauge the identification is the normal flow itself by geodesic uniqueness. It agrees on overlap by following the normal segments back to the disk. This enlarges the covered past, a contradiction. The same argument applies at a first missed point of the union by compactness of the initial past and the initial open collar. This uses only smooth local geometric uniqueness with finite propagation. The outgoing sheet is the future boundary of the causal future of the ball $B_0$ inside $r_b$: backwards containment outside it follows from the Schwarzschild radial speed bound, and the radial null generators issue from its rim and are complete. Equivalently use the null boundary of the domain of dependence of the exterior. Throughout, taking interiors or closures of the initial balls gives the same future boundaries.

In this exterior $T$ has boost relative to the static unit field $T_{\rm st}$ tending uniformly to 1 as $r\to\infty$. To see this, first note along each static line up to the cone that $dt/dw\ge c>0$ and thus each fixed late $t$ on the cone has $r\le C(1+t)$. In fact $dt/dw$ also has a uniform upper bound: for $b=-g(T,T_{\rm st})$, differentiation along the line gives
$$
 |d\log b/dw|\le C H(t)\,dt/dw+C/r^2 .
$$
This uses $dt/dw\asymp b$ and the $O(r^{-2})$ proper acceleration of the static field. Initially $b=1$ and $w\lesssim r$. The integral on a fixed early time interval tends to zero for large $r$ using spatial decay of $|\nabla T|$ there in place of its supremum. Indeed the line has bounded speed in transported coordinates and starts far out. The remaining tail is uniformly small. This proves the boost assertion and $r\asymp s$ on $S_s=C_0\cap\{t=s\}$ for large $s$ (use the same boost bounds on the outgoing radial curves).

The exterior part of the slice is a graph $w=W_s(X)$ over $r\ge f_s(\omega)$, with $S_s$ its inner edge. The static lines give a single graph since $t$ strictly increases, and the outgoing rays cross the time level exactly once by the bounds just proved. Its spatial slope is $o(1)$ uniformly by the boost limit. In this region $|\mathcal D_X^2 W_s|\le C(H(s)+s^{-2})$ for ordinary Cartesian derivatives, by the graph second fundamental form formula (the coefficient of the Hessian is the normal pairing with $\partial_w$, bounded away from zero). On the good slices (4), solve $W_s(f_s\omega)=r_*(f_s)-r_*(r_b)$ by implicit differentiation. The radial derivative of the difference is bounded away from zero, so $|\partial_\omega f_s|=o(s)$, and $|\partial_\omega^2 f_s|=o(s)$ using the Hessian bound, in a finite smooth sphere atlas. With $R_s=f_s(\omega_0)$ for one fixed direction,
$$
 R_s\asymp s,\qquad f_s/R_s\to1\quad\text{in } C^2.
$$

We will need the following separation fact. If two cut points have transported coordinate distance bounded by a fixed constant, their distance in the induced cut metric is bounded by another fixed constant. The same holds with a uniform multiplicative factor for arbitrarily small distances. Here is a proof guarding against near self-contact. On the exterior graph $|x|\to\infty$ uniformly as $s\to\infty$. Otherwise follow the fixed-$x$ normal backwards. It stays on the exterior side, where $|dr/dt|=o(1)$ uniformly for large $r$ by the boost limit and bounded lapse. A ray starting at bounded radius cannot reach $r\ge c s$ by time $s$, by considering its last passage through a sufficiently large radius. Thus the map $X\mapsto x$ on the exterior has all differential singular values $1+o(1)$ uniformly by comparison of the two induced metrics.

Suppose the image chord divided by the original chord tends to zero. Translate and rescale both coordinate systems by the original chord length. Pass to a subsequence so the two marked boundary points converge, remaining unit distance apart. By the $C^2$ convergence of the radial graphs the rescaled domains converge locally to a half-space or the exterior of a round ball (if the chord is comparable to $R_s$). On compact subsets of the limiting interior the maps admit a locally uniform subsequential limit, by the derivative bound and bounded path distances to the first marked point. On every sufficiently small interior ball the limit preserves distances: the upper bound is immediate, and a straight short path between images lifts under the inverse until the boundary of the larger ball, which the inverse derivative bound prevents for points in a sufficiently small concentric ball. Injectivity identifies the lift's endpoint. Hence the limit is locally rigid and is a single Euclidean motion by connectedness. Local uniform graph bounds and the differential upper bound extend convergence to the marked points by moving a short distance into the domain. This contradicts collapse of the image chord. The induced distance on the radial graph is comparable to its Euclidean chord by the sphere bounds. This proves separation.

## 4. Return to the initial data

Launch the future inward null direction normal to $S_s$ backwards to the initial slice. In Schwarzschild units divided by $R_s$ the starting surfaces converge in $C^2$ to the unit round sphere at time 1 and the metric in rescaled coordinates tends smoothly to Minkowski on the annulus $1/2<r/R_s<3$. The initial directions normalized by static energy 1 converge in $C^1$ to the future inward radial direction. The past rays stay strictly exterior to $C_0$ after leaving it, by the radial speed inequality or the initial strict transverse sign and monotonicity of $w-r_*$. The geodesic equation with static time parameter, on a fixed compact scaled interval down to time zero, now gives a $C^1$ perturbation of the embedded radial sheet $(w',\omega)\mapsto(w',(2-w')\omega)$, primes denoting scaled coordinates. One can parametrize the variable time intervals by their fraction of total starting time. The uniform compact-interval assertion follows by continuous dependence, since the limiting rays stay in the indicated open annulus. Embeddings of a compact manifold with boundary are $C^1$ open. Thus the initial cut is smooth and bounds a ball $B_s$ containing $B_0$, and the null sheet is embedded up to $S_s$. Orthogonality is preserved by the null Gauss lemma, so the initial future tangent with unit energy is exactly $T-N_{\partial B_s}$, by the inward sign. This avoids changing the affine normalization at $S_s$.


## 5. The whole incoming sheet on a good interval

Fix $A>0$. The energy estimate in §3 and the uniform lapse lower bound give $d\lambda/dt\ge c_*>0$ for every future null ray normalized at its initial cut by $-g(K,T)=1$. Choose $D>(A+1)/c_*$ before selecting $s$ by (4). Continue the incoming sheet to $s+D$. Only its image matters for the cut calculation, so for variations at $S_s$ use velocity $K=T-N_s$, $N_s$ the outward unit spatial normal there. This differs from the affine velocity transported from the initial sphere by a uniformly bounded positive factor with bounded reciprocal. The starting derivatives in unit tangent directions satisfy
$$
 |\nabla_e K|_{G_T}=o(1),\qquad
 |\nabla_e e|_{G_T}=o(1)
$$
for $e$ the velocity of any unit-speed geodesic of $S_s$. Indeed the spacetime second fundamental forms of the cut are $O(1/s)$ by the rescaled Schwarzschild bounds, and $\nabla_e T$ is small by (4). The tangential and normal parts of $\nabla_e N_s$ then have these bounds by orthogonality.

Along the rays on this interval affine and coordinate time speeds are uniformly comparable. Parallel frames starting adapted to $T$ have bounded boost by the integral of $H$ along the rays in time parametrization. Since $\int_s^{s+D}Z=o(1)$, the integral Jacobi equation in those frames gives for any unit initial variation $e$,
$$
 J(\lambda)=\operatorname{PT}(e)+o(1)
$$
uniformly for this fixed $D$. Here $\operatorname{PT}$ denotes parallel transport from $S_s$. Indeed $J(0)=e$, $J'(0)=\nabla_e K$ and the Jacobi coefficient has $L^1$ norm $o(1)$. Replacing affine parameter by the same terminal coordinate time for each ray adds $-dt(J) K/dt(K)$. This is also $o(1)$ because $T$ differs from its parallel transport by $o(1)$ along these rays. This proves immersion, with the differential of every fixed-time map uniformly close to parallel transport in observer norm.

We check global injectivity rather than inferring it from immersion. If at any one time two distinct labels have the same image, their starting $x$ coordinates are within $2C D$ by the speed bound. By separation in §3 a shortest geodesic of the cut joining them has length $0<l\le C_D$. All the rays along this path stay in a fixed-size coordinate cylinder about the first starting point, with room for the Euclidean cone over any terminal loop in it. On this cylinder construct a unit spacelike comparison field $E$ as follows.

On the first slice start with the initial tangent of the joining geodesic. Parallel transport it spatially along straight coordinate segments from that point, using the slice connection. The full spatial derivative in the slice is $o(1)$ uniformly there. Indeed the norm of spatial curvature there is $O(Z(s)+H(s)^2)=o(1)$ by Gauss. Differentiating parallel transport along the family of segments gives the curvature integral with segment velocities and endpoint variations uniformly bounded by metric comparison. Adding the spacetime normal component costs $O(H(s))$. Now parallel transport along $\partial_t$ to all times of the cylinder. The field has bounded observer norm. Its derivatives in the coordinate directions satisfy
$$
 \nabla_{\partial_t}\nabla_{\partial_i}E
   =\mathrm{Rm}(\partial_t,\partial_i)E,
$$
since the vector fields commute. Consequently the full covariant derivative is $o(1)$ by (4), including the zero time component. This argument requires no bound on Christoffel symbols of the transported coordinates.

Along the joining path its tangent differs from $E$ by $o(1)$ since $\nabla_e e=o(1)$, $l\le C_D$ and norm comparison along the path costs at most $\exp(C l H(s))$. Along every ray the field $E$ differs from its parallel transport by $o(1)$ as well. By the Jacobi estimate the integral of $E^\flat$ along the alleged terminal loop is therefore at least $l/2$. But $|dE^\flat|=o(1)$ in coordinate components, and the loop has Euclidean length at most $C l$. Fill by straight segments from its first point in the time slice. The parametrized area is at most $C l^2$, so Stokes bounds that integral by $o(1)l^2$. This is impossible uniformly for $0<l\le C_D$. The full null sheet is embedded.

## 6. Dependence boundary and scope

For completeness, an embedded inward normal null sheet from a smooth sphere on the initial slice, foliated by embedded spheres in the Cauchy time slices, is the future dependence boundary of the bounded side up to the indicated time. The bounded sides vary continuously by the smooth isotopy. The null normal is continuously on the inward branch, so future causal paths cannot pass from the unbounded side into the bounded side. In local defining functions negative on the bounded side, the derivative at unit time speed is nonnegative on the sheet and bounded below by minus a constant times the absolute defining function nearby, which proves the barrier assertion. Hence every past causal path from the bounded interior reaches the initial bounded side. Conversely exterior points have a past path reaching the initial exterior. To see this, near the sheet extend the normalized future generator velocity to a smooth causal field of time speed 1 by extending its unit spatial direction in a tubular collar and taking $n$ times that direction plus $\partial_t$. Interpolate to $\partial_t$ outside the collar by convexity. Its trajectories preserve the sheet and its two sides by uniqueness, including backwards to time zero by bounded speed. The same argument with signs reversed applies to the outgoing reference sheet, or equivalently to the causal future boundary of the reference ball (at any positive time the inner region is reached from the ball by the same field). Compact initial spheres and smooth embedded evolution on each finite strip suffice. This also rules out additional unaccounted generators.

Thus every incoming generator meets $C_0$ at the selected cut and remains on the dependence boundary at least until $s+D$. Restoring its actual initial normalization gives remaining affine length at least $c_*D>A$. This proves the stated test.

**Limitations and checks.** In Minkowski the construction gives concentric balls and the explicit remaining time to the center is $(R_B+R_{B_0})/2$ as expected. The choice $s\to\infty$ depends on $D$, while $B_0$ is fixed. Only the **initial** exterior is assumed exactly Schwarzschild. Extending the exterior argument to merely asymptotic data requires estimates on the past normal sheet, including injectivity, in the radiating exterior. The integrability assumption also implies timelike and null completeness, so this result does not handle a black-hole singularity. Neither an open set nor density of data satisfying the spacetime assumptions has been established. The estimates should be audited independently before investment in formalization.
