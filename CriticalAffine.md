# A critical late-time criterion for the full incoming affine-length test

Research theorem and proof for independent review. This replaces the need for a finite total deformation integral in the Schwarzschild-end setting by a small inverse-time bound. The proof uses round initial test spheres, including all generators and their cuts.

## Statement

Let smooth complete maximal vacuum data on $\mathbb R^3$ agree off a compact set with the standard time-symmetric exterior slice of Schwarzschild of mass $m\ge0$. Assume the future admits a smooth global maximal time $0\le t<\infty$ with lapse $n\to1$ at spatial infinity, normal transport of coordinates, and smooth AF decay on proper compact time strips as in AffineCompleteness.md. Explicitly use $g-I=O_5(r^{-1}),k=O_4(r^{-2}),n-1=O_5(r^{-1}),\partial_t n=O_1(r^{-1})$ in transported asymptotically Cartesian coordinates on each such strip, with an extra inverse power per spatial derivative. No bound uniform at infinite time is included here. Write $\mathbf g=-n^2dt^2+g$, $k=-\partial_tg/(2n)$, $T=n^{-1}\partial_t$. Use
$$
 P(t)=\sup_{\Sigma_t}\lambda_{\max}
 \begin{pmatrix}-2nk&-S\\ S&-2nk\end{pmatrix},
 \qquad S v=(\mathcal D n)\times v
$$
in orthonormal spatial frames, $\mathcal D$ being the spatial connection. This is the nonnegative critical root supremum of Burtscher–Grant–LeFloch, arXiv:1105.0168, in the maximal gauge.

**Theorem.** There is an absolute $\varepsilon>0$ such that
$$
 \limsup_{t\to\infty} t P(t)<\varepsilon
$$
implies complete future null infinity in the sense of Christodoulou A26. More precisely, fix an initial round ball $B_0$ sufficiently far into the matching end. For **every** sufficiently large areal radius $R$ on its outgoing future boundary take the initial round sphere whose incoming future null rays cross that boundary at radius $R$. Those rays generate the future boundary of dependence of the enclosed ball through a further affine duration at least $R^{1/1000}$ for large $R$, with velocity $T-N$ at the initial sphere. The exponent is chosen for convenience and carries no optimality claim.

The critical bound concerns the evolution, and does not follow here from generic data. It allows a logarithmically divergent integral and puts no smallness on the early history. It excludes future null incompleteness of individual geodesics as shown below. The point is to prove long **cut-free** intervals simultaneously. No claim is made that it describes a generic black-hole evolution.

## 1. Lapse and energies

Use fixed initial coordinates $x$ on $\mathbb R^3$ agreeing with isotropic exterior coordinates. In the proof $t^{O(\varepsilon)}$ as an upper loss means $C_{\rm data}t^{C\varepsilon}$ for sufficiently large $t$, where the exponent constant is numerical. We use only finitely many such estimates. For quantities depending on a chosen late ray we use the analogous notation in $R$. The bound $P\le\varepsilon/t$ holds on a tail. Since the matrix has trace zero, the spectral norm is at most five times its largest eigenvalue. Thus
$$
 \sup nH\le C P,\qquad H=|\nabla T|_{G_T},\qquad
 G_T=\mathbf g+2 T^\flat\otimes T^\flat .
$$
Here $\nabla$ is the spacetime derivative, and $H^2=|k|^2+|\mathcal D\log n|^2$. The metric and inverse metric in transported coordinates have spatial norms bounded by $t^{O(\varepsilon)}$ by integration of the evolution. In particular Euclidean comparison, scalar Sobolev and interpolation in those coordinates cost only such powers. Spatial volume density is unchanged by maximality.

The maximum principle gives $0<n\le1$. The mass argument in AffineCompleteness.md §1 applies separately on every slice, giving $\|\mathcal Dn\|_2^2\le16\pi m$. For clarity, solve $\Delta_g\psi=|k|^2\psi/8$ between $n$ and 1 with limit 1 at infinity by Dirichlet exhaustion. The mass of the scalar-flat complete AF metric $\psi^4g$ is $m-(16\pi)^{-1}\int |k|^2\psi\ge0$ by the positive mass theorem and the ADM flux formula. The original mass is constant by the stated decay of $\partial_t g$. Test $\Delta_g n=n|k|^2$ by $1-n$ to obtain the bound. Hence $\|1-n\|_6\le t^{O(\varepsilon)}$. Also $|\partial_x n|\le t^{-1+O(\varepsilon)}$. Averaging $1-n$ on coordinate balls of radius $t^{2/3}$ gives
$$
 \|1-n\|_\infty\le t^{-1/3+O(\varepsilon)}.
$$
In particular $n\ge1/2$ eventually and $\sup H\le C\varepsilon/t$ there with numerical $C$.

Set $W=\mathbf{Rm},F_j=|\nabla^j W|_{G_T}$. Write $w_j$ for square roots of the Maxwell fluxes with all observer slots taken relative to $T$, equivalent to $\|F_j\|_2$ by numerical factors. The Bianchi energy inequalities in TransportedCurvature.md §1 hold on full slices, with the spacetime volume factor $n$. In particular
$$
 w_0'\le C P w_0,\qquad
 w_2'\le C P w_2+C\|F_0\|_6\|F_1\|_3. \tag{1}
$$
Thus $w_0\le t^{O(\varepsilon)}$. No coordinate comparison loss multiplies $P$ in (1). All spatial integrations can be justified on compact time strips by exhaustion. Time derivatives of $W$ there are expressible via Bianchi and spatial derivatives, and the initial regularity and smooth decay give finite norms.

## 2. A sixth-power curl estimate on a full dyadic interval

On $[d,2d]$ for $d$ large let $h=C_0\varepsilon/d$ be the numerical upper bound for $H$ (take $h\le 1/d$). Put
$$
 U=\|F_0\|_6,\quad V=\|F_1\|_3,\quad
 E=\sup_{[d,2d]} w_0,\quad M=1+\sup_{[d,2d]}w_2+d^{-2}E.
$$
The pointwise Maxwell equations in an adapted frame bound $F_1$ by a numerical multiple of the norm of the spatially differentiated spacetime tensor $W$. Integrate the squared spatial derivative by parts with weight $F_1$, differentiating the spatial projection and observer contractions at cost $C H$. This gives
$$
 V^3\le C U V w_2 + C h\|F_0\|_3 V^2,\qquad
 V\le C U^{1/2} M^{1/2}. \tag{2}
$$
Indeed $\|F_0\|_3\le C E^{1/2}U^{1/2}$ and $|\mathcal D F_1|\le C(F_2+HF_1)$ using the scalar norm derivative (regularize at zero). This step is intrinsic.

As in (4) of OneSidedContinuation.md, $A_{abc}=W_{abcd}T^d$ equals the covariant curl of $\nabla T^\flat$ up to sign, and $|A|_{G_T}\asymp F_0$ in vacuum. Test the curl **without a time weight** by $F_0^4 A^{\sharp_{G_T}}$ on the whole slab. The two time endpoints are estimated using
$$
 Y(t)=\int F_0^5\,d\mu_g,\quad
 Y\le C E^{1/2}U^{9/2},\quad
 |Y'|\le C(U^4 V+hY).
$$
Here the first inequality is interpolation and the second follows from the normal derivative and the unchanged volume. Thus both endpoint values are bounded by $C\int_d^{2d}(d^{-1}Y+U^4 V)\,dt$. The curl identity now gives
$$
 \int_d^{2d} U^6\,dt
 \le C h \left[Y(d)+Y(2d)+\int_d^{2d}(U^4 V+hY)\,dt\right]
 \le C h M^{1/2}\int_d^{2d} U^{9/2}\,dt . \tag{3}
$$
The curvature derivative and derivatives of $T$ and $G_T$ are exactly bounded by the two indicated terms. No derivative of the supremum $H$ is taken. Since $1/2\le n\le1$, all constants here are numerical. Writing $X=(d^{-1}\int U^6)^{1/6}$, Hölder yields
$$
 X^{3/2}\le C h M^{1/2},\qquad \int_d^{2d}UV\,dt\le C d h M.
$$
Consequently (1) gives $\sup w_2\le w_2(d)+C\varepsilon M$. Absorb and iterate, using $d^{-2}E\le1$ on late blocks, to get
$$
 w_2(t)\le t^{O(\varepsilon)},\qquad
 \int_d^{2d} U^6\,dt\le d^{-3+O(\varepsilon)} . \tag{4}
$$
The numerical coefficient in the recurrence is $1+C\varepsilon$, not a fixed factor per scale.

Without the weight $F_1$, the integration by parts of (2) gives $w_1^2\lesssim w_0 w_2+h w_0 w_1$. Thus $w_1\le t^{O(\varepsilon)}$. Homogeneous spatial Sobolev and the scalar norm derivative give $\|F_1\|_6+U\le t^{O(\varepsilon)}$. Along the normal flow $|U'|\le C(\|F_1\|_6+h U)$ in the upper metric derivative sense. Average over length $t^{-3/7}$, using (4) on neighboring dyadic blocks. This gives $U(t)\le t^{-3/7+O(\varepsilon)}$. Finally the Euclidean interpolation inequality $\|f\|_\infty\le C\|f\|_6^{1/2}\|\partial_x f\|_6^{1/2}$ gives
$$
 \sup F_0(t)\le t^{-3/14+O(\varepsilon)} . \tag{5}
$$
This is a uniform time estimate. Its power suffices for short neighborhoods of a large outgoing cut.


## 3. A round incoming family with fixed initial normalization

For every causal geodesic of tangent $K$ its energy $e=-\mathbf g(K,T)$ satisfies $|d\log e/dt|\le C\sup nH$. This follows by differentiating along the geodesic, using $dt/d\lambda=e/n$ and $|K|_{G_T}\le\sqrt{2} e$. Thus at unit initial energy
$$
 C_{\rm data}^{-1}(1+t)^{-C\varepsilon}\le e\le C_{\rm data}(1+t)^{C\varepsilon}.
$$
Bounded coordinate speeds on compact time strips and ODE continuation give existence to all finite times. The lapse estimate gives infinite affine lifetime. If the foliation was initially given in a Cauchy subdevelopment, this rules out a proper future boundary in the maximal development by a finite timelike segment in a convex neighborhood at a first exit.

Fix $r_b>2m$ strictly inside the matching region, leaving an exterior matching margin toward smaller radii. Use $w,r,\omega$ for Schwarzschild time, areal radius and angle. Let $r_*=r+2m\log(r-2m)$ up to an additive constant. Use $r_*=r$ when $m=0$. Domain-of-dependence uniqueness gives the Schwarzschild region
$$
 0\le w\le r_*(r)-r_*(r_b).
$$
This uses matching on the larger exterior with margin. The identification by finite propagation can also be made by covering each compact truncated past by local Cauchy developments as in AffineCompleteness.md §3, using timelike completeness for the image flow at a first missing point. The radial upper sheet $C_0$ is the future causal boundary from the initial ball inside $r_b$ and has complete generators. For the boundary identification, the past of every exterior point is confined to this region down to the initial exterior by the radial speed inequality. Points on the cone are reached by the rim rays and approached from outside. Conversely a strictly exterior past path along a static line stays outside, and the separating sheet is the outer boundary of the ball's causal future. Equivalently, at each $t$ the sheet cuts a sphere. A future null velocity field extending the tangent of the sheet and interpolated to the normal away from it preserves both sides by uniqueness. Its backward trajectories reach the initial slice. Thus points on the bounded side lie in the causal future of the ball.

Take $R\to\infty$ and the initial ball of areal radius $R_B$ given by
$$
 r_*(R_B)=2r_*(R)-r_*(r_b).
$$
The incoming radial sheet reaches $S_R=\{r=R,w=r_*(R)-r_*(r_b)\}$ on $C_0$, without crossing or focal point. Launch with the exact initial velocity $T-N_{\partial B}$. At $S_R$ the radial velocities $K$ are of uniformly bounded positive energy relative to the static unit vector, with bounded reciprocal by conservation of Killing energy. They are smooth in angle, and the covariant derivative in a unit angular direction is $O(1/R)$ in the static frame.

Here are uniform comparisons used near that cut. For the static unit field $T_{\rm st}$ put $b=-\mathbf g(T,T_{\rm st})$. On a constant-radius static line in the exterior,
$$
 dt/dw\asymp b/n,\qquad
 |d\log b/dw|\le C(\sup n H)\,dt/dw+C_m/r^2 .
$$
The last term is the static proper acceleration, and $b=1$ initially. Hence $b\le C_{\rm data}(1+t)^{C\varepsilon}$ throughout the exterior. The lower lapse bound on the whole history follows from the late estimate and compact-strip positivity and decay. Integrating the time comparison to the cut gives $cR\le t\le R^{1+O(\varepsilon)}$ there, with data constants understood. The same bounds up to fixed factors hold along each ray through the additional affine time $D=R^\alpha$, $\alpha=1/1000$, since $dt/d\lambda\le C_{\rm data}(1+t)^{C\varepsilon}$. Coordinate speed in $x$ per unit $t$ is at most $R^{O(\varepsilon)}$ there. Throughout any coordinate cylinder of temporal and spatial size $R^{\alpha+O(\varepsilon)}$ based at such a time, (5) and the normal derivative bound yield
$$
 F_0\le R^{-p+O(\varepsilon)},\quad H\le R^{-1+O(\varepsilon)},\qquad p=3/14. \tag{6}
$$
All comparisons in this paragraph apply for sufficiently small fixed $\varepsilon$. Constants depending on the data do not enter any exponent.

## 4. Focal points and global crossovers

For each ray choose parallel frames starting at $S_R$ adapted to the static observer. The bounds on $b$, the integrated deformation along the ray and the energy estimates show that frame comparisons with $G_T$ cost $R^{O(\varepsilon)}$. In these frames a Jacobi field for varying the starting angle in a unit tangent direction $e$ of $S_R$ satisfies
$$
 J(0)=e,\quad |J'(0)|\le C/R,\qquad
 \sup_{0\le l\le D}|J(l)-\operatorname{PT}(e)|
 \le R^{2\alpha-p+O(\varepsilon)} . \tag{7}
$$
Here $l$ denotes the affine increment measured from $S_R$, and $\operatorname{PT}$ denotes parallel transport. The arrival affine value at $S_R$ is independent of angle by radial symmetry. For (7) integrate the Jacobi equation twice with coefficient bounded by (6) times the frame factors, using $D^2 R^{-p+O(\varepsilon)}=o(1)$ to absorb the supremum. Hence the two angular derivatives and the affine derivative remain independent, including on constant-$t$ sections.

Suppose there is a common endpoint for two labels on the continued portion, possibly at different increments $l_1,l_2\in[0,D]$. This includes contact with the initial cut of that portion. There cannot be an intersection strictly before $C_0$ with a ray already past the cut, by the backwards exterior barrier and strict transversality. The two starting points have transported coordinate differences in space and time at most $R^{\alpha+O(\varepsilon)}$ by integration along their rays. They have a common past point $z$ separated by at most $R^{\alpha+O(\varepsilon)}$ in these coordinates: use the first spatial location and a time earlier than both by a large multiple of the spatial separation times the upper spatial norm comparison and inverse lapse bound, plus 1. Straight segments to the starting points are timelike by the ADM bounds. These segments are in the Schwarzschild exterior by past containment from $C_0$. In the static frame their lengths measured in the positive observer metric cost at most $R^{O(\varepsilon)}$ per unit coordinate time by the boost estimate. Thus the Euclidean chord in areal Cartesian coordinates is at most $R^{\alpha+O(\varepsilon)}$, using the uniform exterior spatial comparison. Consequently the short great-circle arc on $S_R$ joining the labels has length
$$
 0<a\le R^{\alpha+O(\varepsilon)} .
$$
The same label at different times is impossible by temporality. This common-past argument rules out remote crossovers without hypothesizing an injectivity radius near the outgoing sheet.

Parametrize that arc by $u\in[0,1]$ at speed $a$ with unit tangent $e(u)$. Interpolate $l(u)=l_1+u(l_2-l_1)$ and let $\Gamma(u)$ be the resulting points on the rays. It would be a closed spacetime loop. Put $d_0=a+|l_2-l_1|$. Its coordinate length is at most $R^{O(\varepsilon)}d_0$ by (7) and the velocity bounds. The whole ruled surface lies in a coordinate box of side at most $R^{\alpha+O(\varepsilon)}$ about the first starting point. Indeed the initial arc has that coordinate length by comparison with the static frame, and each ray has that displacement.

At the first starting point choose a covector of unit static observer norm pairing with $a e(0)+(l_2-l_1)K(0)$ to at least $c d_0$. This is possible by static orthogonality of the angular unit vector to the radial time plane and the uniform energy bound there. Extend the covector $\xi$ by parallel transport along straight coordinate segments from that point to a convex box containing the surface and the straight filling of the loop. On the box
$$
 |\xi|_{G_T}\le R^{O(\varepsilon)},\qquad
 |\nabla \xi|_{G_T}\le R^{\alpha-p+O(\varepsilon)} . \tag{8}
$$
Indeed transport along any subsegment costs at most $\exp(C\int H|\dot x|_{G_T})$ using full spacetime velocity, bounded by (6) and the size of the box. Differentiating the radial transport family produces the curvature integral with one segment velocity of size at most $R^{\alpha+O(\varepsilon)}$ and one endpoint variation of size $R^{O(\varepsilon)}$ per unit coordinate displacement. This proves (8) without bounds on coordinate Christoffel symbols.

Along the starting arc the static covariant derivatives of $e$ and $K$ per unit length have norm $O(1/R)$ (the intrinsic great-circle acceleration vanishes and the sphere second forms are $O(1/R)$). By (8), pairing $\xi$ with $a e(u)+(l_2-l_1)K(u)$ therefore differs from the initial pairing by at most $R^{2\alpha-p+O(\varepsilon)}d_0$. The same bound applies on transport along each ray by (7)–(8) and parallelism of $K$. Hence $\int_\Gamma \xi\ge c d_0/2$. But Stokes on the coordinate cone filling the loop, of parametrized area at most $C R^{O(\varepsilon)}d_0^2$, gives
$$
 \left|\int_\Gamma\xi\right|\le R^{\alpha-p+O(\varepsilon)}d_0^2=o(d_0).
$$
Here $d_0\le R^{\alpha+O(\varepsilon)}$ and $2\alpha<p$. This contradiction also applies to arbitrarily small label separation, since the error is relative to $d_0$.

## 5. End of the affine test

An embedded sheet up to a common affine increment alone would leave a loophole. A longer ray from a different label might arrive before its terminal cut in the chosen time foliation. We construct a common spacelike terminal section within a slightly longer embedded sheet. All estimates of §§3–4 hold with $\alpha$ there replaced by $\beta=1/100$ because $2\beta<p$. Use this longer sheet for the rest of the proof.

**Tilt at the round cut.** We first show
$$
 |T-T_{\rm st}|_{G_{\rm st}}\le R^{-1/3+O(\varepsilon)}
 \quad\text{on } S_R. \tag{8a}
$$
Fix $p_0\in S_R$ and $s=t(p_0)$. On $\Sigma_s$ the exterior part is a static graph $w=W_s(X)$ over $r\ge f_s(\omega)$ with $X=r\omega$. Indeed each static line reaches $t=s$ before or on $C_0$ exactly when the value of $t$ on that cone at its radius is at least $s$. Along each outgoing ray this value increases strictly from 0 to infinity. We have $f_s(\omega_0)=R$ and $|\partial_\omega f_s|\le R^{1+O(\varepsilon)}$ in round norm. To see the derivative estimate, the radii of the $t=s$ cut are between $R^{1-O(\varepsilon)}$ and $R^{1+O(\varepsilon)}$ up to data factors by §3. The angular derivatives of $t$ along the cone are bounded by $C r b/n$, and the derivative along an outgoing radial generator in radius parametrization is at least $c/(nb)$ by the boost comparison. These bounds give the estimate by implicit differentiation. The lapse lower bound and finite boost also give the stated polynomial comparisons for the radii by integrating $dt/dr$ along the rays, bounded above by $C(1+t)^{C\varepsilon}$ and below by $c(1+t)^{-C\varepsilon}$.

The domain of the graph therefore contains an infinite solid Euclidean cone of rays from $X_0=R\omega_0$ making angle at most $c R^{-C\varepsilon}$ with $\omega_0$ for a sufficiently large numerical exponent and small data constant. In fact after distance $l$ their radius increases by at least $l/2$ and their angular change is at most $C\min(l/R,1)$ times the aperture. The physical volume on the graph is bounded below by $R^{-O(\varepsilon)}dX$ up to a data factor (the graph volume density relative to the static spatial volume is $1/b$). The static graph slope is bounded by spacelikeness and the exterior static metric bounds. Thus
$$
 \int_{\rm cone}|k|^2\,dX\le R^{O(\varepsilon)},\qquad
 |\partial_X (T-T_{\rm st})|\le R^{O(\varepsilon)}(|k|+r^{-2})
$$
in static Cartesian components along the graph. The first estimate uses the mass bound on $\int n|k|^2$ and the late lower lapse bound. The second uses $\nabla_Y T=-k^\sharp(Y)$ for tangential $Y$, the boost bound and the $O_m(r^{-2})$ static connection. At fixed $s$ the difference tends to zero at infinity: the static lines to that slice have bounded static time for fixed $s$, and the differential boost estimate in §3 with the spatially decaying derivative on this compact strip gives $b\to1$.

Integrate the derivative to infinity on these rays and average over directions in the cone. Up to distance $a=R^{2/3}$ use $\sup|k|\le C/s$ and $s\ge cR$. Beyond that distance use Cauchy-Schwarz with polar volume $l^2\,dl\,d\omega'$ and $\int_a^\infty l^{-2}dl=1/a$. The inverse aperture costs at most $R^{O(\varepsilon)}$. The connection part integrates to $O_m(1/R)$ before these losses. This gives (8a).

**Synchronizing without changing the affine normalization.** On $S_R$ the static angular directions have zero static time component. By (8a), $dt=-T^\flat/n$ gives for any two points
$$
 |\Delta t|\le R^{-1/3+O(\varepsilon)}|\Delta X| .
$$
Here the short sphere distance is comparable to the chord. For nearby pairs we need a comparison of the two spatial chords. If $|\Delta x|\ge R^{9/10}$ it suffices for the desired small slope to use $|\Delta X|\le2R$ directly, with an extra loss $R^{1/10}$; we prove $|\Delta X|\le R^{O(\varepsilon)}|\Delta x|$ for $|\Delta x|< R^{9/10}$. The round cut is acausal by backwards containment and static temporality. A straight coordinate segment would be timelike for $|\Delta t|>C R^{C\varepsilon}|\Delta x|$ on the time range considered, which proves the reverse bound on $|\Delta t|$ in terms of $|\Delta x|$. Use a common past point as in §4, this time with the time offset from the earlier point equal to $C R^{C\varepsilon}|\Delta x|$, without the additive 1. This is $o(R)$ and therefore stays at late times. Both timelike segments lie in the exterior, giving the claimed comparison for these pairs. Thus altogether the time on the projected sphere is a single-valued function of $x$ with Lipschitz constant at most $R^{-7/30+O(\varepsilon)}$. Injectivity of projection follows also directly by acausality.

Write $m_R=\min_{S_R}t\ge cR$. Extend $t-m_R$ from this spatial projection with the same Lipschitz constant by the McShane formula, truncate to its range $[0,O(R^{2/3+O(\varepsilon)})]$, and smooth by Euclidean convolution at unit scale to get $F(x)$ with error below 1 on the cut and no increase of Lipschitz constant. Choose $\chi(t)$ increasing from 0 to 1 between $m_R/4$ and $m_R/2$ with $|\chi'|\le C/m_R$. Use
$$
 \bar t=t-\chi(t)F(x).
$$
Up to time $3\max_{S_R}t$, the derivative along future causal curves of $t$-speed 1 lies in $[1/2,2]$ for large $R$, by the spatial speed bound and the above negative power. The new slices through the range needed are smooth spacelike graphs on all of $\mathbb R^3$ and Cauchy between the initial and terminal slices, since each past causal path reaches $t=0$ and the shift in time is bounded. On $S_R$, $|\bar t-m_R|\le1$.

The common terminal level $\bar t=m_R+R^{1/200}$ is reached by every incoming ray strictly after increment $R^{1/1000}$ and strictly before $R^{1/100}$. Indeed $d\bar t/d\lambda$ lies between $c R^{-C\varepsilon}$ and $C R^{C\varepsilon}$ on the extra portion. Take $\varepsilon$ small enough for the exponent gaps, simultaneously with all previous choices. There are only finitely many strict inequalities to meet, all true at zero loss.

**Barrier.** The embedded null sheet now has full sections by the temporal function from the initial sphere to this terminal level. The sections are embedded spheres by transversality and compactness. They bound the bounded sides continuously by smooth isotopy. The generator is on the inward branch initially and remains so. In local defining functions negative on the bounded side, the conormal is nonnegative on future causal vectors on the sheet. The minimum at unit time speed is bounded below by minus a constant times the absolute defining function nearby by smoothness. Hence past causal paths from the bounded interior stay inside back to the initial ball. Conversely a smooth future causal field of unit time speed extending the generator velocity on the sheet can be obtained by extending its unit spatial direction in collars and interpolating to the normalized timelike normal outside by convexity. Its trajectories preserve the two sides by uniqueness and reach time zero backwards. Thus every exterior point has a past path to the initial exterior. This identifies the actual dependence boundary throughout the interval, including the absence of extra generators. The strict terminal margin proves the claimed affine test.

## Scope and possible failure modes

The argument does not use a conformal boundary. It takes the initial normalization of Christodoulou, *On the global initial value problem and the issue of singularities*, A26, and fixes one $B_0$ throughout. For Minkowski the construction reduces to ordinary concentric balls. It is important that the exponent in (5) is strictly positive, that the limit on $P$ is small, and that the initial end is exactly Schwarzschild. A generic weighted perturbation spoils the last property. The time assumption, if imposed on a global foliation, also precludes trapped-surface singularities by future null completeness and the Penrose theorem. This does not prove instability of naked singularities in general, density, or that there are nonflat large solutions satisfying the criterion. Its conclusion is a sufficient-condition theorem for the full affine test. The strongest unconditional case for external novelty may instead be the finite-time obstruction of QuantitativeMaximal.md.
