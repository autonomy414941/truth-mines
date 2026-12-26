# The exterior affine theorem for nonstationary asymptotically flat ends

Paper proof. This replaces the exact Schwarzschild hypothesis in ExteriorAffine.md by differentiated decay of the initial data. The exterior deformation, lapse and alternative energy hypotheses there remain. This is not a density or genericity argument.

## Result

Use all conventions and hypotheses of the theorem of ExteriorAffine.md, **except** for the exact initial end. In its place assume, in the initial coordinates before normal transport, for some $\gamma_0>0$,
$$
 g_{ij}=(1+m_0/r)\delta_{ij}+O_{40}(r^{-1-\gamma_0}),\qquad
 k_{ij}=O_{39}(r^{-2-\gamma_0}). \tag{A}
$$
The subscript means an extra inverse power for each indicated spatial derivative. Here $m_0$ is the coefficient in the harmonic-coordinate convention, twice the usual ADM mass. No smallness on the original data is required. In particular (A) includes smooth strongly asymptotically flat ends with sufficiently many decaying derivatives, and allows angular dependence and nonzero second form arbitrarily far out. It imposes a rest-frame condition and is stronger than general AF decay.

**Theorem.** The same Christodoulou A26 conclusion holds, with one fixed bounded initial domain $B_0$ and a sequence of larger bounded domains. For positive mass all these domains can be taken to be initial coordinate balls. For $s$ as in ExteriorAffine.md one can achieve affine length at least $s^{1/16}$ after the reference intersection in the original $T-N$ normalization. The threshold in the divergent-integral alternative can depend on $\gamma_0$ as well. In particular the finite-integral alternative requires no late curvature-energy bound. The result has the smooth one-ended trapped examples of ExteriorAffine.md §6. The proof does not assume a late-time stationary exterior or an optical foliation extending inward beyond the reference cone.

We give the construction of the part previously obtained from Schwarzschild, and check each change in the rest of the argument. In particular the small-data solution below is **only** used on a past-saturated region of the original maximal development. Nothing is transferred from the auxiliary interior through the outgoing boundary.

## 1. A harmonic comparison development at the initial end

First suppose $m_0>0$. Fix $\gamma=\min(1/3,\gamma_0/2)$ and choose $0<\delta<\min(1/100,\gamma/10)$. Change length units by a sufficiently large constant $A$. In the rescaled coordinates $Y=x/A$ the data components become $g(AY),A k(AY)$, with mass coefficient $m_0/A=\mu$. We use the obstruction-free gluing of [Mao–Oh–Tao, arXiv:2308.13031, Theorem 1.7 and Remark 1.9](https://arxiv.org/abs/2308.13031) with flat interior on $A_1$ and the scaled data on $A_{32}$, where $A_j=\{j<|Y|<2j\}$. For example use Sobolev exponent 30 and $\Gamma=2$ there. In their charge normalization, (1.4)–(1.8),
$$
 \Delta E=4\pi\mu+O(A^{-1-\gamma_0}),\qquad
 |\Delta P|+|\Delta C|+|\Delta J|=O(A^{-1-\gamma_0}).
$$
Indeed the radial leading term contributes zero to the center flux by oddness. The annulus is fixed, so multiplication by the rotation and center coordinates costs only a constant. The squared Sobolev perturbation is $O(A^{-2})$. This verifies **all** (1.15)–(1.19), including the small charge ratios. The theorem gives vacuum data on the joining annulus with $H^{30}\times H^{29}$ perturbation $O(A^{-1/2})$. Use the smooth-input persistence of regularity of Remark 1.9, or just the finite high regularity on the auxiliary interior for the finitely many estimates below. Keep the original scaled data for $r=|Y|>32$ and the flat data inside 1, using the overlap equalities.

Apply [Lindblad–Rodnianski, arXiv:math/0411109, Theorem 1.1 and (2.3)–(2.5)](https://arxiv.org/abs/math/0411109) with zero scalar field. The weighted initial norm (1.9), say for $N=16$, tends to zero. On the fixed bounded part this follows from the preceding Sobolev bound and cutoff mass term, and in the tail the squared radial integrals after subtracting the leading mass are bounded by a constant times
$$
 A^{-2-2\gamma_0}\int_{32}^\infty r^{-1-2(\gamma_0-\gamma)}\,dr .
$$
The mass is $O(A^{-1})$ and can in particular be bounded by the square of a smallness parameter of size $C A^{-1/2}$. In the resulting wave coordinates $(w,Y)$ the initial normal has zero shift. We use [Lindblad, arXiv:1606.01591, Propositions 12 and 13, (2.1), (2.3)–(2.4)](https://arxiv.org/abs/1606.01591) for the vacuum solution. Increase $A$ so all small exponents $C_N\epsilon$ in these estimates are below $\delta$. Here $w$ denotes auxiliary harmonic time, while $t$ throughout denotes the prescribed Cauchy time in the original problem.

The following consequences are sufficient. Put $r_*=r+\mu\log r$, write $\eta_{\rm M}$ for Minkowski and $q=r-w$. On $r$ large, $0\le w\le 3r/2$, for the Cartesian components of the comparison metric,
$$
 |\mathbf g-\eta_{\rm M}|\le C r^{-1+\delta},\qquad
 |\partial\mathbf g|\le C r^{-1+\delta}(1+|q|)^{-1}. \tag{B}
$$
The bounds persist under two angular differentiations at fixed $w,r$ and the second bound holds for a further fixed number (at most two) of ordinary derivatives of $\partial\mathbf g$. This uses the rotations and translations in (2.1), accounting also for the stationary mass term there. On $w\le r_*$ the contraction
$$
 \mathbf g^{-1}(dw-dr_*,dw-dr_*)=O(r^{-1-2\delta}) \tag{C}
$$
and its derivatives up to order two in $(w,\omega)$ obey the same bound. Indeed in the inverse metric the leading mass correction is $-\mu r^{-1}\delta^{\alpha\beta}$ in this region. It cancels the $2\mu/r$ from $-1+(1+\mu/r)^2$. The remaining $LL$ component of the inverse perturbation has the improved wave-coordinate decay (2.4), using $q_-\le \mu\log r$ and (2.1) away from the cone where $w$ is small compared with $r$. More explicitly for $w\le r/2$ use $q_+\ge r/2$ in (2.1) on the mass-subtracted part, and for $r/2\le w\le r_*$ use $r^{-1-\gamma+\delta}+C r^{-2+\delta}(1+\log r)$ from (2.4). The change from $dr$ to $dr_*$ in the perturbation costs $O(r^{-2+\delta})$. Rotations of the contracted scalar and time translations are included in the improved estimate. This is where a bound on generic Cartesian components alone would be insufficient.

We work in these fixed rescaled length units in the construction. Rescaling both time and length leaves the integral of $H$ invariant and the hypothesis $H\le K/t$ unchanged. It changes the growing tube by fixed factors at late times. Use the actual rescaled tube, whose radius is increasing and comparable to $(1+t)^{3/4}$. The terms of $B$ change by fixed powers of the fixed scale, preserving the hypotheses. Conversion of the final affine bound is discussed below.


## 2. An outgoing reference sphere with its entire smooth cone

Choose $r_b$ large, $Q=r_*(r_b)$. Seek the null graph $w=W(r,\omega)$ from the initial coordinate sphere $r=r_b$, $W(r_b,\omega)=0$, on $r\ge r_b$. The equation is
$$
 \mathbf g^{-1}(dw-W_r dr-p_A d\omega^A,dw-W_r dr-p_A d\omega^A)=0,\qquad
 p=d_\omega W .
$$
Here $dw$ denotes the coordinate differential and the metric is evaluated at the graph. Solve on the positive branch for $W_r=r_*'+F(r,\omega,W,p)$. For $|p|\le1$, $|W-r_*+Q|\le1$ and $W\ge0$,
$$
 \|F(r,\cdot)\|_{C^2_{\omega,w,p}}\le C r^{-1-2\delta}. \tag{D}
$$
Use finitely many regular angular charts with uniform bounds on smaller charts. In fact at $p=0$ the residual is (C), and the derivative of the quadratic in $W_r$ is bounded away from zero. A linear $p$ term costs $O(r^{-2+\delta})$ since the flat radial-angular and time-angular inverse components vanish, and a quadratic term costs $O(r^{-2})$ by the sphere scale. The same bounds hold after the indicated differentiations, including the effect of inversion of the quadratic by the implicit function theorem.

For clarity the characteristics for an equation $U_r=P(r,\omega,U,p)$ satisfy
$$
 \omega'=-P_p,\qquad U'=P-p\cdot P_p,\qquad p'=P_\omega+P_U p . \tag{E}
$$
Start with the constant initial value and $p=0$. By (D) the changes of angle, $U-r_*+Q$, and $p$ are all $O(r_b^{-2\delta})$, and $U$ increases. The first derivatives of this flow in initial angle have the corresponding closeness to the derivatives of the unperturbed flow, by the integrable bound for the linearized coefficients in (D). Thus the angular map is a diffeomorphism throughout, by local invertibility and degree one, and these estimates close the bootstrap. The usual characteristic identity $p=d_\omega U$ follows by differentiating (E) in the labels. The graph is smooth on each finite annulus and
$$
 W=r_*-Q+O_{C^2_\omega}(1),\quad W_r=1+O(r^{-1}),\qquad
 |\partial_\omega W_r|+|W_{rr}|\le C r^{-1+\delta}. \tag{F}
$$
For the last derivative use (B) in the implicit equation. Smoothness to the initial edge follows using local existence slightly across it if needed.

The outgoing generators are future complete. For $\varphi=w-W$ the field $L=-\mathbf g^{-1}d\varphi$ is future null on the graph, with $dr(L)$ uniformly positive and bounded. Off the graph extend by the same formula. The nonaffinity along the graph is bounded in absolute value by $\frac12|\partial_w(\mathbf g^{-1}(d\varphi,d\varphi))|$, by the gradient identity and vanishing of the scalar on the graph. This is $O(r^{-1-2\delta})$ by (C), (D) and the expansion in angular terms used there. It is integrable in $r$. Thus affine and radial speeds are uniformly comparable.

Let $\mathcal S$ be the closed region $r\ge r_b,\ 0\le w\le W(r,\omega)$. The null conormal $d\varphi$ is nonnegative on future causal directions on its upper sheet $C_0$, and $w$ is temporal. The local differential inequality for a defining function (normalize vectors by $dw=1$ and use smoothness) prevents past curves from leaving $\mathcal S$ through that sheet. A backwards path must reach $w=0$ in the initial exterior by (B), since $w$ is bounded on the path and speeds are bounded. This proves containment in the domain of dependence of the open initial exterior $r>32$, including a margin at the rim. The initial-subset maximality argument in ExteriorAffine.md §1 therefore identifies $\mathcal S$ inside the **original** maximal development. All causal pasts down to the initial slice are the same there. In particular the auxiliary interior data will no longer be used.

A sequence in $\mathcal S$ escaping to infinity in $r$ cannot accumulate in the original development. The vertical lines $Y=\mathrm{constant}$ are timelike, so a compact initial shadow of a point to the future of a putative limit would contain escaping initial points. Thus $\mathcal S$ is closed in the future of the slice. The complete outgoing generators run through all Cauchy times, their sections being compact embedded spheres. On each time slice the section of $\mathcal S$ has exactly this boundary, is locally one-sided, and contains the end. For the last assertion the piece of $C_0$ up to any fixed $t$ is compact by the generator flow. Normal lines with sufficiently far initial labels cannot meet it on that strip and hence stay in $\mathcal S$. Separation by the sphere now shows that the section is connected and is precisely the unbounded side with its boundary. As in ExteriorAffine.md §1, backwards containment and a field extending the generator directions give $C_0=\partial J^+(B_0)$ above the initial slice, with $B_0$ the ball bounded by $r=r_b$.

## 3. Comparison with the given foliation

The main difference from a static end is that (B) is not integrable by simply taking the spatial supremum on all of $\mathcal S$. We use the timelike deficit of the normal lines. Write $T_w=(-\mathbf g_{00})^{-1/2}\partial_w$ and $b=-\mathbf g(T,T_w)$. On $\mathcal S\cap X$ follow a normal line towards the past. It stays in both regions. Its initial boost is uniformly bounded. Along the forward portion with parameters $t,w$,
$$
 dw/dt\asymp n b,\qquad
 \left|\frac{d\log b}{dt}\right|\le C n H+
 C|\partial\mathbf g|\frac{dw}{dt}. \tag{G}
$$
Indeed covariant derivatives of $T_w$ in the coordinate frame are bounded by $C|\partial\mathbf g|$. Both coordinate components of $T$ and its positive observer norm relative to $T_w$ cost at most $C b$.

First use the all-time bound $\int_1^t H\le C_{\rm data}+\eta\log(2+t)$, as in ExteriorAffine.md §1. Compact-strip full-slice bounds control the early part. Since $w\ge c_{\rm data}t$, bootstrap
$$
 b\le B_0'(1+w)^{C_2\eta}
$$
with $C_2$ large relative to the coefficient of $\eta$ in (G) and $B_0'$ a fixed sufficiently large data constant chosen before enlarging $r_b$. This is possible since the harmonic comparison development has been fixed, and the normal and lapse bounds on $X$ are independent of the reference ball. By (B) and $r\gtrsim r_b+w$ on $\mathcal S$, for sufficiently small $\eta$ and large $r_b$ the metric perturbation is much smaller than $b^{-2}$. Timelike normalization now gives
$$
 |dY/dw|\le1-c b^{-2},\qquad d(w-r_*)/dw\ge c' b^{-2}.
$$
The latter uses $\mu/r\ll b^{-2}$. In particular $y=w-r$ increases at rate at least $c b^{-2}$. As $r\ge c(r_b+|y|)$, substitution in (B) gives
$$
 \int|\partial\mathbf g|\,dw
 \le C(B_0')^2\int_{\mathbb R}
    \frac{(r_b+|y|)^{-1+\delta+2C_2\eta}}{1+|y|}\,dy=o_{r_b\to\infty}(1).
$$
This closes the bootstrap using (G), uniformly in the endpoint. For example $w\ge c_{\rm data}t$ follows by the late lower lapse and the compact-strip minimum beforehand. Thus (G) also gives $b\le C_{\rm data}(1+t)^{C\eta}$, and on the selected range $t\le R^2$ it gives $b\le s^{O(\eta)}$ by (2) of ExteriorAffine.md.

Integrating the lower bound on $d(w-r_*)/dt$ gives $|x|\ge c_{\rm data}t^{1-C\eta}$ on $\mathcal S\cap X_t$, since $w-r_*$ is bounded above there by (F) and the initial $Y$ equals the rescaled label. There is no intersection of the transported-coordinate tube $|x|=a(1+t)^{3/4}$ (with the rescaled convention of §1) with $\mathcal S$ at large times. Connectedness puts the full late section in $X_t$. On the selected range $|x|\ge c t s^{-O(\eta)}$ there. Along vertical timelike lines in $\mathcal S$, $dt/dw=\sqrt{-\mathbf g_{00}}\, b/n$. Consequently at cuts with $w\asymp R$ we have $cR\le t\le R s^{O(\eta)}$, stopping first at $R^2$ as in the earlier proof. Also every future causal direction in $\mathcal S$ in this range has $dt/dw\le C b/n$ and $|dY/dw|\le C$. The comparisons are in the given foliation, not the gauge of the small-data interior.


## 4. An incoming graph up to the crossing

Take the larger initial coordinate sphere $r=2R$ and construct the incoming null graph $w=V(r,\omega)$ from $V(2R,\cdot)=0$ down to $r=9R/10$. It is convenient to solve it first in the comparison development and use it only through the first crossing. On the negative branch write $V_r=P=-1+F_-$, $p=d_\omega V$. Then
$$
 V=2R-r+O_{C^2_\omega}(R^\delta),\quad
 V_r=-1+O(R^{-1+\delta}),\quad
 |\partial_\omega V_r|=O(R^{-1+3\delta}),\quad
 |V_{rr}|=O(R^{-1+2\delta}). \tag{H}
$$
We include the estimates because incoming curvature is not uniformly integrable with a full angular Jacobi lever arm in the unscaled comparison chart.

Bootstrap $|p|+|\partial_\omega^2 V|\le R^{2\delta}$ in smooth angular charts and $0\le w\le3r/2$. Holding the other arguments of $P$ fixed, put $\Gamma=C R^{-1+\delta}/(1+|r-w|)$. Expansion of the null quadratic as in §2, now using (B) instead of (C), gives
$$
 \begin{split}
 |F_-|+|P_\omega|+|P_{\omega\omega}|&\le C R^{-1+\delta},\\
 |P_w|+|P_{\omega w}|+|P_{ww}|+|P_r|&\le C\Gamma,\\
 |P_p|+|P_{p\omega}|&\le C R^{-2+2\delta},\qquad
 |P_{pp}|\le C R^{-2},\qquad |P_{pw}|\le C\Gamma/R .
 \end{split} \tag{I}
$$
For example angular strictly quadratic terms carry $r^{-2}|p|^2$, while a mixed angular term has one $r^{-1}|p|$ and a factor $\mathbf g-\eta_{\rm M}$. A $w$ derivative differentiates a metric coefficient, and a radial derivative of the inverse sphere factors is even smaller. The derivative of the implicit quadratic in the unknown radial slope is uniformly separated from zero. Along (E), $dw/dr=-1+O(R^{-1+\delta})$ so $r-w$ changes at speed at least 1 and $\int\Gamma\,|dr|\le C R^{-1+\delta}\log R$. Integration of the first-order equations gives $|p|+|V-2R+r|\le C R^\delta$. The angular drift is at most $C R^{-1+2\delta}$.

For the Hessian $D=\partial_\omega^2 V$, differentiate the graph equation twice and follow (E). The transported term $P_p\partial_\omega D$ cancels. In chart components,
$$
 \left|\frac{dD}{dr}\right|
 \le C\left[R^{-1+\delta}+\Gamma(|p|+|p|^2)
 +(R^{-2+2\delta}+\Gamma+\Gamma|p|/R)|D|+R^{-2}|D|^2\right].
$$
Integration under the bootstrap thus gives $|D|\le C R^\delta$. The angular map remains a diffeomorphism. Indeed the spatial-angular derivative of its velocity on the graph is bounded by $C(R^{-2+2\delta}+\Gamma |p|/R+R^{-2}|D|)$ with small integral along every characteristic. This bounds the derivative and inverse derivative of the angular flow up to any proposed first loss of a smooth graph. The small angular displacement allows fixed charts for the estimates. Thus continuation from the initial sphere covers the full stated annulus and $w\le3r/2$ improves. The mixed and second radial derivatives in (H) follow by differentiating $V_r=P$. All comparisons are uniform for large $R$.

For each angle the equation $W=V$ has a unique root $\rho_R(\omega)$ near $R$, by (F) and (H). Write $w_R=W(\rho_R,\omega)$. In particular
$$
 \|\rho_R-R\|_{C^2_\omega}+\|w_R-R\|_{C^2_\omega}\le C R^{2\delta}. \tag{J}
$$
The harmless mass logarithm is included in this bound. Implicit differentiation uses $W_r-V_r\ge1$ there, with the largest second-order radial error bounded by $C R^{-1+2\delta}(R^\delta)^2$. The intersection $S_R$ is transverse. Every incoming generator meets it exactly once. Indeed it starts with $w-W<0$, has strictly decreasing $r$, the sign is positive on the last radius of the auxiliary annulus, and at each zero the future derivative of $w-W$ is strictly positive by the opposing branches. Running the same argument backwards gives the full parametrization by the intersection sphere. The map between labels is smooth and invertible by transversality and the graph flow.

Through the intersection the incoming graph is an embedded null hypersurface with no focal points and lies in the part of the original development already identified. It is on the true boundary from the larger ball. To check this, its points are reached from the initial rim. A timelike path from the initial exterior to such a point stays in $\mathcal S$ by past containment and would have to cross $r=2R$ at positive $w$. In the annular strip $9R/10\le r\le 2R$ a future timelike path cannot go from $w-V>0$ to $w-V\le0$ by the null graph barrier, since $d(w-V)$ is strictly positive on timelike future directions at its zeros. The lower edge is inaccessible to it because $W<V$ there. This excludes timelike shortcuts, using the last entry through $2R$. The same argument applies to an initial point on the rim, since a timelike path initially enters the positive side of the graph or first exits outward. The boundary characterization at the end of §5 of ExteriorAffine.md now applies.

For the tangent normalized at the initial sphere, the coordinate energy in the $T_w$ frame at the crossing is bounded above and below by positive constants. In fact $|d\log e_w/dw|\le C |\partial\mathbf g|$ on each incoming ray and the integral is $O(R^{-1+\delta}\log R)$ by (B) and (E). Instead of differentiating this conversion factor between labels, use $K=-\mathbf g^{-1}d(w-V)$ at $S_R$ as a new initial velocity for the continued rays. Its conversion factor and reciprocal are uniformly bounded. It is orthogonal to the cut. Its covariant derivative per unit angular arclength in the comparison frame is $O(R^{-1+4\delta})$ by (B), (H) and (J). For example angular components of the differential of $V$ as Cartesian covectors cost $r^{-1}|\partial_\omega V|$ and variations of radial coefficients use $V_{rr}$ and $V_{r\omega}/r$. Along the image of a great-circle arc of the parameter sphere the covariant derivative of its unit tangent has the same bound, by (J) and the connection estimate. The angular arclength here is induced spacelike arclength, uniformly comparable to $R$ times the round parameter arclength. Affine durations to $S_R$ need not be constant in the labels. At any point after the cut the change to a new initial parameter and scaling on each label is a locally invertible triangular parameter change, so it preserves immersion and the test for focal points.


## 5. Crossing and the full affine test

Use the same scales (2) in ExteriorAffine.md and its §§2–3 without change. They require a smooth outward null $C_0$ met at most once by normal lines, coverage and comparisons as in §3 here, and the hypotheses on $X_t$. They use no stationarity. Thus the uniform curvature estimate (11) holds on a sufficiently thick region beyond the reference sheet. The bound on displacement, control on the whole coordinate box, parallel-transport estimates and focal-point argument in §§4–5 there hold with the initial derivative error $C s^\beta/R$ replaced by $C s^\beta R^{-1+4\delta}$ in (12). This error still tends to zero after all finite small exponent losses. Constants in the estimates are allowed to depend on the fixed comparison development.

We check a specific change essential for excluding global crossovers. The time spread of $S_R$ in $w$ is not assumed less than the target affine duration. By (J), for any two points $p,p'\in S_R$ with Euclidean $Y$-chord $d$,
$$
 |w(p)-w(p')|\le C R^{-1+2\delta}d . \tag{K}
$$
Indeed $\rho_R\asymp R$ gives a lower bound for the chord by $cR$ times the angular chord, and arc and chord on the unit sphere are comparable. The past shift in ExteriorAffine.md §4 again moves a competing causal path into $\mathcal S$ and so rules out an excursion through the uncontrolled interior. The shifted start has $w$ at least $w(p)-s^{3/40+O(\eta)}$ and the shifted end is timelike before $p'$. Using the backward normal segment at $p$, the shifted path and the timelike segment to $p'$ gives
$$
 d\le C\big(s^{3/40+O(\eta)}+|w(p)-w(p')|\big).
$$
All three segments here are in $\mathcal S$, where $|dY/dw|\le C$. Absorb (K) to obtain $d\le s^{3/40+O(\eta)}$. Now $dt/dw\le C b/n$ on the shifted path gives the same bound for the original elapsed time after restoring the endpoint shifts. Both competitors therefore have increments below $s^{1/8}$ in the $K$ parametrization. The connecting short angular arc on $S_R$ has length at most $C d$.

The closed-loop and Stokes argument in §5 of that proof uses only these bounds, the initial angle and velocity derivative estimates, and uniform positive separation of the unit angular tangent from the incoming null velocity in an observer frame. The last follows from spacelike unit length, near-round geometry and the bounded positive comparison energy of $K$. This proves absence of crossovers with one increment at most $s^{1/16}$ and, as there, proves membership in the actual dependence boundary. To absorb the fixed conversion factors in the physical affine lengths one can use $s^{1/15}$ in place of $s^{1/16}$ throughout the short-ray argument, since $1/15<3/40<1/8$. The fixed rescaling of $s$ and of the length unit, and the uniformly bounded velocity conversions in §4, then give the stated $s^{1/16}$ at all sufficiently large original times. The chosen balls are from the original initial slice. There is no choice of a new $B_0$ as $s$ grows.

## 6. The zero-mass case

The positive mass theorem excludes $m_0<0$ and its rigidity for complete vacuum data gives a spacelike isometric realization with the given second form in Minkowski space at $m_0=0$. The spatial projection onto a fixed inertial hyperplane expands lengths relative to the induced metric. Completeness and lifting finite segments therefore make this local diffeomorphism a covering of the entire hyperplane and hence a diffeomorphism. The normal on the initial slice tends to a single future timelike unit vector. Indeed its derivative into the unit hyperboloid has norm bounded by $|k|$ in induced length. Integral decay along radial lines gives hyperbolic distance $O(r^{-1-\gamma_0})$ from the ray limit, and paths on coordinate spheres of length $O(r)$ show the limits agree. In a rest frame for this limit the slope of the resulting entire graph $w=f(Y)$ is uniformly below 1 and tends to zero. The graph is Cauchy in Minkowski by the uniform slope bound. The Minkowski development fills the maximal one, for instance by completeness of its timelike geodesics at any putative first exit.

To see the affine test directly take the reference initial cut $|Y|-f(Y)=Q$ for fixed large $Q$ and incoming initial cuts $|Y|+f(Y)=D$ with $D\to\infty$. They are smooth radial graphs by the slope bound. Their null surfaces are the ordinary flat cones $|Y|-w=Q$ and $|Y|+w=D$. They are the corresponding boundaries by the flat speed inequality, and intersect at $|Y|=(Q+D)/2$. Before the incoming apex there are no cuts. Normalization at the original initial surface changes affine duration by uniformly bounded factors, so the required lengths diverge. These are domains in the initial slice, as required by A26.

## Audit

The comparison argument uses (A) to solve the charge inequalities with flat interior and to obtain the improved outgoing contraction (C), and uses only a past-saturated portion of that small solution. If $k$ has a general order $r^{-2}$ momentum term, neither the harmonic data reduction used here nor (C) has been justified by this proof. If the late exterior hypotheses fail, smallness after gluing does not help beyond the reference boundary. In particular the original interior is **not** asserted to be close to that of a dispersive solution. Neither openness nor density of the evolving conditions in a constraint topology is proved here. This is a paper argument for review with major published dependencies, not a machine proof.
