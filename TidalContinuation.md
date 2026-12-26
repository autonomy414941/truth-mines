# Recovering a regular observer from timelike geodesics through caustics

Paper argument supplement to TransportedCurvature.md. No machine verification. This version of the criterion has no prescribed observer away from the base and uses cancellations in a signed integral of the tidal matrix. We use auxiliary geodesic test particles with no stress tensor in Einstein's equations.

## Statement

Take the same vacuum development and causal shrinking window with the same geometric bounds and base conditions, but **omit** the observer and budget hypotheses entirely. Fix any $E_0>1$. Follow all future unit timelike geodesics from the closed base with $-g(V,T)\le E_0$ initially, only while in the window before first exit. Here $T$ is the slice normal and $V$ the geodesic velocity. Assume

1. The observed energies $-g(V,T)$ on these segments have a common finite upper bound $B$.
2. In a parallel orthonormal frame comoving with each ray let $\mathcal R(s)$ be the symmetric three by three tidal matrix in the Jacobi equation $J''=\mathcal R J$ on the perpendicular space. Set $A(s)=\int_0^s\mathcal R(v)\,dv$, with proper time from the base. For some measurable $a\ge0$,
$$
 \|A(s)\|\le a(t(s)),\qquad
 \int_{-R}^0\big(a(t)+(-t)a(t)^2\big)\,dt<\infty. \tag{T}
$$

Then the whole window tends to one interior point of the original maximal development. In particular **(T) follows from** $\int_{-R}^0(-t)\max_{D_t}|\mathrm{Rm}|_{G_T}\,dt<\infty$ under the energy bound. The theorem uses no spatial or time derivative estimate on $T$ and no injectivity radius of the exponential map. A sufficient one-sided replacement for assumption 1 is given below.

## Proof

On each compact time strip every final future unit velocity can be integrated backwards to the base. Outflow implies past containment by comparing the defining function with its boundary value, using local Lipschitz dependence of the causal velocity ellipsoid in time parametrization. A strictly timelike ray from a point above the base reaches the base interior, even starting on the mantle. Energy stays finite over compact strips from the geodesic equation for $\log(-g(V,T))$ in coordinate time. Thus the backwards hit map is smooth, including locally at the mantle by smooth ODE dependence and transversality at the base.

**Uniform position estimates and a derivative estimate.** Along any ray of the specified family $ds/dt$ is bounded above and below. Include the parallel velocity component by appending a zero row and column to $\mathcal R,A$. For every Jacobi field put $X=J'-AJ$ so that
$$
 J'=AJ+X,\qquad X'=-AX-A^2J.
$$
With $D=|J(0)|+|J'(0)|$ and constants depending on the budget and window,
$$
 |X(s)|\le C\Big(D+\int_0^s |A|^2 |J|\,dv\Big),
 \quad
 |J(s)|\le C D+C\int_0^s (|A(v)|+(s-v)|A(v)|^2)|J(v)|\,dv .
$$
The second follows by integration and Fubini since $s$ is bounded. As $s-v\le C(-t(v))$, Gronwall gives uniformly
$$
 |J(s)|\le C D,\qquad |J'(s)|\le C D\,h(t(s)),\qquad
 h(t)=1+a(t)+\int_{-R}^t a(v)^2\,dv\in L^1(dt).
$$
The last inclusion is Tonelli with weight $-v$.

The Jacobi transfer matrix on the full four components in this frame is symplectic for the ordinary coordinate Wronskian, since the boosted frame has been fixed by parallel transport, the time equation is free and the spatial tidal block symmetric. If its blocks are $P,Q,P',Q'$, inverse blocks are $Q'^{\,t},-Q^{t},-P'^{\,t},P^{t}$. Thus **a pure final velocity variation costs a uniform constant**, while a horizontal final displacement costs at most $C h(t)$. This inversion never divides by a position block. The estimates concern variation at fixed proper duration before correcting the hit time. At the base the hit correction is obtained by subtracting $V(0)\,dt(J(0))/dt(V(0))$ from the position variation. It leaves the covariant velocity variation unchanged. This costs only a bounded factor in the initial frame. The base coordinates are regular and compact and velocities bounded there. These estimates also apply to horizontal lifts of arbitrary spacetime tangent vectors at the endpoint (parallel comparison of final velocities), with the bounded final boost converting norms.

**A velocity patch at every point.** A timelike geodesic normal to the base reaches every point above it in the closed cone. Indeed the backwards normal flow of the slicing gives a positive-length timelike competitor. Maximize proper time among causal paths in the compact truncated window from the base to the point. Time parametrization, bounded coordinate speeds, closedness of the causal limit and upper semicontinuity of length give a maximizer. Locally replacing a segment by a causal geodesic in a convex neighborhood stays inside by backwards containment from its later endpoint, so the maximizer is an unbroken geodesic, timelike by positive length. Its starting point is interior by strict timelike transversality. The free endpoint first variation gives orthogonality. Uniqueness is unnecessary.

Choose smooth $0\le\phi\le1$ on the energy axis, 1 near 1 and supported below $E_0$ on $[1,\infty)$. Define $F(p,V)$ by composing $\phi$ with the base energy of the backwards ray. The hit estimates give
$$
 |d_{\rm vert}F|\le C,\qquad |d_{\rm hor}F|\le C h(t)
$$
in the hyperbolic fiber norm and the $G_T$ base norm. Off the selected energy range the derivatives vanish. On each fiber the support lies in the hyperbolic ball of radius $\operatorname{arcosh} B$ about $T$. The normal maximizer gives one value 1, so there is a hyperbolic ball of uniform positive radius with $F\ge1/2$ by the vertical derivative bound.

**Take a moment.** On the future unit mass shell use Lorentz invariant hyperbolic volume $d\mu_p$ and set
$$
 Y(p)=\int V F(p,V)\,d\mu_p(V),\qquad U=Y/\sqrt{-g(Y,Y)} .
$$
The reverse triangle inequality (or $-g(V,W)\ge1$ under the double integral) bounds the denominator below by $\int F\,d\mu_p\ge c>0$. Components are bounded relative to $T$. Differentiating by parallel identification of fibers leaves the vector factor parallel and preserves the measure, so $|\nabla Y|_{G_T}\le C h(t)$. The moment is smooth. At a side or base point extend locally using a smooth velocity cutoff identically 1 on the bounded support and vanishing outside a slightly larger ball, applying the hit map in a neighborhood of that compact family. At base rim points extend the initial energy using the chart margin. These local extensions combine by a partition of unity followed by unit normalization. Thus $U$ has bounded boost and $|\nabla U|_{G_U}\le C h(t)$, which proves the claim by the integrable case of the transported test theorem.

For the curvature implication write $K(t)=\max_{D_t}|\mathrm{Rm}|_{G_T}$. Bounded boost and $ds/dt\le C$ allow $a(t)=C\int_{-R}^t K(v)\,dv$. Both $\int a$ and $\sup(-t)a(t)$ are bounded by $C\int(-v)K(v)\,dv$, giving (T).

## One-sided condition and audit

Adopt $k(X,Y)=-g(\nabla_XT,Y)$ on spatial vectors, and write $V=E(T+v)$ with $|v|_h<1$. Then
$$
 \frac{d\log E}{dt}=n k(v,v)-d n(v).
$$
Hence the integral of the slice supremum of $\max_{|v|\le1}(n k(v,v)-dn(v))$ being finite suffices for assumption 1. This condition permits large expansion. It must be tested on the **closed ball**, since testing just the sphere may miss the maximum. Algebraically take $n=1$ at a point, $k=-K h$, $|dn|_h=K>0$. The maximum over the sphere is zero but the maximum on the ball is $K/4$. Even the largest eigenvalue in the Burtscher–Grant–LeFloch matrix of arXiv:1105.0168 Prop. 2.5 is zero for this jet (diagonal block $-K I$, skew block of norm $K$). Thus controlling their function does not by pointwise comparison supply the timelike estimate. This is an algebraic warning, not a spacetime counterexample to their conjecture.

On a smooth regular nonflat end in regular coordinates the two ray conditions hold by smoothness and compactness. At a Kasner crunch the normal rays have tidal eigenvalues proportional to $\tau^{-2}$, violating (T). A signed oscillatory scalar test $\mathcal R=\tau^{-2}\sin(\tau^{-1})$ at unit time speed has bounded primitive and divergent weighted absolute integral. It distinguishes the estimates at ODE level only, with no vacuum realization asserted. This theorem does not establish (T) or bounded boosts for arbitrary visible terminal ends.
