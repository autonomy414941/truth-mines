# A thin-layer obstruction to realizing nonflat incoming Fefferman–Graham geometry

**Paper theorem.** A regular homogeneous exterior need not bound a smooth vacuum interior. We prove a quantitative obstruction at a single spacelike sphere, applicable to sequences of rescaled spheres in smooth vacuum Cauchy developments on $\mathbb R^3$. No compactness or curvature hypothesis on the whole filling is used. In particular an approach to nonflat, untwisted incoming self-similar data forces curvature or second fundamental form concentration on a very short inward normal. In the presence of an ordinary nondegenerating collar one obtains a spacetime curvature integral lower bound there.

The spinor identity used below is the boundary argument in IncomingTrapping.md §§3 and 6, based on [X. Zhang, gr-qc/0603004, (2.3)–(2.9)](https://arxiv.org/abs/gr-qc/0603004). We include the quantitative steps and the issue of short normal cut distances. For the application to actual self-similar exterior data see §5. No formation of a singularity from a smooth Cauchy slice, or assertion that a general terminal past has the indicated asymptotics, is presumed.

**Scope and precedents.** The equality mechanism has close precedents in [Reall, Theorem 2.6, (21) and Appendix A](https://arxiv.org/abs/2410.11956). On a round sphere with $y=1$ there is also the vanishing Liu–Yau mass and, directly, [Chow, Theorem 1.1](https://arxiv.org/abs/2611.19617). We make no novelty claim for round equality. The estimates of interest are quantitative, one-sided and localized. They use neither $K_h>0$ nor $y>0$. Compare the weak joins of [Rodnianski–Shlapentokh-Rothman, §1.3](https://arxiv.org/abs/1705.09674) and the characteristic regularizations of [Luk–Rodnianski, §3.1](https://arxiv.org/abs/1209.1130). The latter are not assumed to provide the complete spacelike fillings here. SharpCap.md constructs complete smooth vacuum Cauchy data attaining the powers below directly. ImpulseTrace.md treats the signed curvature in such limits.

## 1. Data and bounds

Let $B$ be a smooth spacelike vacuum three-ball with boundary $S$, with induced metric $g$, second form $k=-\mathbf g(\nabla T,\cdot)$, future normal $T$ and outward spatial unit normal $\nu$ on $S$. A sphere in a smooth Cauchy slice diffeomorphic to $\mathbb R^3$ gives such a ball on its bounded side. The curvature norm $|W|_T$ below is that of spacetime curvature in the $T$-orthonormal frame, with time reflected for the norm. Vacuum determines these components from the data, and in particular the curvature of the spacetime connection restricted to the ball is controlled by this quantity.

Assume the incoming expansion is negative. Normalize
$$
 L=a(T-\nu),\qquad \underline L=a^{-1}(T+\nu),\qquad
      \theta_L=-2,\qquad \theta_{\underline L}=2y .
$$
Write $h$ for the induced metric,
$$
      \nabla_X L= B_- X+\omega(X)L,\qquad
      \nabla_X\underline L=B_+ X-\omega(X)\underline L
$$
for tangential $X$, and use a uniformizing marking $h=R^2\sigma$ on the round unit sphere. At this normalization the reference spacetime surface is $F(A)=(-R(A),R(A)A)$ in Minkowski space. The reference $L_0=-F$ has derivative $-dF$, so its shape endomorphism is $-I$ and its normal connection is zero. Write $B_+^0$ for the shape endomorphism of the other future normal with scalar product $-2$ with $L_0$. Its trace is $2K_h$ by Gauss, where $K_h$ is intrinsic Gauss curvature. Use the paired reference normals $T_0,\nu_0$ defined by the same $a$, so $T_0-\nu_0=L_0/a$ and $T_0+\nu_0=a\underline L_0$.

The parameters $C_0<\infty$, $h_*>0$ below are fixed. Assume
$$
 \begin{aligned}
 &R+R^{-1}+a+a^{-1}\le C_0,\qquad
     \|R\|_{C^3}+\|a\|_{C^2}\le C_0,\\
 & |B_-|+|B_+|+|\omega|\le C_0,\qquad
      H=\operatorname{div}_S\nu=1/a+ay\ge h_* .
 \end{aligned}                                                       \tag{1}
$$
Use round coordinates or invariant norms. The assumptions are on the sphere only. In particular the ordinary spatial second form of $S$ is bounded, as follows by adding and subtracting the null shapes. The mean convexity assumption will be needed to exclude short normal collisions. It holds automatically near the normalized round incoming data at bounded boosts.

Define
$$
 \delta=\int_S\big(|y-K_h|+|\omega|+|\omega|^2\big)\,dA_h,\qquad
 d=\|B_-+I\|_{H^{-1}}+\|B_+-B_+^0\|_{H^{-1}} .                         \tag{2}
$$
Here the negative norm is dual to $H^1$ in the round marking. Fix $d_*>0$. Our interest is in $d\ge d_*$ with $\delta$ small. Scale the geometry to unit size before taking these quantities.

**Theorem.** Under (1), if $\delta=0$ then the cap has a flat spacetime connection and $d=0$. There are constants $A,c,\delta_0>0$ depending only on (1) and $d_*$ with the following property. If $d\ge d_*$ and $0<\delta\le\delta_0$, then some inward unit-speed spatial normal geodesic $\gamma$ has a segment $[0,b]$ minimizing from the boundary, of length $0<b\le A\delta$, on which
$$
                    \int_0^b (|W|_T+|k|^2)(\gamma(t))\,dt\ge c .     \tag{3}
$$
Consequently
$$
                 \sup_{\operatorname{dist}_g(\cdot,S)\le A\delta}
                     (|W|_T+|k|^2)\ge c/(A\delta) .                  \tag{4}
$$
There is a second assertion when the spatial inward normal collar through depth $A\delta$ is embedded, its metric uniformly comparable to $dt^2+\sigma$ in these coordinates, and $\int_0^{A\delta}|k|\,dt$ uniformly bounded along the normals. More precisely, fix $M\ge1$ and require $M^{-1}(dt^2+\sigma)\le g\le M(dt^2+\sigma)$ and $\sup_x\int_0^{A\delta}|k|(t,x)\,dt\le M$. For these prescribed bounds one may enlarge $A$ and decrease $c,\delta_0$, requiring the collar to that resulting depth. Then
$$
            \int_{\{0\le t\le A\delta\}} |W|_T^2\,d\mu_g
                                                       \ge c/\delta. \tag{5}
$$
Thus a collapse of interior injectivity radius is not a loophole in (3). In (5) there is no $k$ term on the left, but its hypotheses include collar control. This part does not require the lower bound on $H$. The sphere differentiability bounds in (1) are convenient, without any claim of optimal order.

## 2. Small boundary defect gives four almost parallel sections

Identify the tangent and normal bundles at the sphere with those of the reference by $dF$ and the prescribed normal pair. The ball is spin and the boundary has a unique spin structure. Use the spin lift of the identification, which exists by simple connectivity. Use the spacetime Dirac bundle on the cap, complex rank four. In the boundary notation of IncomingTrapping.md write $p=-k$, $P=\operatorname{tr}_S p$, $\Gamma=T\cdot\nu\cdot$, $P_\pm=(1\pm\Gamma)/2$ and
$$
             \mathscr A=\mathscr D-\tfrac12p_{\nu A}T\cdot e_A\cdot .
$$
Here $\mathscr D$ is the intrinsic surface Dirac operator with the product normal connection, and the positive spinor norms use $T$. We have $H-P=2/a$ and $(H+P)/2=ay$. Further $\omega=d\log a-p_{\nu A}e^A$ in the orthonormal dual coframe. Thus the actual and reference boundary operators differ only by a bounded Clifford multiple of $\omega$, and $(H-P)$ is exactly the same.

Let $\psi_0$ be the trace of any of a fixed orthonormal basis of constant Minkowski spinors. The reference $T_0$ is uniformly bounded in an inertial frame by (1) and the explicit reference embedding. Hence the boundary norms of these spinors and of the inverse frame are uniformly bounded. Solve the actual homogeneous Dirac–Witten equation with prescribed $\varphi=P_-\psi_0$. As in IncomingTrapping.md §3 the chiral boundary condition is elliptic self-adjoint for the homogeneous problem, and the boundary formula with $H-P>0$ excludes a kernel. Thus there is a smooth solution $\psi$. The completed-square identity is
$$
 \begin{aligned}
 \int_B|\widetilde\nabla\psi|^2
    +\int_S a^{-1}|P_+\psi-a\mathscr A\varphi|^2
        =\int_S \left(a|\mathscr A\varphi|^2-ay|\varphi|^2\right),
 \end{aligned}                                                       \tag{6}
$$
where $\widetilde\nabla$ is the spacetime spin connection restricted to the ball and the measures are the induced ones. In the reference the boundary equation for a constant spinor is
$(\mathscr A_0-H_0/2+P_0\Gamma/2)\psi_0=0$, so $P_+\psi_0=a\mathscr A_0\varphi$. Its reference right side in (6) is zero by the self-adjoint boundary equation with both projections. No reference interior matching the chosen boosts is necessary.

Subtract the two right sides and use the bounds on the frame to obtain an upper bound $C\delta$. Since $P_-\psi=\varphi$, we conclude
$$
            \int_B|\widetilde\nabla\psi|^2
                  +\int_S|\psi-\psi_0|^2\le C\delta .               \tag{7}
$$
Apply this to all four columns. When $\delta=0$ the four solutions are spacetime-parallel on the cap and equal the entire reference frame on the sphere. The spin representation of the Lorentz Lie algebra is faithful, so the spacetime connection along the cap is flat and the full tangential connections on the sphere agree under the identification. This forces both null shapes to agree with their references.

## 3. Transport through a short collar

Assume first an embedded inward normal collar $[0,h_1]\times S$ of depth $h_1\le1$, with the comparisons in the statement of (5). Extend the reference boundary frame of four spinors by spacetime-parallel transport down the spatial normals, using the actual connection. This need not be a unitary frame for the positive norm using $T$. It and its inverse are bounded uniformly in that norm, since the discrepancy of the spacetime connection from the hypersurface metric spin connection is bounded by $C|k|$, and Gronwall uses only the integrals along normals. The analogous statement holds for vector frames.

Let $\Psi(t)$ be the matrix of the four actual solutions in this trivialization. Its reference target on $S$ is the identity. Write $\mathcal A_i(t)$ for the spin connection matrix along a transported angular coordinate field, and $\mathcal A(t)$ for the resulting matrix-valued one-form on the angular sphere. From (7), metric comparison and radial parallelism,
$$
 \sup_{0\le t\le h_1}\|\Psi(t)-I\|_2\le C\sqrt\delta,\qquad
 \int_0^{h_1}\|d_S\Psi(t)+\mathcal A(t)\Psi(t)\|_2^2\,dt
                                               \le C\delta .        \tag{8}
$$
Indeed the initial error has the stated size and its change costs $C\sqrt{t\delta}$ by Cauchy–Schwarz. Angular norms here use the round metric.

At zero $\mathcal A(0)$ is the full difference from the reference connection in its frame of constant spinors. It is uniformly bounded by (1) and the boundary Gauss formulas. Its vector representation determines the two shape differences and normal connection difference algebraically. To see this, apply the difference of the vector connections to $L$ and $\underline L$ and project onto the common tangent plane. Tangential derivatives of the common components of these vectors cancel. Passing from the spin connection matrix to the vector one uses a fixed inverse on the image Lie algebra. The remaining coefficient fields, the reference normal vectors, projection and basis, have bounded first derivatives by (1). Multiplication by them acts boundedly on $H^{-1}$ by duality. In particular
$$
                             d\le C\|\mathcal A(0)\|_{H^{-1}}.       \tag{9}
$$

Since the normal connection matrix in this frame in direction $\partial_t$ is zero, $\partial_t\mathcal A_i$ is the spin curvature evaluated on $\partial_t,\partial_i$. Thus
$$
 \sup_{0\le t\le h_1}\|\mathcal A(t)-\mathcal A(0)\|_2
           \le C\left\|\int_0^{h_1}|W|_T\,dt\right\|_{L^2(S)}
           \le C\sqrt{h_1}\,\|W\|_{L^2_T(\text{collar})}.           \tag{10}
$$
In the last norm use spacelike volume. This argument uses the spacetime connection. Replacing it by the spatial Levi-Civita connection would change the curvature on the right.

Choose $t$ in the collar with the angular derivative norm in (8) bounded by $C\sqrt{\delta/h_1}$. Write
$$
 \mathcal A(0)=
     d_S\Psi+\mathcal A(t)\Psi
       -d_S(\Psi-I)+\mathcal A(0)(I-\Psi)
                       +(\mathcal A(0)-\mathcal A(t))\Psi
$$
at this section. The last term is controlled in $L^1$ only. To make the dual estimate rigorous, test against $P=(1+\nabla_\sigma^*\nabla_\sigma)^{-1}\mathcal A(0)$ using the round real matrix inner product. This defines an equivalent $H^{-1}$ norm by its squared pairing. The $H^2$ and hence $C^0$ norms of $P$ are uniformly bounded by the $L^2$ bound on $\mathcal A(0)$. Integrate the derivative term by parts, use $\|\Psi(t)\|_2\le C$ from (8) for $\delta\le1$, and apply (9)–(10). This proves
$$
               d^2\le C\left(\sqrt{\delta/h_1}
                     +\left\|\int_0^{h_1}|W|_T\,dt\right\|_{L^2(S)}
                       \right).                                    \tag{11}
$$
With $h_1=A\delta$, first fix $A$ sufficiently large depending on the collar comparisons, (1) and $d_*$. Then $\delta_0$ can be chosen small with $A\delta_0\le1$. Inequality (11) forces a fixed positive lower bound on the second term. Cauchy–Schwarz in (10) proves (5). It also implies a positive lower bound on the integral along at least one normal.

## 4. No prior collar assumption for (3)

Here is the short normal argument. There exist $b_0,\eta>0$ depending only on (1) such that if $0<b\le b_0$ and
$$
     \int_0^{b'}(|W|_T+|k|^2)\,dt<\eta                              \tag{12}
$$
on every inward normal segment of length $b'\le b$ minimizing from the boundary, then the inward normal map is embedded up to depth $b/2$, with fixed comparisons in §3. We can also obtain the conclusion through $b$ by excluding a first cut at $b$, but half suffices.

By the spatial Gauss equation the spatial curvature norm along these segments has integral at most $C\eta$. The normal Jacobi matrix in parallel spatial frames starts from $I$ with derivative bounded by (1). Its integral equation on each such segment bounds its deviation from $I$ by
$$
                  C b+C b\eta\sup |J|.
$$
Hence it stays uniformly comparable to the identity for small fixed bounds, excluding focal points up to and including a putative first cut. Also $\int|k|\le\sqrt{b\eta}$.

To specify the first cut, extend the metric smoothly across the boundary locally and set
$$
 \tau(x)=\sup\{t:\gamma_x([0,t])\subset B,\
                      \operatorname{dist}_g(\gamma_x(t),S)=t\},
 \qquad \lambda=\inf_{x\in S}\tau(x)>0 .
$$
The positive lower bound follows from an ordinary compact tubular neighborhood, with no uniform size presumed. All the normal segments through $\lambda$ are minimizing by continuity. At that depth the endpoints lie strictly in the interior, so each segment can continue slightly. A normal minimizing to a greater depth cannot share a prior endpoint with a second minimizer, by rounding the resulting corner or uniqueness of the terminal geodesic.

For clarity, if the global normal radius first ends at depth $\lambda\le b/2$, two distinct normal segments must meet there, both minimizing from the boundary. Indeed below the first cut the normal coordinates realize distance. Compactness and the local inverse function theorem at the first limiting segments exclude loss of uniqueness with converging footpoints in the absence of a focal point. A first failure of minimization has the same alternatives by taking shortest segments to points just beyond it. All these arguments take place on the compact ball. Indeed if all endpoints at $\lambda$ had unique minimizing normals and no focal point, take normals of cut times decreasing to $\lambda$ and points just beyond the cuts with strictly shorter minimizers. A subsequence of the points, their footpoints and the minimizing segments converges to the same endpoint and the unique limiting normal. This is impossible by the local inverse theorem. An earlier return to the boundary itself would already have lost minimization. The two terminal velocities at the meeting point are opposite. Otherwise one can move the point in a direction of strictly negative pairing with both velocities, reducing both smooth local normal parameters below $\lambda$, contrary to injectivity before the first cut.

Concatenate the first segment with the reversed second one. This is a smooth geodesic chord, orthogonal at both ends, of length $2\lambda$. It is locally minimizing for variations with endpoints free on $S$. Here is the needed local argument, since the endpoints are on the same boundary component. Along either half to just beyond the middle there is a separate smooth inverse normal chart, by nonfocality and embeddedness of that half. More explicitly a minimizing half has no self-intersection, so the local diffeomorphism is one-to-one on a product with a sufficiently small angular neighborhood and a slightly longer closed interval. Otherwise two coincident images on shrinking products would give distinct parameters on the half or violate local injectivity at one parameter. The two footpoint neighborhoods may be chosen disjoint. Its depth function has unit gradient by Gauss' lemma. A sufficiently close shorter variation, split at half its own length, has both halves in the respective charts. The two local depths of its midpoint would each be less than $\lambda$ by integration of the gradient from the corresponding endpoint. The footpoints remain distinct, again contradicting injectivity.

Sum the free-boundary index form over two orthonormal parallel fields perpendicular to the chord velocity. They are tangent to the boundary at both ends. These variations can be realized inside the ball since the chord meets the boundary transversely. Writing $x_1,x_2$ for the endpoints, nonnegativity gives
$$
             0\le -H(x_1)-H(x_2)
                    -\int_0^{2\lambda}\operatorname{Ric}_g
                                     (\dot\gamma,\dot\gamma)\,dt .
$$
For the signs, acceleration in a boundary tangent direction has outward component minus the spatial second form, and the chord runs from inward to outward normal. Each half has curvature integral at most $C\eta$ by (12), in contradiction with $H\ge h_*$ when $\eta$ is small enough. This proves the collar assertion.

Choose $A$ so large that the first term in (11) at $h_1=A\delta/2$ contributes at most $d_*^2/4$ for these fixed comparisons. Reduce $\eta$ so that (12) makes the second term contribute at most $d_*^2/4$. Take $\delta_0$ small with $A\delta_0\le b_0$. The negation of (3) with $c=\eta$ now implies the existence of the very collar just considered and contradicts (11). This proves (3)–(4). Increasing $A$ and decreasing the other constants accommodates (5) with any additional prescribed comparisons.

## 5. Application to self-similar vacuum exteriors

Use the incoming normalization (1) of FiniteTwist.md. On the section $(-1,0)$ denote the actual trace-free transverse derivative by $N$. Here is the entrance calculation. In OutgoingTwist.md (4)–(9) the smooth trace $b=f=\psi=0$ and $C=-I$ give $\eta=0$ by the second equation of (7), hence $b'=0$, $\bar\eta=0$ and $C'=A$. Substitution in (9) gives $\mathcal K=0$. In (5) this gives $\operatorname{tr}A=2K_h$. Since $A=\frac12 h^{-1}\partial_v\gamma$ and $\eta$ is the connection of the incoming normal, we have
$$
    h=\gamma_0,\quad B_-=-I,\quad \omega=0,\quad
         y=K_h,\qquad B_+=K_h I+\tfrac12 h^{-1}N .                  \tag{13}
$$
This uses the vacuum equations only at the incoming end. In particular every such sphere has zero defect in (2), whatever the freely specified transverse shear. If it bounds a smooth vacuum cap with $L$ pointing inward, (7) forces
$$
                            N=2h(B_+^0-K_h I).                      \tag{14}
$$
This assertion is exact and does not require the uniform bounds or positivity of $H$ in (1), only the stated smooth compact filling and strict inward negativity.

The right side is precisely the flat datum. Indeed in Minkowski space use
$$
                  (u,v,A)\longmapsto (-u)F(A)+v\underline L_0(A).
$$
At $v=0$ the two coordinate normals are $L_0$ and $\underline L_0$. Their ambient derivatives in angular directions are tangential because the normal connection is zero. The pullback therefore has $q=1$, no shift and angular metric formed by applying $(-u)I+vB_+^0$ to both slots of $h$. It is regular on a one-sided neighborhood of the incoming face. Differentiation gives (14). Uniqueness in [Rodnianski–Shlapentokh-Rothman, Theorem 1.3](https://arxiv.org/abs/1705.09674), in the normalized self-similar gauge, then gives flatness of the incoming germ. Conversely the reference sphere itself bounds a smooth spacelike ball in Minkowski space. Its spatial projection is the star-shaped sphere $R(A)A$. Its time values are strictly Lipschitz with constant less than one in spatial distance, by the positive tangent metric and strict spacelike separation of every pair of distinct points on the cut. Extend them first to a small smooth spacelike collar, preserving a strict Lipschitz bound by compactness, then use a scalar Lipschitz extension and small convolution with a fixed collar cutoff as in IncomingTrapping.md §6. Thus the flat datum is realizable at the level of these sphere data.

For example take $h=\sigma$ and $N=6e(dz\otimes R_{\rm rot}^\flat+R_{\rm rot}^\flat\otimes dz)$ for the unit axial rotation of FiniteTwist.md, $e\ne0$. Then $B_+^0=I$, so (14) fails. There is no such smooth cap. More generally, suppose a sequence of normalized spacelike spheres bounding smooth vacuum balls has geometric data converging to (13) with (14) false, at least strongly enough for $\delta\to0$ and $d$ bounded away from zero in the common markings, with (1) uniform. Smooth convergence of the sphere data and boosts in a uniformizing marking to a small nonflat profile suffices. Then (3) and (4) force concentration on the bounded side, independently of the geometry of the deep interior. In particular a uniform bound even just on $|W|_T+|k|^2$ in a fixed positive normalized inner depth excludes that asymptotic profile. Under collar control (5) quantifies the curvature cost.

If physical lengths were divided by a radius $\ell$, (4) measures $\ell^2(|W|_T+|k|^2)$ within physical depth $A\ell\delta$, and (5) measures $\ell\int |W|_T^2\,d\mu_g$ there. These formulas show why convergence only on the exterior side cannot alone justify a regular bounded-side limit. The theorem does not exclude twisted incoming cones, loss of the sphere hypotheses, or a second scale with substantial concentration. In particular the failure of a second FG cone proved in the exterior problem is not a counterexample to generic cosmic censorship.
