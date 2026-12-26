# The geodesic generic condition for generic asymptotically flat vacuum data

**Paper proof.** [E. Larsson, *Generic metrics satisfy the generic condition*, Main Theorem and the discussion following it, pp. 2–3](https://arxiv.org/abs/1701.07199), proves a genericity theorem for all Lorentz metrics and raises the question of imposing Ricci flatness. We address that question for full maximal Cauchy developments of four-dimensional vacuum data. The perturbations below satisfy the nonlinear vacuum constraints. In particular the trace of the tidal tensor cannot be varied in this proof. The conclusion holds in the interior of the maximal development, even at late times where no fixed global time interval of uniform existence is available for nearby data.

## 1. Statement

Fix $1/2<\lambda\le1$. Let $\mathcal D_\lambda$ be the space of smooth complete vacuum data $(g,k)$ on $\mathbb R^3$ with finite seminorms of all orders
$$
 p_m^\lambda(g-I,k)=
 \sum_{j=0}^m\left(\sup_x\langle x\rangle^{\lambda+j}|\partial^j(g-I)|
   +\sup_x\langle x\rangle^{1+\lambda+j}|\partial^j k|\right),
 \qquad \langle x\rangle=(1+|x|^2)^{1/2}.
$$
Use these seminorms on differences, with no little-oh requirement, symmetry, parity condition or fixed charges. Coordinates on the initial manifold are fixed. Our convention is $k=-\frac12\mathcal L_T g$ with $T$ the future unit normal. The constraints are
$$
 \Phi(g,k)=\big(R(g)+(\mathrm{tr}_g k)^2-|k|^2_g,\
                         \mathrm{div}_g k-d\,\mathrm{tr}_g k\big)=0 . \tag{1}
$$
This space is Baire. The weighted ambient space is complete metrizable by compact smooth convergence and the uniform weighted Cauchy bounds. Positivity is open, implies completeness by the decay and is the only metric restriction before imposing the relatively closed equations.

Use signature $(-+++)$. At a spacetime event and a nonzero vector $X$, let $V_X=X^\perp$ for $X$ non-null and $V_X=X^\perp/\mathbb R X$ for $X$ null. With $W$ the spacetime Riemann tensor, set
$$
 A_j(X)=(\nabla^j_{X,\ldots,X}W)(\,\cdot\,,X,\,\cdot\,,X)|_{V_X}. \tag{2}
$$
These are trace-free symmetric bilinear forms, by the curvature symmetries and vacuum, with two real components in the null case and five otherwise.

**Theorem.** For a residual subset of $\mathcal D_\lambda$, at every point of the full maximal globally hyperbolic development the following hold simultaneously.

* For every null $X\ne0$, at least one of $A_0,A_1,A_2,A_3$ is nonzero.
* For every timelike or spacelike $X$, at least one of $A_0,A_1$ is nonzero.

Thus on every affinely parametrized nonconstant geodesic the nongeneric points are isolated. In particular the lightlike, timelike and spacelike generic conditions hold. On every compact subset of the development the lower bound on the maximum norm of the indicated derivatives is positive, separately on any compact family of normalized directions in each stratum. No such bound at a singular endpoint is asserted.

Indeed the vanishing of Larsson's alternating tensor is precisely the vanishing of $A_0$, and likewise at each order. Evaluate the two slots paired against $X^\flat$ on a vector with $X^\flat=1$ there, and the other two on $\ker X^\flat$. The converse follows by alternation and the splitting off of that vector. In the null case the screen quotient is valid since contraction with $X$ is zero. Along an affine geodesic use a parallel frame to identify (2) with ordinary derivatives of the represented tidal forms. A nonzero derivative of finite order at a zero isolates it. In particular this solves a Ricci-flat version of the question just cited for this initial-data space. It does not establish the residual completeness of future null infinity.

Here is one direct consequence for the singularity problem. At **every** smooth spacelike two-surface in such a development, on any regular future null normal congruence with initial expansion nonpositive, the expansion is strictly negative at every positive distance up to the first focal point. Indeed Raychaudhuri in affine parameter gives $\theta'=-|\chi|^2$ with $\chi$ the full null second form. Equality throughout a positive interval would give $\chi=0$ there and hence $A_0=0$ along it by the optical Riccati equation. At an initial generator with zero second form the first nonzero tidal derivative has order $j\le3$. If $A_i=0$ for $i<j$, the leading terms in a parallel screen frame are
$$
 \chi(l)=-\frac{l^{j+1}}{(j+1)!}A_j+O(l^{j+2}),\qquad
 \theta(l)=-\frac{l^{2j+3}|A_j|^2}{(2j+3)((j+1)!)^2}+O(l^{2j+4})
$$
with curvature sign chosen so that $\chi'=-\chi^2-A_0$. In particular a closed future marginally outer trapped surface with **strictly negative** other expansion can be deformed to a strictly future trapped surface in any neighborhood. Advance a small common positive affine distance on the first sheet, using compactness and openness of the other strict inequality. This argument by itself would not cover two simultaneously vanishing expansions.

## 2. Actual constraint variations

We give the elliptic details as the topology at the Newton decay rate matters. The same construction works on any smooth spacelike Cauchy surface agreeing with the initial one off a compact set. Select fixed $1/2<\delta<\lambda$ and $0<\gamma<1$. For $\mu>0$ write $c^{j,\gamma}_\mu$ for the closure of compactly supported smooth fields in the norm
$$
 \|u\|_{C^{j,\gamma}(B_2)}+
 \sup_{R\ge1} R^\mu\|u(R\cdot)\|_{C^{j,\gamma}(1<|y|<2)} .
$$
All components are taken in the fixed coordinates. The use of the closure here concerns correction spaces only. The reference data need not belong to the closure in their own weight.

Let $P=D\Phi_{(g,k)}$ and use the auxiliary operator
$$
 \mathcal A(\phi,Y)=\left(\phi g,\
      D_iY_j+D_jY_i-\tfrac12(D^aY_a)g_{ij}\right),
$$
where $D$ denotes the spatial connection and $Y$ a one-form. The leading part of $P\mathcal A$ is $(-2\Delta_g\phi,\Delta_g Y)$ with $\Delta=D^iD_i$. In the second component the trace reversal leaves $D_iY_j+D_jY_i-(\mathrm{div}Y)g_{ij}$, giving the indicated principal part. Terms mixing the two unknowns have at most one derivative.

### 2.1. A right inverse with free asymptotic charges

For each integer $j\ge0$ the map
$$
 P\mathcal A:(c^{j+2,\gamma}_\delta)^4\longrightarrow
                 (c^{j,\gamma}_{\delta+2})^4 \tag{3}
$$
is Fredholm of index zero. Here is a verification. The Euclidean diagonal map is invertible by Newton potentials. For smooth compactly supported input bounded in the target, the integral of $|x-y|^{-1}\langle y\rangle^{-2-\delta}$ is at most $C\langle x\rangle^{-\delta}$ by splitting into near and far regions, using $0<\delta<1$. Scaled interior Schauder gives the full estimate. For these inputs the output actually has decay one at infinity at every order, so cutoffs approximate in the weaker weight. Extend by density, and use the maximum principle for the kernel.

Interpolate the operator linearly with this diagonal operator, multiplying the scalar row by $-1/2$ first for ellipticity. On large rescaled annuli the difference in the second, first and zeroth coefficients, with the powers $1,R,R^2$ respectively, is $O(R^{-\lambda})$ in each fixed Hölder norm. This follows from (1) and the weights of $g-I,k$. For the whole path there is an estimate
$$
 \|z\|_{j+2,\gamma,\delta}\le
 C\left(\|L z\|_{j,\gamma,\delta+2}+\|z\|_{C^0(\overline B_{R_0})}\right). \tag{4}
$$
Apply the flat inverse to an exterior cutoff of $z$ and absorb the small coefficient error. Compact annular commutators and the remaining interior norm are estimated on a larger fixed ball by interior Schauder for this uniformly elliptic scalar-principal system. Smooth inputs suffice by density. The compact second term gives finite kernel and closed range by compactness on a complement of the kernel. For clarity, index zero persists on the path. Fredholm operators of index zero are open. At a limit operator with kernel of dimension $k_0$ the range cannot have codimension greater than $k_0$. Otherwise restrict the domain to a closed complement of the kernel and append $k_0+1$ independent directions modulo the range. This enlarged restriction is bounded below and remains so nearby. Adding back the omitted $k_0$ domain directions cannot give index zero there, since each can decrease the cokernel by at most one or increase the kernel. Thus the limit operator is Fredholm, and local constancy of the index proves (3).

The range becomes the full target upon adjoining $P w$ for smooth compactly supported pairs $w$. In fact an annihilating continuous functional on the target is a distribution solving $P^*(N,Z)=0$, identifying duals using $g$ and its volume. These are the Killing initial data (KID) equations. We recall the needed finite-type properties to specify the decay argument. Variation of $k$ gives the symmetric gradient of $Z$ as a fixed multiple of $Nk$, by trace reversal. Variation of $g$ gives $D^2N$ after taking the trace and subtracting, with terms linear in
$$
 (\mathrm{Ric}(g),k*k)N,\qquad Dk*Z,\qquad k*DZ .
$$
Here a star denotes fixed contractions. These identities follow by integrating (1) by parts, with $D^2N-(\Delta N)g-N\mathrm{Ric}$ from the scalar curvature and at most one derivative of $kZ$ from the momentum. Differentiating the symmetric gradient and commuting gives $D^2 Z$ in terms of $\mathrm{Rm}(g)*Z,Dk*N,k*DN$. Thus the first derivatives of $(N,Z,DN,DZ)$ are smooth linear combinations of this vector. This also gives smoothness of distributional solutions, for instance by applying a divergence to the first order system and using local elliptic regularity.

Write $z=(N,Z)$ in end coordinates. The functional bound forces
$$
 |z(x)|+R|\partial z(x)|\le C R^{\delta-1},\qquad |x|=R\gg1. \tag{5}
$$
Otherwise take radii and points violating that bound by factors tending to infinity. Rescale on the annulus $1/2<|y|<2$ and divide by the size $a_R$ of the displayed first jet at the chosen point. The normalized fields have bounded first derivatives and bounded equicontinuous first jets on compact subannuli, by transport of the finite-type system with bounded scaled coefficients along paths of bounded length. After extraction they converge in $C^1$ there to a field with nonzero first jet. But testing the functional on $f(x/R)$ with any fixed smooth interior test components costs at most $C_f R^{2+\delta}$. After dividing by $R^3 a_R$ this tends to zero. The rescaled volume and component identifications tend to Euclidean ones. Thus the limiting field vanishes, a contradiction. This proves (5).

In fact in these coordinates
$$
 |\partial^2 z|\le C\big(R^{-2-\lambda}|z|+R^{-1-\lambda}|\partial z|\big).
$$
Set $B_R=\sup_{|x|\ge R}(|z|+|x|\,|\partial z|)$. Integrate first the full gradient, then the field, back from infinity along rays using (5). This gives $B_R\le C R^{-\lambda} B_R$, so the solution vanishes outside a large ball and hence everywhere by the first-order system. A functional zero on all compact smooth tests is zero on the target in (3) by its definition. This proves the range assertion.

Choose finitely many compact smooth $w_i$ filling the cokernel and restrict $z$ in (3) to a complement of the original kernel given by finitely many smooth compact test pairings. Then
$$
 (z,c_i)\ \longmapsto\ P\left(\mathcal A z+\sum c_i w_i\right)
$$
is invertible with these restrictions. The same choices at $j=0$ work at every integer order by elliptic regularity and scaled estimates. More explicitly a solution at order zero for a higher-order target has the higher estimates on annuli from the equation and the lower norm. Approximate the target at high order by compact smooth tests, use the same estimates on differences, and use the vanishing weighted tails at low order for the solution of each smooth compact test to obtain vanishing tails at higher orders. These solutions are smooth on bounded sets and can be cut off, giving membership in the indicated closures. Write $\mathcal R$ for the resulting right inverse of $P$ into tensor pairs. It is bounded from the $j$ target norm to metric and second form norms of orders $j+2,j+1$ and weights $\delta,1+\delta$ respectively.

### 2.2. Nonlinear correction and return to the original weight

Given finitely many compactly supported smooth seeds $w$ varying linearly in real parameters, solve
$$
 \Phi\left((g,k)+w+\mathcal A z+\sum c_iw_i\right)=0 . \tag{6}
$$
The implicit function theorem at zero at $j=0$ applies by (3). Indeed subtract the identically zero background constraints, use the ordinary Hölder product and smooth composition laws on scaled annuli, and note that every term contains a varying factor vanishing at its weighted order. The change in the data at first order for any seed is
$$
 w-\mathcal R P w. \tag{7}
$$
For a fixed family and small parameters the solution is smooth, depends smoothly on the finite parameters locally at every finite order, and has the indicated weighted control at every order. To spell this out, the principal coefficients of the second derivatives of $z$ depend smoothly only on the background, seeds and scalar metric correction. The system remains elliptic, a small perturbation of a diagonal scalar-principal system. Interior Schauder estimates and differentiation give smoothness, also on scaled annuli. One may differentiate the linear equations for parameter derivatives successively using the invertible linearization at nearby parameters in the low norm. Higher local norms are continuous there by the same interior estimates applied to differences. On each scaled annulus the coefficients and the lower-order terms in the rescaled equation have bounded corresponding norms by induction, with $(g-I,k)$ rescaled as $(g(R\cdot)-I,R k(R\cdot))$ and $z$ as $z(R\cdot)$. The equation with the background subtracted has at least one perturbation factor in each residual term. This gives $O(R^{-\delta})$ for the rescaled corrections at every fixed order, with constants tending to zero as the parameters tend to zero. One can also use (6) at each higher order near zero and low-norm uniqueness on the intersection of the parameter neighborhoods.

The resulting data are in $\mathcal D_\lambda$, including when $\lambda=1$. Outside a fixed ball the flat diagonal equation for $z$ has source of weight at least $2+2\delta>3$ at every order. Indeed terms linear in $z$ in the difference of the two operators gain $\lambda$ beyond $2+\delta$ and the nonlinear remainder has at least two perturbation factors with the differentiated weights. Inside the ball use the smooth bounds. Therefore $z$ is the decaying Newton potential of its actual flat source with the appropriate diagonal constants. Uniqueness follows by the maximum principle. Splitting the potential integral gives $O(\langle x\rangle^{-1})$ and scaled Schauder gives the differentiated bounds. The constants in each fixed norm go to zero with the parameters. Thus the changes in $g,k$ have weights $1,2$ and converge to zero in every prescribed seminorm. The same argument applies to finite parameter derivatives, with bounds in place of convergence to zero.

All low-order inverses and any finite number of estimates used for submersions persist for nearby smooth reference solutions in the indicated sufficiently high weighted topology. One may keep the correction columns and linear complement fixed in the original coordinates. The augmented invertible operator is then perturbed in operator norm by (1) and the scaled bounds. The flat leading operator at infinity is unchanged. This proves the needed continuity without a global choice of inverse on the entire data space.

## 3. Changing the Cauchy surface

Here are details to allow observations at any spacetime event or near an entire compact acausal spacelike surface. We use the smooth Cauchy theorem and geometric uniqueness for vacuum and compact continuous dependence on the data. The following two geometric points ensure that the perturbations in §2 are perturbations of the data in the question.

### 3.1. Compact moves of the initial slice

Let $\Sigma$ be the original surface. Any compact connected acausal spacelike submanifold $H$ of interest here, a point or a closed spacelike surface, is contained in a smooth spacelike Cauchy surface $\Sigma'$ equal to $\Sigma$ off a compact set. By [Bernal–Sánchez, gr-qc/0512095, Theorems 1.1 and 1.2](https://arxiv.org/abs/gr-qc/0512095), take Cauchy temporal functions $t,t_1$ with $\Sigma=\{t=0\}$ and $H\subset\{t_1=0\}$. Here are details for the compact change. Use a finite strip $|t|\le B$ with $H$ in its interior. Choose finitely many points $p_i$ strictly below portions covering $H$ and $q_i$ strictly above such portions, all in the strip. Write
$$
 d_+=\sum d(p_i,\cdot),\qquad d_-=\sum d(\cdot,q_i)
$$
for Lorentzian time separation, zero outside causal order. They are continuous by global hyperbolicity, with $d_+$ nondecreasing and $d_-$ nonincreasing to the future. Their supports in the strip are compact by the Cauchy property. For large fixed $A$ the function
$$
 f=\max\{t-A d_-,\,\min\{t_1,t+A d_+\}\}
$$
agrees with $t_1$ near $H$, agrees with $t$ outside a compact part of the strip, and has strict opposite signs at the two strip edges. It is locally uniformly increasing on future causal curves, at rate bounded below by a positive constant per auxiliary length on each compact subchart, since this holds for each of the three inputs.

Smooth the function near its nonsmooth set inside the strip, keeping it unchanged near $H$ and far out. For detail use a slightly larger strip for local convolutions. On a compact coordinate patch, for every Euclidean unit future causal $V$ at $x$ and a fixed coordinate timelike direction $V_0$, $V+C\epsilon V_0$ is future timelike throughout the ball of radius $2\epsilon$ about $x$ with a common sufficiently large $C$, by smoothness of the cones. The derivative of a convolution of radius $\epsilon$ in that constant direction is bounded below uniformly by the preceding monotonicity. The cost of removing the added direction is $O(\omega_f(2\epsilon))$ by the cancellation in the differentiated kernel and the local modulus of continuity of $f$. Use finitely many patches and a smooth partition. Derivatives of the partition cost uniformly small errors by uniform approximation. The unsmoothed terms in the partition are supported where the function already agrees with a smooth temporal function. Preserve the edge signs by uniform approximation on the compact region of change. The zero level is now smooth spacelike and is crossed once by every inextendible causal curve since this is a Cauchy strip. This gives $\Sigma'$. In the $t$ splitting it is a compact change of a graph, and it carries the same end coordinates.

### 3.2. Transferring actual families back

For data moved on $\Sigma'$ by (6), the original slice can be identified as a nearby marked spacelike graph in the new development, with no change of graph on the common end. Here the graph has the original marking in a compact spacetime comparison and varies smoothly in finite parameters. Inducing data on it gives elements of $\mathcal D_\lambda$ arbitrarily close to the original datum. Their maximal developments are the same as the newly constructed developments from $\Sigma'$.

We explain the persistence and maximality assertions. In the original development compare on a compact neighborhood of the set between the graphs where they differ, enlarging by a compact collar on which they already agree. Also include the finite families of observations being considered, using neighborhoods of compact sets of their paths. The smooth compact Cauchy stability theorem gives the comparison on these sets, respecting the base $\Sigma'$, also for nearby reference data. The theorem here is the classical local Cauchy stability of the vacuum equations on compact parts of a given development, not stability through a terminal end. One can work in a wave-map gauge to the reference solution, choosing initial identity and the identification of unit normals on $\Sigma'$. The reduced quasilinear wave equations with these gauge sources have the reference solution as one member. The compact past or future shadows on $\Sigma'$ let one use finitely many local Cauchy steps with margins. The gauge constraints propagate homogeneously. Finite derivative continuous dependence follows from these local steps, taking more derivatives of the data than of the quantities observed. For smooth finite-parameter data the comparisons may be chosen differentiable to any required finite order. In the wave reduction difference quotients solve the differentiated linear hyperbolic system up to sources tending to zero in lower Sobolev norms, by the product estimates and higher order continuous dependence. Repeating this on the finite cover proves the assertion with finite derivative loss. Geometric uniqueness identifies the observations in the maximal Cauchy development. This use of the smooth Cauchy theorem is symmetric in the time directions.

The compact changed graph in the comparison together with the unchanged rest of $\Sigma'$ is smooth spacelike and Cauchy. Indeed use a timelike threading of the original graphs in the compact comparison region, extending its transported field by a future timelike field elsewhere by convexity. Each line meets $\Sigma'$ once. The projection of the marked graph to $\Sigma'$ along the lines is a proper local diffeomorphism equal to the identity outside a compact set, hence a diffeomorphism. For this use the full compact intervals of the threading between the graphs in the comparison, with a margin, so that the projections on the changed set stay close to their reference ones. The marked graph separates and each crossing is in the same direction. Every inextendible causal curve passes from one side to the other since it does so for $\Sigma'$ and cannot remain in the compact region between the graphs. Thus the graph is Cauchy. Conversely the same compact change can be made in any larger Cauchy development of its data, since the compact threading including the two graphs embeds there. This makes $\Sigma'$ Cauchy in the larger development too, so maximality for one is maximality for the other. On the common end no wave comparison estimate at infinity is needed, since both marked graphs coincide there and the data already satisfy §2.2. This also proves persistence for nearby reference data by starting on $\Sigma$ and moving first to $\Sigma'$.

## 4. Plane-wave jets inside the constrained variations

We record the local freedom in the proof. Use Gaussian proper time coordinates from the moved slice at a fixed event $o$ on it, and spatial coordinates orthonormal at the event with $x(o)=0$. Write the tangent metric at $o$ as Minkowski. For any integer $r\ge2$, unit spatial vector $n$ and real spatial symmetric matrix $H$ with $Hn=0$ and $\mathrm{tr}\,H=0$, consider the homogeneous spacetime polynomial
$$
 h_{ij}(t,x)=H_{ij}\frac{(n\cdot x-t)^r}{r!},\qquad h_{0a}=0 . \tag{8}
$$
The linear space of variations of spacetime jets through order $r$ at $o$, obtained by differentiating genuine families (6), **contains the jet of (8)**. In particular all its lower orders may be taken zero. These coordinates use each perturbed metric's Gaussian flow and the same spatial marking. Only the jet at $o$ is being prescribed, not a plane wave on a neighborhood.

To verify this, put $\Pi_{ij}=\delta_{ij}\Delta-\partial_i\partial_j$ in the tangent Euclidean space and use the constant-coefficient operator
$$
 (\mathcal P_H f)_{ij}=
 \left(\Pi_{ia}\Pi_{jb}-\tfrac12\Pi_{ij}\Pi_{ab}\right)H_{ab} f .
$$
It gives a symmetric, divergence-free, trace-free tensor by $\partial_i\Pi_{ij}=0$, $\Pi^2=\Delta\Pi$ and $\mathrm{tr}\,\Pi=2\Delta$. Apply it to a smooth compact cutoff of $(n\cdot x)^{q+4}/(q+4)!$ equal to this polynomial near zero. The resulting tensor $H^{[q]}$ agrees there with $H(n\cdot x)^q/q!$ by the transverse trace-free conditions. Take the compact seed on the slice
$$
 w_\epsilon=\left(\epsilon^r H^{[r]}(x/\epsilon),\
                  \tfrac12\epsilon^{r-1}H^{[r-1]}(x/\epsilon)\right).
$$
It satisfies the flat principal constraints identically, including in the cutoff. Its jets at zero match (8) and $-\partial_t h/2$. For the actual linearization,
$$
 \|P w_\epsilon\|_{r-2,\gamma,\delta+2}\le C \epsilon^{1-\gamma}. \tag{9}
$$
Indeed in scaled coordinates on the support the leading coefficients differ from their flat values by $O(\epsilon)$ in every fixed scaled Hölder norm. First derivatives of the metric seed, the undifferentiated second form seed and lower terms are already $O(\epsilon^{r-1})$ there. Undoing $r-2$ derivatives and the Hölder seminorm gives (9). By §2 the correction in (7) tends to zero in $C^{r,\gamma}\times C^{r-1,\gamma}$ locally.

The Gaussian evolution equations $\partial_t g=-2k$, $\partial_t k=\mathrm{Ric}(g)+(\mathrm{tr}k)k-2k\circ k$ determine all the spacetime derivatives in question from those data jets. At the limit only the frozen leading terms enter the degree $r$ linearization, since all lower perturbation jets vanish. The flat transverse trace-free linearized Ricci is $-\Delta h/2$, so (8) solves precisely these leading evolution equations. This proves convergence to the stated jet. The image of the linear seed map into the finite jet space is a linear subspace and hence closed. Thus the jet lies in the actual image, and finitely many such variations can be combined by one finite parameter family. No limit argument on the nonlinear data, or smallness uniform in $\epsilon$ of their higher norms, is needed.

It is useful that this statement is Lorentz covariant at the curvature level. Given a nonzero null covector $\ell$, a polarization is a real symmetric trace-free form on the Euclidean plane $\ker\ell/\langle\ell^\sharp\rangle$. Extend it as a spacetime tensor by making it spatial transverse trace-free in the rest frame of the slice normal. Normalize $\ell$ up to a scalar as in (8), absorbing powers of its scale in $H$. At order $r=j+2$ the variation of $\nabla^j W$ is the linearized plane-wave curvature with $j$ additional factors of $\ell$. In particular the variation of (2) evaluated at $U,V$ is, up to a fixed sign,
$$
 \tfrac12\,\ell(X)^j
 H\big(\ell(X)U-\ell(U)X,\,\ell(X)V-\ell(V)X\big). \tag{10}
$$
Both arguments are in $\ker\ell$, and only their classes matter. This follows by substituting (8) in the four second derivatives of linearized curvature. Thus computations can use any Lorentz frame at the event without requiring the actual surface normal to equal its time axis. Variations of $X$ or the trivialization from changes of the metric value at the point vanish in (10).

## 5. Surjectivity for each direction

For null $X$, choose $\ell$ with $\ell(X)\ne0$. The linear map
$$
 [U]\longmapsto [\ell(X)U-\ell(U)X]
$$
between the screens of $X$ and $\ell^\sharp$ is a similarity of ratio $|\ell(X)|$ by expansion of the inner product. Hence (10) gives all trace-free symmetric screen tensors at the specified order.

For timelike $X$ normalize it to a unit vector. In its rest space use $\ell$ with arbitrary unit spatial direction $n$. Equation (10) gives the trace-free symmetric forms on each plane $n^\perp$, extended by zero on $n$. Together these span the five-dimensional space, already using the three coordinate axes. For spacelike $X$ normalize it to unit length. In its Lorentzian three-dimensional orthogonal space take any unit timelike $u$ and use $\ell^\sharp=X+u$. Now (10) gives the trace-free symmetric forms on the spacelike plane perpendicular to $u$ there, extended by zero on $u$. Indeed $\ell(X)=1$ and $u-\ell(u)X=u+X$. These forms span the five-dimensional Lorentz trace-free space. To check the dual statement, a symmetric tensor annihilating them with the Lorentz pairing restricts to a multiple of the metric on every such plane. In an orthonormal frame $e_0,e_1,e_2$ of this space its spatial matrix is $cI$. Test the plane spanned by $\cosh z\, e_1+\sinh z\,e_0$ and $e_2$ for all $z$. The cross and diagonal equalities give the two time-space entries zero and the time-time entry $-c$. The only annihilator is a metric multiple, as required.

At each order the chosen jets leave every lower curvature derivative unchanged. Thus the simultaneous map to all four null forms has full rank eight, and the corresponding map to the first two non-null forms has full rank ten. For instance an annihilating linear combination is tested first at its highest order. The permitted perturbations are at a fixed spacetime event in local charts obtained from a moved Cauchy surface through that event. No regularity of the normal exponential from the original base up to that event was assumed.

## 6. Countability and transversality over the full development

We include details because the weighted smooth space need not be separable and because the developments vary.

For a test at a point use labels consisting of an initial point, an initial future unit timelike velocity (three spatial components in a smoothly chosen initial orthonormal frame), and signed proper time along that geodesic. The domain of these labels is open in the seven-dimensional parameter space. For each datum it parametrizes its future unit mass shell over the full spacetime diffeomorphically. In fact every maximal timelike geodesic meets the Cauchy surface exactly once, and the reverse map is smooth by transverse hitting. An inextendible geodesic cannot have an endpoint in the smooth spacetime without geodesic continuation, by the local energy inequality in a compact time chart. The projection to spacetime is a submersion. One can take an initial tetrad by spatial Gram–Schmidt with the future normal, then transport it parallel along the labeled geodesic. Add parameters for the direction of $X$ in this frame, using a countable atlas of normalized direction manifolds. For null directions normalize the temporal component to one, and for timelike and spacelike directions use Lorentzian unit normalization. Sign reversal is immaterial.

In this labeling the existence of a compact family of observations is open in the data, and their values and jets at any fixed finite order vary continuously, by compact Cauchy stability and geodesic dependence. Even the **compact-open smooth** topology on initial data suffices for these local statements since only compact shadows with margins are used. In particular the total domain of observation in data and labels is open. These observations can be compared in smooth spacetime charts through a given configuration as in §3. If desired take a local section of the mass-shell projection in the labels near a point by the submersion theorem. Its four-parameter chart persists for nearby data by compact continuous dependence.

Use countably many compact coordinate boxes $K$ of labels with rational endpoints exhausting in the sense of a local base of neighborhoods. For each, the data subset $\mathcal U_K$ where every observation in $K$ exists is open. In it the existence of a simultaneous zero of the tested forms in $K$ is closed by compactness. We show that it has empty interior there.

Fix a datum in $\mathcal U_K$. At each lifted configuration in $K$ use §3 and the finite spanning perturbations of §5 at the **physical** event and direction. The rank persists on a small product of a spacetime chart and a normalized direction chart, on a neighborhood of zero in the finite parameters, and for sufficiently close reference data. Indeed use the same moved slice in a compact comparison and the same fixed seeds and correction columns there. The differential of the finite jet calculation persists by §2 and the local evolution in Gaussian charts. Transport the observed event and direction labels into this chart. For a sufficiently small closed patch of labels about the chosen label all observations remain in the product with a margin, also after small changes of data and family parameters. The evaluation on the product itself is smooth in family parameters and physical variables. On it the set of simultaneous zeros is a submanifold by surjectivity of the differential. Its dimension is strictly less than the parameter dimension, because
$$
 \begin{array}{c|c|c}
 &\text{dimension of event and direction}&\text{number of equations}\\ \hline
 \text{null}&4+2=6&4\cdot2=8\\
 \text{non-null}&4+3=7&2\cdot5=10 .
 \end{array}
$$
Thus the projection to the parameter ball has measure zero by Sard's theorem. Arbitrarily small parameters avoid **all** zeros on this product, hence on the chosen label patch. The redundant seven-dimensional labels are used only to count and locate observations. Counting them in the transversality dimension would be incorrect.

Cover $K$ by finitely many such smaller closed label patches. In a single neighborhood of the fixed data the corresponding rank and placement statements all persist, with a separate choice of Cauchy comparison for each patch. Avoidance on each is open by compactness and dense there by the perturbation argument just given, which applies also starting at each sufficiently close reference datum. The finite intersection is dense. This proves empty interior in $\mathcal U_K$. A relatively closed nowhere dense subset of an open set is nowhere dense in the whole space, since any additional closure points lie on the boundary of that open set. Take the countable union of the exceptional sets. Every physical configuration is represented inside some box existing for its datum, which proves the theorem.

The same observation argument applies with additional finite geometric jet labels in place of $X$. It suffices to parametrize the labels locally by a fixed second-countable manifold, with continuous changes under compact smooth convergence, and to obtain a surjective differential of the equations using both parameter and **physical configuration** variations. The zero set is then again of smaller dimension than the parameter ball if the number of equations exceeds the physical configuration dimension. No general transversality theorem on the constraint space is used.

## 7. Scope and checks

* The method uses unrestricted changes of asymptotic charges. The correction to a compact seed may have a Newton tail, even at an exactly flat datum. A compactly supported deformation of Minkowski initial data satisfying the constraints and producing physical curvature would be incompatible with positive mass rigidity. The weighted estimates allow the tail and impose no sign choice for its mass.
* Vacuum gives two screen components. Three orders including zero would give six equations in dimension six and would not rule out isolated common zeros by this count. For spacelike $X$, testing only spatial directions in a fixed spatial plane would miss some Lorentzian components. The boosts in §5 are needed.
* This conclusion concerns geodesic genericity in the sense used in the singularity theorems. For comparison [Beig–Chruściel–Schoen, *KIDs are non-generic*, Theorems 1.2 and 1.3](https://arxiv.org/abs/gr-qc/0403042) address Killing initial data. Absence of symmetries was not assumed for our reference data. Larsson's ambient metric perturbations cannot just be intersected with the vacuum data space. For example nonzero Ricci at some event is an open condition disjoint from all vacuum metrics.
* The result does not imply that a weakly trapped surface occurs at every compact-trace terminal past, or that a null generator of a collapsing region is affine complete. A nonzero tidal jet somewhere along a generator does not give a uniform integrated lower bound at a singular endpoint. These are substantive remaining issues for censorship.
