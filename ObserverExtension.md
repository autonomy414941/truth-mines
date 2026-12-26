# Extendibility or recurrent infinite relative boost at an incomplete timelike geodesic

**Paper theorem for audit.** Consider an open family of incomplete observers in a smooth globally hyperbolic vacuum spacetime of dimension four. Suppose the signed electric primitive is bounded on the existing prefixes of an open set of initial states near a single such observer. Then either the spacetime admits a future extension with continuous metric in $W^{1,p}_{\rm loc}$ for any prescribed finite $p$, or arbitrarily close initial states give observers meeting arbitrarily close to their common limiting parameters with **unbounded relative boost**. In the inextendible case the latter occurs on a residual set of lines in a suitable three-parameter subfamily. The initial states can be taken in any given neighborhood of the original one. No zero curvature, absence of local topology, or bound on unsigned curvature is assumed.

We also give the version for just a specified three-parameter family with nondegenerate Jacobi comparison. In this case the exceptional boundary parameters admitting even one sequence of returns of bounded relative boost are contained in countably many Lipschitz images of subsets of $\mathbb R^2$. This part uses the spacelike gradient of a difference of two time functions, even though the maps defining it need not exist throughout a neighborhood.

Compare the synchronized congruence and curvature hypotheses in [Rácz, arXiv:0803.0648, §§3–5](https://arxiv.org/abs/0803.0648), [arXiv:2301.00572, Theorem 3](https://arxiv.org/abs/2301.00572), and the holonomy obstructions of [Sbierski, arXiv:2007.12049](https://arxiv.org/abs/2007.12049). We do not infer that a local diffeomorphism is a covering of its image, that a discrete group acts on the coordinate domain, or that an isometry extends to a boundary fixed point. The local application to strong and weak cosmic censorship is developed separately.

## 1. Statements

Let $(M,\mathbf g)$ be smooth, connected, time oriented, globally hyperbolic, four dimensional, with $\operatorname{Ric}(\mathbf g)=0$. A future extension means a smooth isometric embedding as a proper open subset of a connected smooth manifold of the same dimension with continuous Lorentz metric, in which a future timelike geodesic of the old spacetime has an endpoint outside it. We impose the additional $W^{1,p}_{\rm loc}$ condition on the metric in smooth charts. We impose neither the vacuum equation nor global hyperbolicity on the extension. It can depend on $p$.

Consider smooth initial position and future unit timelike velocity data on an open label ball $Q\subset\mathbb R^3$. Use the map
$$
    F(h,q)=\gamma_q(h),\qquad
        0\le h<L(q),\qquad T=\partial_h,\qquad
                    \tau=h+b(q),
$$
where $h$ is proper time, $L$ the maximal future duration in $M$ and $b$ a smooth function. In the following local hypotheses restrict to $0<h<\min(L(q),D)$ for some fixed $D>0$. There $F$ is a local diffeomorphism, and with $g=F^*\mathbf g$ assume
$$
 \begin{gathered}
   -g(T,\cdot)=d\tau,\qquad G=g+2d\tau^2,\qquad
           c^{-1}I\le G\le c I,\qquad |\nabla T|_G\le c .          \tag{1}
 \end{gathered}
$$
The comparison is in the indicated $(h,q)$ coordinates. Local uniformity on compact subsets of $Q$ suffices. Define
$$
 \begin{aligned}
     Q_f&=\{q\in Q:L(q)<D\},\qquad e(q)=(L(q),q),\\
     E(x,y)&=-\mathbf g(F_*T(x),F_*T(y))
       \quad\text{if }F(x)=F(y),\ x\ne y .
 \end{aligned}                                                      \tag{2}
$$
Only such distinct pairs are called returns. The convergence of both parameters to $e(q)$ refers to this ordinary parameter space, without any endpoint already in $M$.

**Theorem 1.** Under (1), $Q_f$ is open and $L$ locally Lipschitz there. For any fixed finite $P>8$ the abstract metric has smooth interior coordinates up to this end, locally bi-Lipschitz with uniform bounds including as the end is approached, in which the end is a Lipschitz graph and the metric extends through it as a continuous Lorentz metric in $W^{1,P}_{\rm loc}$, hence $C^{0,1-4/P}_{\rm loc}$.

1. If $F$ is injective on the open side of some neighborhood of $e(q)$, this gives a future extension of **the actual spacetime** across the endpoint of $\gamma_q$.
2. The set of $q\in Q_f$ for which there are returns $x_j,y_j\to e(q)$ with $\sup_j E(x_j,y_j)<\infty$ is contained in countably many Lipschitz images of subsets of $\mathbb R^2$. In particular it is null for label volume and meagre.
3. Suppose $M$ has no future extension with continuous metric in $W^{1,p}_{\rm loc}$ for even one $1\le p<\infty$. Then on a residual subset of $Q_f$, for the **individual fixed** $q$ there are returns with
$$
           x_j=(h_j,q),\qquad h_j\uparrow L(q),\qquad
               y_j\to e(q),\qquad E(x_j,y_j)\to\infty .            \tag{3}
$$
At every $e(q)$ in this case the abstract boundary carries a nonconstant past causal arc from that point. At every differentiability point the tangent plane of the boundary is null.

In particular, even the following condition on any nonempty open portion of $Q_f$ suffices for the existence of such extensions for each prescribed finite $p$. For a nonmeagre set of individual labels there are some finite bound and some neighborhood of their endpoint parameters in which relative boosts of returns involving that line are bounded. Both choices may depend arbitrarily on the line. The extension need only be across some point of the portion.

**Theorem 2.** Let $S$ be a smooth spacelike hypersurface patch, and let a future unit timelike initial state on $S$ have maximal duration $L_0<D<\infty$. Suppose that on a neighborhood of that state in the bundle of future unit timelike starts over $S$, for all existing prefixes of proper duration $s\le D$,
$$
          \left|\int_0^s\mathcal R(t)\,dt\right|\le K .             \tag{4}
$$
Here $\mathcal R$ is the electric tidal matrix in the geodesic deviation equation in a parallel rest frame, with norm taken **after** integration. Then one can choose a family as in Theorem 1 around a late segment of that observer, with initial states pulled back to arbitrarily near the given state on $S$. In particular in the inextendible case (3) holds on a residual set in a smooth three-dimensional family of those states, with the times converted to proper durations from $S$. For any neighborhood of the given state there are meeting observers from that neighborhood, of durations less than $D$, with arbitrarily large relative boost. It is not claimed that the originally selected line must itself exhibit (3).

## 2. Missing graph and regular charts

We first record a consequence of global hyperbolicity. For labels staying in a compact subset of $Q$, and bounded proper times, a sequence of existing parameters tending to a missing endpoint cannot have images accumulating in $M$. Otherwise pass to a compact set of final points. All observer segments are in the compact causal diamond between the compact sets of starts and ends. A smooth temporal function on a neighborhood of this compact diamond has derivative at least $c_0 E_0$ in the direction of the geodesic, where $E_0$ is its energy against the future unit normal to this function. The derivative of $E_0$ in proper time has absolute value at most $C E_0^2$. Integrating the logarithm in temporal time bounds the velocities by compactness of the starts. Geodesic continuation on this compact part of the tangent bundle gives the observer through the limiting time, a contradiction. The same argument works if the final points merely have a common compact causal upper bound.

In particular a path in bounded parameters starting at an existing point and going causally backwards wherever available cannot stop at a missing point while its label and height stay inside the fixed ranges. All slopes $dh>C_0|dq|$ are future timelike for large enough fixed $C_0$ by (1). Using backward straight segments with such slopes gives
$$
            \min(L(q'),D)\ge \min(L(q),D)-C_0|q-q'|
$$
on smaller label balls, by approximation in the initial height and increasing $C_0$ slightly. This proves the assertions on $Q_f,L$. Work near any $e(q)$ with $q\in Q_f$, shrinking the ball so only these actual missing points occur at the upper edge.

We give the regularity details since the top has no assumed smoothness, and a mere bi-Lipschitz identification with a chart need not be smooth inside. In coordinates $(t,z)$ of **depth** and label use the smooth map for $t>0$
$$
               q=z,\qquad h=(L*\phi_{\delta t})(z)-t ,
                                                                    \tag{5}
$$
where $\phi$ is a smooth mollifier supported in the unit ball. Extend $L$ locally with the same Lipschitz constant for the convolution. For sufficiently small fixed $\delta$ the error from $L(z)-t$ is at most $t/4$, the time derivative belongs to $[-5/4,-3/4]$ and the spatial derivative is bounded. This is bi-Lipschitz with a continuous trace. In a smaller cylinder $T=-c_1(t,z)\partial_t$ with $4/5\le c_1\le4/3$. Rescale both lengths and coordinates by a common sufficiently small box size to make the observer derivative arbitrarily small, using the corresponding unit field.


Apply HalfBox.md with exponent $P$. In that proof the interior estimate and the joining by depth translations in §§2–3 use only (1) of that note, with the given $T$ as the first frame vector. In particular the translations need no bound on the derivative of $c_1$. In §4 there, fixed-$t$ spatial vectors still have uniformly bounded projections with bounded inverse onto $T^\perp$ by the positive metric comparison. Formula (10) there holds with $\partial_t y^0=-1/c_1+O(a)$ and $|\partial_t y'|\le Ca$ where $a$ is the small rescaled derivative bound. At fixed $y'$ the same negative upper bound away from zero and finite lower bound still hold. The entire common disk, graph and starlikeness argument therefore applies. The last correction in §5 uses just that shape and the smallness of the coframe error there. Thus the resulting $x$ coordinates have the estimates of that theorem, with $dx$ uniformly within $Ca$ of the dual coframe and with $x$ locally $W^{2,P}$ and $C^1$ in the smooth original open box.

Here is a smooth interior replacement preserving all needed bounds. Use a convex smaller open depth cylinder $U$, including arbitrarily small depths. Denote its metric by $g_0$ in depth coordinates. Approximate $x$ by smooth maps $\tilde x$ with
$$
 \begin{aligned}
  \|D\tilde x-Dx\|_\infty+\|D^2(\tilde x-x)\|_{L^P(U)}&<\eta,\\
   \|(1+|Dg_0|+|D^2 x|)|D\tilde x-Dx|\|_{L^P(U)}&<\eta .
 \end{aligned}                                                       \tag{6}
$$
The norms of the **differences** are used. For this take a smooth locally finite partition into relatively compact supports. On each support the weight has finite $L^P$ norm. Approximate the corresponding term of the partition times $x$ by convolution on a slightly enlarged relatively compact set, with errors in the displayed norms and in supremum at most $\eta 2^{-i-1}$ for the $i$-th term. The enlargements may be kept locally finite. This proves (6) by summation. For small $\eta$ the uniform bi-Lipschitz bound persists by convexity. Differentiate $(D\tilde x)^{-t}g_0(D\tilde x)^{-1}$ in the depth variables and compare with the same formula for $x$. The error in $L^P$ is at most $C\eta$ by (6), so in $\tilde x$ coordinates the metric is still in $W^{1,P}$ up to the graph, with uniform positive metric comparison relative to $T$. Also $T$ has components in $W^{1,P}$ there since $\nabla T$ is bounded. The spatial inverse branch and fixed-spatial-coordinate argument of HalfBox.md §4 applies to $\tilde x$ itself by the same closeness to the coframe. Thus after restriction the image below the missing face is a graph cylinder
$$
        \mathcal D=\{(r,z): z\in B,\quad f_-(z)<r<f(z)\}             \tag{7}
$$
with Lipschitz graphs separated by a positive gap. The top corresponds bi-Lipschitzly to the original missing graph by completion of the two bi-Lipschitz maps. Here $z$ denotes the three **new** spatial coordinates. We return to the original units. These arguments give the same assertions on any smaller neighborhood of the chosen graph point.

Even reflection in $r=f(z)$ supplies a $W^{1,P}$ extension of the metric components on a small box, by Lipschitz flattening and the usual scalar reflection. It is continuous by Morrey. Nondegeneracy at the graph follows from uniform inverse bounds on the original side. Hence locally this is a continuous Lorentz metric. In these coordinates $d\tau=-T^\flat$ is itself $W^{1,P}$, with continuous boundary values. Take the time coordinate vector future timelike throughout by the coframe closeness.

At a graph point, no sequence of differences from it to other graph points tending to it can have a limiting **timelike** unit Euclidean direction. Indeed if there were such a pair sufficiently close, its chord would be uniformly timelike in the extended metric, and would remain so after small changes of endpoints. Start just below the later point and end just **above** the earlier point, tracing the timelike chord backwards to first exit. That exit would be a missing point on a past causal segment from an existing point, excluded by the compactness argument. We can take slightly smaller boxes to avoid side and lower edges. The same proof works for two moving graph points with common limit. Hence every tangent plane at a differentiability point is non-timelike.

Finally, if $F$ is injective on a neighborhood on the open side, attach the small extended box to $M$ by identifying every point of its part below the graph with its $F$-image. The identification is a diffeomorphism of open sets. The only potential Hausdorff failure would be a sequence approaching the graph inside the box with corresponding images converging in $M$, impossible by the first paragraph. The resulting smooth manifold is connected, Hausdorff and second countable, and the two metrics agree on the overlap. The chosen observer has an endpoint on the added graph. This proves the first assertion of Theorem 1.

## 3. Common domains for bounded returns

Use a smaller chart as in (7), with Euclidean norms. We write $F$ also in this chart. Fix a compact portion of the interior of the top, a little away from the sides, and a bound $B_0$ for $E$ at a return. Constants in this section may depend on both. For a local branch $\Phi$ of $F^{-1}F$ taking $x$ to $y$ at a return, write $E(X)=E(X,\Phi X)$, using the same formula including at equality if necessary. Since $\Phi$ is an isometry in the interior, comparison by $G$ gives
$$
    |D\Phi|+|(D\Phi)^{-1}|\le C E,\qquad
                       |dE|\le C E^2.                             \tag{8}
$$
For the first, apply the Lorentz boost bound to the two unit vectors, and for the second differentiate the inner product in the common spacetime along a variation. One term costs $CE$ by (1) in the first frame, the other $CE|D\Phi|$ in the second frame. This also proves (8) along continuations without any prior domain for the branch.

Suppose $x_j,y_j\to e$ on that top with $E(x_j,y_j)\le B_0$. Choose a fixed sufficiently narrow round past cone of depth $d_0$ in these coordinates, with axis $-\partial_r$, and denote such an open cone with vertex $a$ by
$$
       C(a)=\{(r,z):0<r_a-r<d_0,\quad
                                  |z-z_a|<c_2(r_a-r)\}.
$$
Choose $c_2$ so all its directions are uniformly past timelike and $c_2\operatorname{Lip}(f)<1/2$. The cones $C(x_j)$ lie in the interior chart for large $j$. Continue the branch from $(x_j,y_j)$ along all radial lines in $C(x_j)$. By (8), after reducing $d_0$ uniformly we have $E\le 2B_0$ throughout. The image displacements are bounded by $C B_0$ times source displacements, so no lower or side edge is reached. Loss at a missing point is impossible by §2. Thus the branch $\Phi_j$ exists on this whole cone. Smooth dependence follows from continuation of local inverses on the compact segments, so (8) applies everywhere. No injectivity of the whole branch is needed. A branch cannot meet the identity there, since equality is open and closed along any continued segment by local invertibility.

Pass to a subsequence on the slightly narrower cone $C_e$ with vertex $e$, half the depth and half the aperture. On compact subsets of it the maps are eventually defined. Their images stay in relatively compact subsets of the **open** chart on any such compact set. Indeed an image tending to the top would have images in $M$ accumulating by $F\Phi_j=F$, contrary to §2. By (8) and compact exhaustion there is a limiting branch $\Phi_e$ on $C_e$. In detail one can use Arzelà–Ascoli there and then local inverses of $F$, so the branches eventually agree exactly on a neighborhood of any fixed point of $C_e$ on this subsequence. In particular the limiting branch is smooth, different from the identity everywhere, and satisfies
$$
         F\Phi_e=F,\qquad E\le 2B_0,\qquad
                        |\Phi_e(X)-e|\le C B_0|X-e| .              \tag{9}
$$
Only the last assertion expresses boundary fixing, along this restricted cone.


## 4. A spacelike derivative at the vertex

Use the scalar
$$
                       \rho_e=\tau\circ\Phi_e-\tau .
$$
It tends to zero at $e$. Put $U=(D\Phi_e)^{-1}T(\Phi_e)$ in the cone. Then $d\rho_e=T^\flat-U^\flat$ and
$$
              g^{-1}(d\rho_e,d\rho_e)=2(E-1).                     \tag{10}
$$
The covariant Hessian of $\tau$ is bounded by (1). The covariant Hessian of $\tau\circ\Phi_e$ is the pullback of that Hessian, bounded by $C B_0^2$ by (8)–(9). Thus in the source coordinates alone
$$
              |D^2\rho_e|\le C_{B_0}(1+|\Gamma(g)|) .              \tag{11}
$$
The right hand side is $L^P$ on the whole graph cylinder. This is why the argument does not require any integral estimate on the multiplicity of $\Phi_e$. On the cones of fixed shape Morrey gives a uniform $C^{0,\alpha}$ bound for $d\rho_e$ through the vertex, $\alpha=1-4/P$. In particular there is a covector $m_e$ with
$$
 \begin{aligned}
     |d\rho_e(X)-m_e|&\le C |X-e|^\alpha,\\
     |\rho_e(X)-m_e(X-e)|&\le C |X-e|^{1+\alpha}.                  \tag{12}
 \end{aligned}
$$

We claim $m_e$ is **strictly** spacelike. In choosing the box in §2 one can and does take the components of $T$ sufficiently close to the time axis so the past observer ending at $e$ belongs to the narrower cone on a short final interval. Indeed the graph Lipschitz bounds and the angle of a fixed timelike cone in the chart are uniform as $a,\eta$ decrease, while the angular deviation tends uniformly to zero. Equivalently tilt the cone axis to the limiting $T$ after a constant linear change. By (10), if the claim failed we would have $E\to1$. Along this observer both $T$ and $U$ are geodesic fields for $g$, and
$$
        |T E|=|g(T,\nabla_T U)|
             =|g(T-E U,\nabla_{T-E U}U)|\le C(E^2-1).
$$
Here $|\nabla U|_{G_U}$ is bounded by (1) through the isometry, $G_U=g+2U^\flat\otimes U^\flat$. Gronwall from the finite final time forces $E=1$ on the short interval. The image by $\Phi_e$ of that interval therefore also follows $T$ with the same unit speed. By (9) it ends at the same point of the abstract graph. In the original parameters the label is constant on each such line and $h$ increases at speed one, so the lines coincide with the same parametrization. This contradicts the nonidentity in §3 and proves the claim.

## 5. Size of the exceptional set

For each exceptional $e$ choose one limiting branch as in §3 and choose an anchor $A$ with rational coordinates in $C_e$. Group vertices by the pair $(A,\Phi_e(A))$. There are only countably many possibilities since for each $A$ the fiber over $F(A)$ is discrete in a second countable manifold. At two vertices $e,e'$ of a common group the branches agree on the intersection of the two cones. This intersection is convex and contains $A$, and equality is open and closed there. For $d=|e-e'|$ sufficiently small it contains a point within $C d$ of both vertices, by moving back a sufficiently large multiple of $d$ from their midpoint along the common time axis. Applying (12) at this point gives
$$
        |m_e-m_{e'}|\le C d^\alpha,\qquad
                             |m_e(e'-e)|\le C d^{1+\alpha}.        \tag{13}
$$

Fix any $e$ of this group. By strict spacelikeness there is a timelike line in $\ker m_e$. Let $\Pi$ be projection to a two-plane with kernel the span of that line and any vector outside $\ker m_e$. On the group in a sufficiently small ball around $e$, the restriction of $\Pi$ is bi-Lipschitz onto its image. Otherwise there are pairs of distinct group points tending to $e$ whose unit difference vectors converge to a vector annihilated by $\Pi$ and by $m_e$, the latter by (13). It would be timelike, contradicting the moving-pair assertion after (7). A countable subcover gives the claimed Lipschitz images in the chart. The bi-Lipschitz parameter correspondence gives the same conclusion in label space. One uses countably many charts, interior top portions and positive integer boost bounds to exhaust all cases. Lipschitz images here can be included in countably many compact null sets by restricting to bounded parameter pieces and extending by continuity to their compact closures. This proves Theorem 1 part 2 including meagreness.

## 6. Unbounded returns for individual observers

Under the inextendibility in Theorem 1 take $P>\max(p,8)$. By part 1, for every $q\in Q_f$ there are returns converging to $e(q)$ in both variables. By part 2, off a meagre null set, the boosts of **any** such sequence tend to infinity. This does not yet keep the first label fixed.

In the original coordinates let $\mathcal O_j$ consist of labels $q\in Q_f$ having a return $x=(h,q),y$ with
$$
            |x-e(q)|+|y-e(q)|<1/j,\qquad E(x,y)>j .
$$
Each is open by local inversion at $y$, smoothness of the velocities and continuity of $L$. Each is dense by taking a nonexceptional label in any given open set and sufficiently close returns there, allowing the first label to move slightly. Thus their intersection is residual and gives (3), passing to a subsequence for the strict increase of times.

For the causal assertion first consider an endpoint $e$ with a sequence of returns tending to it of boosts $E_j\to\infty$. Lift the first observer backwards from those events, starting at the **second** preimages. Use $\tau$ in the second chart as time. If $X$ denotes the lifted unit tangent and $E=-g(T,X)$ there, then
$$
           |d\log E/d\tau|\le C
$$
by (1) and the geodesic equation. On a uniform small backward interval of $\tau$ the lift has bounded coordinate speed in this time and $E\ge c_3 E_j$. It exists throughout by the same continuation as in §3. Indeed the proper time used on the original observer is at most $C/E_j$, so it has ample room to the past, and the second preimage stays in the chart with side and lower margin. The first parameters tend uniformly to $e$. Consequently the limit of a uniformly converging subsequence on the second side lies entirely on the missing graph. An interior point would give an accumulation in $M$ for the first parameters, excluded in §2. The limit is past causal for the extended continuous metric by the closed convex cone comparison in arbitrarily small neighborhoods, and nonconstant since $\tau$ is its parameter. Explicitly one may enclose all the local past cones in any slightly enlarged constant past cone at the given point, integrate displacements over short subintervals and then narrow the enlargement when taking derivatives. The function $\tau$ extends Lipschitzly with continuous differential from the open side and $T$ is uniformly timelike. For any other endpoint use such arcs from nearby nonexceptional endpoints and compactness again, taking a uniform short time interval on a smaller chart. At a differentiable graph point the secants of this past arc have a nonzero causal limiting direction after normalization. The tangent plane is non-timelike by §2 and contains this direction, so it is null. This proves part 3.

## 7. Starting with a bundle of velocities

For Theorem 2 choose a proper time $s_0<L_0$ sufficiently close to $L_0$. At the corresponding event take a small smooth spacelike disk orthogonal there to the given geodesic, with vanishing second fundamental form at the center, using normal coordinates at this ordinary interior point. Take the normal congruence from this disk. By local smooth dependence and transversality back to $S$ the starts pulled back to $S$ lie in the prescribed neighborhood, and the preceding durations $s(z)$ are near $s_0$ on a sufficiently small disk. The map to initial states there is a smooth embedding after restriction, by the flow between two sections transverse to the geodesic flow.

On existing prefixes of remaining length at most $D_1$ with $s(z)+D_1<D$, the electric primitive in a parallel rest frame is bounded by $2K$ by subtracting the value at the new disk. Choose a sufficiently small $D_1$ depending only on $K$ and $D-L_0$, then $s_0$ close enough that $L_0-s_0<D_1/2$, then shrink the disk. In coordinates orthonormal at the center we have uniform initial metric comparison and initial shape operator of norm at most one by shrinking. For a normal Jacobi variation $J$ write $A$ for the primitive from this disk, $Z=J'-AJ$. In a parallel frame
$$
                 J'=A J+Z,\qquad Z'=-A Z-A^2 J.
$$
Initial $|J'|\le |J|$, hence on this short interval $|J'|\le C_K |J(0)|$ and $|J-J(0)|\le C_K D_1|J(0)|$ with $C_KD_1<1/2$. These are purely spatial variations. Thus the normal map is a local diffeomorphism with uniform comparison, $|\nabla T|_G$ is bounded, and $-T^\flat=dh$ by the geodesic equation. This verifies (1). Apply Theorem 1 with cutoff $D_1$. The finite label set includes a neighborhood of the center by §2, and the duration shift $s(z)$ on returning to the original starts is smooth. This proves Theorem 2.

**Scope.** The conclusion concerns extension of the metric, not a globally hyperbolic vacuum continuation. Inextendibility does not force a blowup of the signed integral on a single prescribed geodesic by this argument. The obstruction left here is quantitative recurrence of other observers with diverging relative energy at almost coincident parameters. A topological assumption on the whole initial surface alone has not been used to rule this out.
