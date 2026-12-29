# Open sets of fillings with an assigned exact vacuum exterior

**Paper argument for audit, 29 December 2026.** The input on causal boundaries in §2 is the exterior criterion in the research note *Complete future null infinity from a timelike field near a single outgoing hypersurface* (exterior-delay.md, Theorem 2, part 1). We make that dependence explicit. This is not an independent proof of the exterior criterion. The input on evolution of small maximal data is Bieri's stability theorem. The constraint gluing uses Mao–Oh–Tao. No statement here has been certified in the proof assistant.

## 1. Assertion and scope

Use the marked smooth one-ended vacuum constraint space $\mathcal D$ on $\mathbb R^3$ of [critical-ends.md](critical-ends.md), with all weights $p_{m,1}$ finite. The topology, **including for the open sets in the conclusion**, is the original smooth topology of these weighted seminorms on differences. Use $p_{m,\sigma}$ as defined in [charge-closure.md](charge-closure.md) and set $N_{m,\sigma}(g,k)=p_{m,\sigma}(g-e,k)$. All affine tests are on the maximal globally hyperbolic vacuum development (MGHD). We use the initial unit future normal $T$ and the outward unit normal $N$ to each rim in its slice.

Let $W$ denote the following assertion. There is a single smooth connected relatively compact domain $B_0$ in the marked initial surface $\Sigma$ such that its entire family of outward $T+N$ normals generates $\partial J^+(B_0)$ at every positive affine time. For each $A>0$ there is a smooth connected relatively compact $B$ containing $\overline B_0$ in its interior such that every inward $T-N$ normal from its rim reaches that outgoing boundary at positive affine time and continues to generate $\partial J^+(\Sigma\setminus B)$ for at least $A$ further affine units, having generated it up to the crossing as well. This uses the lateral boundaries in the future, as in [Christodoulou, A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf#page=5). The construction works with strict extra length and spherical rims. The choices transfer to every marked representative by Cauchy uniqueness.

**Proposition, with the stated exterior input.** Fix $\tfrac12<\sigma<1$. There is $\epsilon_\sigma>0$ such that the open set
$$
  \mathcal U_\sigma=\bigcup_{L>0}
     \left\{d\in\mathcal D:
           N_{30,\sigma}\big(g(L\cdot),Lk(L\cdot)\big)<\epsilon_\sigma\right\}   \tag{1}
$$
consists of future causally geodesically complete data satisfying $W$. For each prescribed $b\in\mathcal D$ of timelike four-momentum and each sufficiently large $L$, there is $c_L\in\mathcal U_\sigma$ with
$$
   c_L=(e,0)\quad (|x|<2L),\qquad c_L=b\quad (|x|>32L).                \tag{2}
$$
In particular the image of this open set under the leading-tail projection contains **every timelike class**, and it includes points with every assigned timelike exact end. The *center* of each neighborhood in (2) has the prescribed end. Equality to a specified end is not an open condition.

This is a filling result with no control of the old compact interior. It is compatible with the existence of open sets of data containing trapped surfaces disjoint from (1). In particular this argument will not prove density in any neighborhood containing only data with a strictly trapped surface. No assertion that the full property $W$ is open is made. For related interior gluings with a different conclusion see [Bieri–Chruściel, Theorem 6.1](https://arxiv.org/abs/1612.04359), on future-complete null hypersurfaces in the development of the original end.

## 2. A slice transfer for smooth large cuts

The precise exterior statement used below is as follows. Start with smooth complete vacuum data on $\mathbb R^3$, $g-e=O_8(r^{-\sigma})$, $k=O_7(r^{-1-\sigma})$, $\sigma>1/2$. Suppose a smooth future Cauchy time starting there runs to infinity, with unit normal $T_*$, lapse bounded above and bounded away from zero, and
$$
   |\mathbf D T_*|_{\mathbf g+2T_*^\flat\otimes T_*^\flat}\le C/(1+t)
                                                                     \tag{3}
$$
on all sufficiently late slices. Then the outgoing reference may be taken to be a sufficiently large initial coordinate sphere, and for every $A$ **all sufficiently large** concentric spheres pass the inward test. This is the $j=0$ case of the exterior criterion above. The lower exterior slope allowed in that theorem is strictly positive for any two finite positive lapse bounds. The area label there strictly increases with coordinate radius for large radii by the first derivative decay. We use the availability of an arbitrarily large initial reference in that far exterior construction.

We first prove a transfer assertion. Let a vacuum neighborhood have coordinates $(s,x)$, $|s|<c\rho(x)$ with $\rho=(1+|x|^2)^{1/2}$, metric $-ds^2+h(s,x)$ uniformly close to Minkowski, and speed $|dx/ds|\le2$ for causal curves. Take $c<1/10$. Suppose the metric after division by $R^2$ and pullback by $(s,x)=(Rz,Ry)$ tends to Minkowski in $C^3$ on every fixed smaller annular slab with $1/3<|y|<3$. Suppose $\Sigma=\{s=0\}$ and $\Sigma_*=\{s=u(x)\}$ are Cauchy, $|u|<c\rho/8$, $|\partial u|<1/4$, and $u(Ry)/R\to0$ in $C^3$ on these annuli. We require the slab to be causally convex in the ambient spacetime and the graphs below to be Cauchy. These facts are verified for our use in §3.

Assume the conclusion of the exterior input on $\Sigma_*$ for a sufficiently large fixed coordinate reference and all sufficiently large enclosing coordinate spheres. Then $W$ holds on $\Sigma$. The height $u$ may change sign and may be unbounded.

**Local null fronts.** Choose $\eta$ strictly between $c/8$ and $c/4$, decreasing the original slab constant in its construction if needed. Use the upper Cauchy graph $H=\{s=\eta\rho(x)\}$. At each sphere $|x|=R$ in $\Sigma_*$ consider the future outgoing and incoming null normal flows separately, including a short backward extension of each. In scaled variables their spatial positions at time $z$ converge in $C^1$ in $(z,n)$ to $(1\pm z)n$, $n\in\mathbb S^2$. This follows from the geodesic equation with $z$ as parameter, transversality to time, the convergent initial normals, and differentiation in the initial point. The smooth flows exist throughout $|z|\le c/2$ on a fixed interior annulus for large $R$. The scaled limiting metric is flat and the initial graph is horizontal in the limit. In particular the sections by $s=0$ and by $H$ are smooth radial graphs. For $H$ the limiting scaled radius is $1/(1\mp\eta)$ and the intersections are transverse. The projection to angular directions has invertible derivative and degree one by $C^1$ closeness, hence gives a diffeomorphism. On $s=0$ use the bounded side of the new rim. The normal flow is null and orthogonal to its transverse sections by the first variation identity. On $\Sigma$ its sign is the original one by convergence to the flat case.

**Actual boundary on the short segment.** For either initial graph $\Gamma=\Sigma_*,\Sigma$, let $K$ be the closed bounded starting side for the outward flow or the closed exterior side for the inward flow, using the corresponding rim on $\Gamma$. The trace $J^+(K)\cap H$ is closed because $\Gamma$ is Cauchy and initial shadows of compact sets are compact. Its relative boundary consists only of points on the null front from the rim. Indeed a causal connector to a frontier cannot be timelike, have a corner, or start in the interior of the allowed side. First variation gives the indicated future normal at the edge. A generator from a rim of radius comparable to $R$ reaches $H$ inside the annular slab used above. More explicitly, if it reaches $H$ at $x_1$ from $x_0$, then
$$
             |x_1-x_0|\le2\big(\eta\rho(x_1)+c\rho(x_0)/8\big),
$$
and the entire joining portion satisfies the same spatial bound. Thus the only possible frontier is contained in the smooth radial sphere on $H$ already constructed. The bounded and unbounded sides of that sphere are connected. The causal trace occupies one of these sides and misses the other, as seen by testing $x=0$ and arbitrarily distant $x$ with vertical timelike lines and the same speed bound. It follows by closedness that its boundary is the **whole** sphere and that the two initial graphs produce the very same closed trace on $H$. This argument excludes competitors from outside the local normal chart. Each generating portion up to $H$ is on its corresponding boundary by push-up, since its endpoint on $H$ is on the frontier.

**Continuation.** Above $H$ the two causal futures are identical by cutting and concatenating causal curves at $H$. Consequently their lateral boundaries coincide there. For an outgoing open domain using its closure gives the same lateral boundary, by approximation and push-up. For the incoming front the causal future of the closed exterior is complementary to the positive-time dependence region, by the Cauchy property. This is why identification of the two causal traces suffices.

Use the fixed outgoing reference first, then the incoming construction for $R$ tending to infinity. The new fixed outgoing rim is enclosed by each sufficiently large new incoming rim. Before $H$ the outgoing portion stays in a fixed bounded region while the incoming portion stays on an annulus of size $R$. The original crossings for large $R$ must therefore lie above $H$, where they are also crossings for the new fronts. On extending the affine tangent from $\Sigma_*$ to $\Sigma$, its energy against the future unit normal of $\Sigma$ is $1+o(1)$ uniformly on the sphere as $R\to\infty$, by the same scaled ODE. The factor is positive and bounded on the fixed reference. Replacing the tangent by the initial unit-energy normalization changes lengths along each common geodesic by one constant factor. Requesting $2A+1$ on $\Sigma_*$ therefore supplies more than $A$ on $\Sigma$ for all sufficiently large $R$. Outgoing affine completeness is unchanged. No unproved invariance under arbitrary changes of Cauchy hypersurface is used.

## 3. Reducing small nonmaximal data to a maximal slice

Suppose $N_{30,\sigma}(d)<\epsilon$. In this section the scale has already been fixed. Constants may depend on $\sigma$. We give details because the maximality hypothesis of the global stability result is substantive.

**Short spacetime.** The smooth local vacuum Cauchy theorem in harmonic coordinates gives on $|t|<c_0\rho(x)$ a reduced solution with metric error bounded in scaled $C^{18}$ by $C\epsilon\rho(x)^{-\sigma}$. Here the scale at $x$ is $\rho(x)$, and metric components are those in length coordinates. One proof is to take balls of radius a fixed small multiple of $\rho(x_0)$ about each $x_0$, using the same wave-coordinate initial lapse one, shift zero and time derivatives fixed by $k$ and the harmonic constraints. In scaled variables the input errors and their Sobolev norms to the needed order are $O(\epsilon\rho(x_0)^{-\sigma})$ on fixed balls. Cut off those reduced data on larger balls and use the ordinary local quasilinear wave energy estimates about the constant solution on smaller cones. The reduced equations have a uniform lifespan there and speed $<2$ for small $\epsilon$. Domain uniqueness on cones of this larger speed gives a single metric on the stated slab, and propagation of the harmonic constraints gives vacuum on it. The high fixed order leaves room for Sobolev embedding, the equation for time derivatives and the coordinate conversion.

Follow the normal geodesics to put a smaller slab in Gaussian form. The ODE and its differentiated equations preserve the estimates in scaled $C^{16}$ on a smaller fixed width, with Gaussian map close to $(s,x)\mapsto(s,x)$. More explicitly, the first derivative error is $O(\epsilon\rho^{-\sigma})$ and the position error is $O(\epsilon\rho^{1-\sigma})$. Two putative preimages of one point have comparable radii and spatial separation at most $C\epsilon$ times that radius. Both are in one of the larger local scaled neighborhoods, where the derivative bound gives injectivity along the line segment between them. On the bounded central region use the same argument with scale comparable to one. Thus we may take a Gaussian slab $|s|<c\rho$, $c<1/10$, with
$$
  \mathbf g=-ds^2+h(s,x),\qquad
  |\partial_{s,x}^j(h-e)|\le C\epsilon \rho^{-\sigma-j}\quad(0\le j\le15).
                                                                      \tag{4}
$$
Decrease $c$ first and then $\epsilon$ for this construction.

This is itself a globally hyperbolic development. The $s$-speed bound $|dx/ds|\le2$ implies that an inextendible future causal curve reaches the upper boundary in finite coordinate time and in the past the lower one. Indeed $s-c\rho(x)$ is strictly increasing at rate at least $1-2c$ in the future, and finite-time spatial limits exist by the speed bound. Likewise for $s+c\rho(x)$. Any graph strictly inside with slope $<1/4$ and absolute height bounded by $c\rho/2$ meets every such curve exactly once. This includes $s=0$ and $H$ of §2. In the MGHD the slab embeds by the Cauchy theorem. Each connected portion of an inextendible causal curve in the open slab is inextendible in the slab, and so meets $s=0$. Since that surface is Cauchy in the MGHD, there is exactly one such portion. This proves causal convexity and the Cauchy property in the MGHD for all these graphs. In particular the MGHD also represents the maximal development of the induced graph data, by Cauchy uniqueness and maximality.

**The maximal graph.** Put $\delta=1-\sigma\in(0,1/2)$, choose $\alpha=1/2$, and define $C^{j,\alpha}_\delta$ by the norm
$$
 \sup_{x_0}\rho(x_0)^{-\delta}
       \|u(x_0+\rho(x_0)\,\cdot)\|_{C^{j,\alpha}(B_{1/8})}.
$$
We use the subspace $u(0)=0$. The ordinary Laplacian is an isomorphism from that subspace in $C^{12,\alpha}_\delta$ to $C^{10,\alpha}_{\delta-2}$. A bounded inverse is
$$
 f\longmapsto -\frac{1}{4\pi}
          \int_{\mathbb R^3}\left(\frac{1}{|x-y|}-\frac1{|y|}\right)f(y)\,dy .
$$
For $|y|>2\rho(x)$ the absolute kernel costs $C|x||y|^{-2}$, giving a bound by $C_\delta\rho(x)^\delta\|f\|$ because $\delta<1$. The inner bound at the same order follows by splitting near $0$ and $x$, using $\delta>0$ for the subtracted kernel. The formula vanishes at $0$ and solves the equation distributionally. Interior Schauder estimates on scaled balls give the asserted norm bound. The kernel consists of constants before pinning, by the gradient estimate for entire harmonic functions of sublinear growth.

Write $\mathcal M(u)$ for the mean curvature of $s=u(x)$ with the sign giving derivative $\Delta$ at the horizontal graph in Minkowski space. From (4),
$$
 \|\mathcal M(0)\|_{10,\alpha,\delta-2}\le C\epsilon,\qquad
 \|D\mathcal M(u)-\Delta\|_{\mathcal L(C^{12,\alpha}_\delta,C^{10,\alpha}_{\delta-2})}
                \le C(\epsilon+\|u\|_{12,\alpha,\delta}) .           \tag{5}
$$
For the second bound, in a ball of scale $R=\rho(x_0)$ use $U(y)=u(x_0+Ry)/R$. Its local $C^{12,\alpha}$ size is at most $R^{-\sigma}\|u\|$. Multiply the mean curvature by $R$. The scaled expression contracts the ambient covariant derivatives of the graph tangent fields with the inverse graph metric and the unit normal. Thus it is a smooth function of the scaled metric and its first derivatives evaluated at the graph, $DU$ and $D^2 U$, affine in $D^2U$, with denominators bounded away from zero for small inputs. Differentiating in a graph direction costs its scaled norm $R^{-\sigma}\|v\|$. Derivatives through the evaluation of the metric use at most two further ambient derivatives in the local Lipschitz estimate. Hölder multiplication and composition on the smaller balls give (5) after undoing the factor $R$. The pinned norm controls both the undifferentiated height and its derivatives. No bounded-height inverse of the Laplacian is required.

The self-map $u\mapsto u-\Delta^{-1}\mathcal M(u)$ contracts a closed pinned ball of radius $C'\epsilon$ for large fixed $C'$ and then sufficiently small $\epsilon$. Its fixed graph is smooth by local elliptic regularity. The graph height satisfies the bounds of §2 and §3, including $u(Ry)/R=O_{C^3}(\epsilon R^{-\sigma})$. The induced maximal data satisfy
$$
   g_*-e=O_{10}(\epsilon\rho^{-\sigma}),\qquad
       k_*=O_9(\epsilon\rho^{-1-\sigma}) .                            \tag{6}
$$
This follows directly from $g_*=h(u,x)-du^2$ and the second-form formula used in (5). They are complete by uniform comparability and solve both constraints by Gauss–Codazzi.

## 4. Global maximal time and the lapse bound

Use [Bieri, *An Extension of the Stability Theorem of the Minkowski Space in General Relativity*](https://arxiv.org/abs/0904.0620v2), Definition 2, (14)–(18), Definition 14, Theorem 3 and the global estimates in §§5.2–5.3. See also Bieri's monograph, *Extensions of the stability theorem of the Minkowski space in general relativity*, Part I, AMS/IP Studies 45 (2009). We spell out the bounds used. With length scale one and origin zero the smallness functional (16) for (6) is bounded by
$$
             C\epsilon^2\int_0^\infty (1+r^2)^{-\sigma}\,dr.
$$
Indeed $|\nabla^j k_*|\le C\epsilon\rho^{-1-\sigma-j}$ for $j\le2$ and $|\nabla^j\operatorname{Ric}(g_*)|\le C\epsilon\rho^{-2-\sigma-j}$ for $j\le1$. Intrinsic distance is comparable to coordinate distance. The integral is finite since $\sigma>1/2$, and (6) gives the strict little-oh falloff. These are maximal data.

The global stability input gives future causal geodesic completeness and a normalized maximal foliation from $\Sigma_*$ with lapse $\Phi\to1$ at spatial infinity. The estimates needed from it, for small output size $\epsilon_0$, are
$$
    \|k(t)\|_{L^2(g_t)}\le C\epsilon_0,\qquad
    \|\,|k(t)|+|\nabla\log\Phi|\,\|_{L^\infty(g_t)}
                       \le C\epsilon_0/(1+t).                         \tag{7}
$$
Here $k(t)$ belongs to the maximal foliation. These are the order-zero $K$ and $L$ bounds of (50)–(53), (103)–(109), (111)–(116) with $p=2$ for $K_0$ and $p=\infty$ for $K_0,L_0$ for the suprema. Use $r_0(t)\asymp1+t$ (the propagated radius estimate (135)), and $r\ge r_0(t)/2$ in the exterior. Only one power of inverse radius is used in the exterior suprema. The input smallness may be reduced for sufficiently small bootstrap size $\epsilon_0$. We use only the derivative of $\log\Phi$ in (7). We include an argument for the lower lapse bound to avoid inferring it from a gradient bound on a noncompact slice.

Since $\Delta_{g_t}\Phi=|k(t)|^2\Phi$ and $\Phi\to1$ at infinity, $0<\Phi\le1$ by positivity of the lapse and the maximum principle. In normal transport the volume element is constant in $t$ by maximality, and $\partial_t g_t=\pm 2\Phi k(t)$ according to sign. The normal flow identifies the Cauchy slices, so
$$
   (1+t)^{-C\epsilon_0}g_*\le g_t\le (1+t)^{C\epsilon_0}g_* .
$$
Equivalently, on each finite interval of the global maximal construction these are uniform metric and speed bounds in the transported labels. The Euclidean Sobolev inequality therefore costs at most $C(1+t)^{C\epsilon_0}$ for the $L^6$ norm in terms of the gradient $L^2$ norm. Test the lapse equation by $(1-\Phi-\eta)_+$, compactly supported for $\eta>0$, and let $\eta\downarrow0$. One obtains
$$
       \|1-\Phi\|_6\le C(1+t)^{C\epsilon_0}\|k(t)\|_2 .
$$
At a point with deficit $d=1-\Phi>0$, the gradient bound from (7) and metric comparison give deficit at least $d/2$ throughout a **coordinate** ball of radius $c d (1+t)^{1-C\epsilon_0}/\epsilon_0$. Its volume is bounded below by a fixed multiple of its Euclidean volume since the volume element is preserved. The last two estimates give
$$
                  d\le C\epsilon_0 (1+t)^{-1/3+C\epsilon_0}.
$$
Thus $\Phi\ge1/2$ after making the input small enough. This argument only needs (7), metric comparability at time zero and the normalized maximal lapse equation.

For the future unit normal $T_*$, the spatial components of $\mathbf D T_*$ are the second form up to sign, the acceleration is $\nabla\log\Phi$, and the remaining contractions with $T_*$ vanish. This proves (3) everywhere. Apply the exterior input on $\Sigma_*$, then §2 to return to $\Sigma$. The conclusion is the full affine boundary test for this small-data class. Affine completeness of geodesics alone was not used to infer generation.

## 5. Prescribing the end

For any fixed $L>0$, the invariant dilation $d\mapsto d^{[L]}=(g(L\cdot),Lk(L\cdot))$ is a continuous automorphism of the original data space and $N_{30,\sigma}$ is continuous there. Spacetime scaling and the spatial relabeling preserve causal boundaries and multiply all unit-normal affine lengths by the same fixed positive factor. Consequently the small-data argument proves the assertion about the whole open union (1). It also gives the following useful extra fact. In each development from (1) the outgoing reference rim can be taken outside any prescribed compact subset of the marked initial surface, with the entire exterior side disjoint from that subset. This follows from the arbitrarily large coordinate references in §2 and the radial graph construction.

Apply [Mao–Oh–Tao, Theorem 1.7 with persistence as in Remark 1.9](https://arxiv.org/abs/2308.13031) with $s=34$ to flat data on $A_1$ and $b^{[L]}$ on $A_{32}$, where $A_j=\{j<|x|<2j\}$. The estimates (7) of [charge-closure.md](charge-closure.md) give translation jump $8\pi Q(b)/L+O(L^{-2})$, first moments $O((1+\log L)/L^2)$ and sum of squared input norms $O(L^{-2})$. The future timelike margin is fixed once $b$ is fixed. The resulting smooth bridge on $1<|x|<64$ has $H^{34}\times H^{33}$ error $O_b(L^{-1/2})$ in these rescaled variables. The exterior of $b^{[L]}$ costs $O_b(L^{-1})$ in $N_{30,\sigma}$ there and farther out. Sobolev embedding gives
$$
                  N_{30,\sigma}(c_L^{[L]})\le C_b L^{-1/2}.
$$
This constructs (2). It proves the proposition with the exterior input in §2.

## 6. Compact changes of the initial slice

Here is a stronger version of the realization assertion.

**Corollary.** Let $a$ be any zero-charge datum and $b$ any timelike datum of $\mathcal D$. For all sufficiently large $L$ there are data $d_L$ agreeing with $a$ on $|x|<2L$ and $b$ on $|x|>32L$, lying in the **ambient interior** of the set of future causally geodesically complete data satisfying $W$. In addition *each* zero-charge datum itself is in that ambient interior. This assertion uses the same evolution and exterior inputs as the proposition.

We justify the compact slice operation. In a smooth globally hyperbolic spacetime suppose a smooth spacelike embedding of $\mathbb R^3$ agrees off a compact set with the marked Cauchy surface and is a compact modification of it. It is Cauchy. For example, project by a complete timelike flow in a Cauchy splitting based on the marked surface. The projection of the embedding is a proper local diffeomorphism equal to the identity near infinity. It is a global diffeomorphism by the covering property. In the splitting the new surface is a graph of bounded height over the old spatial labels. Each inextendible causal curve crosses by the Cauchy time, and all crossings must have the same strict direction since the graph is spacelike with the continuous choice of time orientation. This proves the claim. The same argument applies to a proper spacelike immersion agreeing off a compact set with the marking and shows it is embedded.

The two MGH developments are identified. Future causal geodesic completeness transfers, since the future tail of any future-inextendible causal geodesic extended maximally in the past lies beyond both Cauchy surfaces. The affine assertion transfers if reference and enclosing rims can be taken enclosing the entire region of change and with both exterior sides in the common part. The rims and initial normalizations then coincide. For the incoming test the closed exterior is the very same source. In the common strict future, causal reachability from the bounded starting side is equivalent for the two slices. In fact extend any witnessing causal curve back through both Cauchy slices. An intersection in the common exterior on one would be the unique intersection on the other, contradicting the bounded-side witness. The argument with slices exchanged gives equality. Every positive portion of a rim normal is in the common strict future because the rim lies on both spacelike slices. This proves equality of the relevant boundaries along the tests.

This transfer is useful at **nearby data** as well. If the modified slice has induced data in (1), the original data belong to the interior stated in the corollary. To see this, take a compact spacetime neighborhood of the modified portion, including a collar on which the embeddings coincide. Enlarge by its compact Cauchy shadows and intervening slabs to the original initial surface, using both time directions as needed. Smooth finite-domain Cauchy stability on this compact region, with the initial marking identified, gives a corresponding spacelike immersion by the same coordinate map for all sufficiently close data. One can use a temporal splitting on the compact enlargement and the local wave gauges for that stability result. On the collar the map is precisely the new initial marking. Thus it extends by the marking outside, and the preceding projection argument makes it Cauchy. Its induced data are close through any specified finite order on the compact part and coincide with the perturbed original data outside. The induced data are therefore still in (1) at the **same** scale. The reference can be taken beyond the entire compact change for each perturbation, by the extra fact in §5. This proves the interior assertion and does not require a common infinite-time evolution chart for the perturbations.

For a zero datum $a$, write $F_a$ for its normalized Minkowski immersion from (10) of [charge-closure.md](charge-closure.md). Use $\iota(x)=(0,x)$ and an increasing smooth cutoff from zero to one between radii $R/2$ and $R$. Interpolate from $\iota$ inside to $F_a$ outside by $\iota+\chi(r/R)(F_a-\iota)$. This yields a spacelike compact change of the original slice for large $R$. The transition in units of $R$ has metric and rescaled second form within $O_j((1+\log R)/R)$ of flat, since $\partial F_a-\partial\iota=O_j(1/r)$ and $F_a-\iota=O(1+\log r)$. Outside, the original data have the stipulated decay and hence the modified slice belongs to (1) at scale $R$. The compact change just proved gives the interior assertion for $a$.

For the first assertion of the corollary glue $a$ itself to $b$ instead of using flat inner data in §5. Its zero charge and the annular decay give the very same bridge bound. In the MGHD of $d_L$, within the dependence region of $|x|<2L$ the geometry is exactly that of the marked Minkowski slice by domain uniqueness. The interpolation just described with $R=L$ lies in that region wherever it changes the embedding. Indeed the normalized immersion is an entire spacelike graph with slope uniformly below one, and on $|x|=2L$ the spatial image has radius $2L+O(\log L)$ and height $O(1+\log L)$. For $|x|\le L$ the interpolated points have spatial radius at most $L+O(1+\log L)$ and height $O(1+\log L)$. Any contact of their causal past or future with the original graph outside $|x|<2L$ is excluded by the flat speed bound, using $r-O(1+\log r)$ for the spatial radius and $O(1+\log r)$ for the height there. Thus the interpolation is available as a compact modification in the given development. In units of $L$ the new inner error is $O((1+\log L)/L)$, the bridge error is $O(L^{-1/2})$ and the outer error is $O(1/L)$ in $N_{30,\sigma}$. This gives membership of the modified slice in (1) and proves the corollary.

## 7. Two checks on the scope

**Cost.** The construction cannot approximate the old zero-charge datum in the stated topology as $L\to\infty$. More precisely for $1/2<\sigma\le1$, $m\ge2$, and fixed endpoints of the corollary, *any* match equal to $a$ on $r<2L$ with total energy $E(b)>0$ requires
$$
                  p_{m,\sigma}(d-a)\ge c L^{\sigma-1/2}
$$
for large $L$. Put $M=N_{m,\sigma}(d)$. If $M\ge c_0 L^\sigma$ the bound follows at once. Otherwise choose $c_0$ small so the end has a uniform positive metric lower bound. Estimate (2) of the charge note now gives $E(b)\le O(1/L)+C M^2 L^{1-2\sigma}$ since the initial flux at $2L$ is that of $a$. Subtracting the fixed finite norm of $a$ gives the assertion. The bridge above, with sufficiently high fixed Sobolev order for each fixed $m$, attains this order. In particular surjectivity on classes does not imply density.

**Sharp change at the half-weight.** Even with the ambient *interior* requirement in the corollary one can approximate $a$ in all $p_{m,1/2}$ by data with the prescribed end $b$. Use the $N$-annulus construction of §6 of [charge-closure.md](charge-closure.md), and make the same compact slice modification inside $L_1$. After dilation by $L_1$, the contribution of the $i$-th annulus to $N_{30,\sigma}$ for a fixed $1/2<\sigma<1$ is bounded by
$$
   C \frac{(L_i/L_1)^{\sigma-1/2}}{\sqrt{N L_1}},
            \qquad L_i/L_1=128^{i-1}.
$$
For any fixed $N$ and derivative order choose $L_1$ sufficiently large to make **all** these errors small. The intermediate ends cost $O(1/L_1)$ in the dilated norm away from the bridges, and the modified core costs $O((1+\log L_1)/L_1)$. The modified data are in (1), proving the original data are interior points as before. First choose $N$ for the desired half-weight accuracy at one finite order, then $L_1$, and diagonalize. The $p_{m,1/2}$ convergence concerns the **unmodified** centers and hence retains the exact old compact restrictions. The weaker topology on this same set is meagre in itself as shown in the charge note.

No step here continues an arbitrary large-data development across a late crossing. In particular these arguments do not show that a prescribed strong neighborhood of a nonzero-charge datum contains any witness to the affine test, and they give no residuality assertion for $W$.
