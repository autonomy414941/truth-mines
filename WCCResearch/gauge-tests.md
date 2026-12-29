# Generic affine completeness with prescribed coordinate and slice tails

**Research argument for audit, 29 December 2026.** We use the quotient and coordinates of [tail-chart.md](tail-chart.md). This is an application to the full arbitrary-reference assertion, without an exhaustion assumption on the enclosing domains. A separate sufficient condition at the end uses exhausting enclosures. The argument compares the same maximal developments along changes of Cauchy surface and uses the original unit-normal affine parameters on both surfaces.

## 1. Statement

In the notation of the chart note write $\gamma=(S,N)\in\mathcal A=\mathcal S\times\mathcal N$ for the two asymptotic coordinate classes. The metric term of a pure spatial change has form $2\operatorname{sym}\partial X$, and the second-form term of a pure slice change has form $-\partial^2 f$. Their potentials can grow logarithmically. The physical tail variable $u\in\mathcal U$ consists of two flat TT classes after subtracting the prescribed four monopoles. The charges are in physical units.

Let $\mathcal D_1$ denote the full critical smooth vacuum data with energy $E=1$ and $|P|<1$. Write $\mathcal D_1^\gamma$ for its subset having the indicated two coordinate classes, and $\mathcal D_{1,P,u}^\gamma$ for a single full leading class there. The latter is a Polish space. Use $W$ for the A26 property with **one** arbitrary bounded smooth connected reference per development, all of whose outward normals generate forever, and the post-crossing incoming tests at all lengths. See [critical-ends.md](critical-ends.md), §8 for the exact convention.

**Theorem 1.** The following statements are equivalent.

1. $W$ holds on a residual subset of the original smooth data $\mathcal D$.
2. $W$ is residual in every $\mathcal D_1^\gamma$.
3. $W$ is residual in $\mathcal D_1^\gamma$ for all $\gamma$ in a dense subset of $\mathcal A$.
4. For **every fixed** $N\in\mathcal N$, for residual $u\in\mathcal U$, and then for residual $P$ in the open unit three-ball, $W$ is residual in $\mathcal D_{1,P,u}^{(0,N)}$.

The residual sets in 4 may depend on the outer variables. Even for a fixed $N$ there is no need for a countable cofinal collection of TT tail shapes. Nor is $\mathcal N$ assumed separable. By the exact replacement result, one may use the nested-reference test in §8 of the critical-ends note separately on the final Polish fibers, using compact changes of one exact exterior per fiber. Condition 4 is an equivalent problem, not a proof that those strategies exist.

### Initial topological reductions

The full data are completely metrizable by [DataBaire.lean](DataBaire.lean). The timelike subset $\mathcal D_+$ is open dense. For density, even at a zero-charge datum the first coordinates of (11) in the chart note, **before** the charge adjustment, give all small variations of the $\mathcal H$ coordinate. Indeed the tangent projection $I-\mathcal R_a P_a$, $P_a=D\Phi_a$, preserves that coordinate on the flat kernel, and the nonlinear correction has only monopole terms. This argument does not divide by the energy. By the open mapping theorem this coordinate map is locally open. The TT tail factor is nonzero. To see this explicitly take a nonzero compact TT tensor on $1<|x|<2$, sum its dilations on disjoint successive shells of radii $4^j$ with metric amplitudes $4^{-j}$, and use zero second component. Such a tensor is obtained by applying
$$
       (\mathsf P_{ik}\mathsf P_{jl}-\tfrac12\mathsf P_{ij}\mathsf P_{kl})C_{kl},
       \qquad \mathsf P_{ij}=\delta_{ij}\Delta-\partial_i\partial_j
$$
to a smooth bump there, for a suitable constant symmetric matrix $C$. The flat divergence and trace vanish by the symbol identities. The symbol is nonzero for a matrix having a nonzero TT part at some frequency, so a suitable bump has nonzero image. A nonzero TT class excludes zero energy by §5 of the chart note. Positive mass with rigidity then gives timelikeness. This proves density.

Dilation $d_\lambda=(g(x/\lambda),\lambda^{-1}k(x/\lambda))$ maps the timelike space homeomorphically to itself, multiplies the four-vector by $\lambda$ and preserves $W$. On the development, constant scaling of the spacetime metric by $\lambda^2$ preserves the connection and causal sets and multiplies unit-normalized affine lengths by $\lambda$. Maximality is preserved by the inverse scaling. The data action is jointly continuous in the weighted topology by differentiating in scale using one extra weighted derivative. Thus $\mathcal D_+$ is the product of positive energy and the normalized space, with $W$ a cylinder. Residuality passes in both directions, for example by ordinary category in the positive-energy factor. All fixed-coordinate subsets used here are completely metrizable by relative closedness in a completely metrizable open set.

We use that $W$ has the Baire property on each of these spaces. In brief, the smooth reference domains are parametrized by the Polish space of regular defining functions on bounded balls described in the critical-ends note. The relation of passing all the strict integer trials with the given reference is a countable intersection of open sets by compact Cauchy comparison, including all causal competitors. Its projection is a Souslin operation on Borel sets, hence has the Baire property. This argument uses separability of the reference parameter, without requiring separability of the data. Equivalently one can use the nested-open-box proof there. Consequently failure of residuality gives a nonempty relatively open patch with residual failure.

## 2. Asymptotic changes of a marked slice

We need a **family** of reversible changes, with bounds independent of how far out the change begins. We give the details because transfer of the geodesic normalization alone would not transfer the generator test.

Let $R\ge1$ and let $\chi_R(x)$ be a smooth radial cutoff, zero through $R$ and one beyond $2R$, with uniformly bounded scaled derivatives. Write $x_R=R\mathbf e_1$. Use smooth $X,f$ with $\partial X,\partial f=O_\infty(\rho^{-1})$. Define
$$
      X_R=\chi_R(X-X(x_R)),\qquad
      F_R=\chi_R(f-f(x_R)+c_*),\qquad \psi_R(x)=x+X_R(x).             \tag{1}
$$
For the future transfer choose $F_R\ge0$. The constant $c_*$ will be chosen independently of $R$ for the families below. For $r\ge R$ and bounds $\|\partial X\|_{l,1}+\|\partial f\|_{l,1}+|c_*|\le B$, where the norms use the indicated pointwise weight one through derivative $l$, one has
$$
       |X_R|+|F_R|\le C B(1+\log(r/R)),\qquad
       |\partial^i X_R|+|\partial^i F_R|\le C_i B r^{-i}
                              \quad(1\le i\le l+1).                 \tag{2}
$$
Use paths along the sphere then radial paths. For large $R$ the map $\psi_R$ is a diffeomorphism, for instance since $\sup|\partial X_R|<1/2$.

The change $G_R(X,f)$ on data first follows the future unit normal geodesic at each label for signed proper time $F_R(x)$, keeping that label. It then pulls back the new datum by $\psi_R$. To invert it, undo the spatial pullback. On the resulting surface, with induced metric $h$ and future unit normal $T'$, form the future unit timelike field
$$
                       V=\sqrt{1+|dF_R|_h^2}\,T'-\operatorname{grad}_h F_R.
$$
Travel for signed proper time $-F_R(x)$ along the geodesic with initial velocity $V$, again with the same label. This is the inverse construction $H_R(X,f)$. In fact in a variation of unit timelike geodesics the inner product of velocity with a variation at fixed time is constant. Evaluation at a graph subtracts the differential of the graph height. The forward velocity therefore has tangential covector $-dF_R$ there, and the inverse operation restores orthogonality. Compare [finite-locality.md](finite-locality.md), §6.1 for the compact case.

**Lemma 2.** Around any fixed smooth datum, for bounded families in finitely many sufficiently high norms in (2), both constructions are defined on uniform neighborhoods for all sufficiently large $R$. Each maps between open sets homeomorphically with inverse as above. They depend continuously on the datum and potentials in the smooth weighted topologies. With the signs of (1), the change of the four coordinates in (2) of the chart note is
$$
              (0,0,[2\operatorname{sym}\partial X],[-\partial^2 f]) . \tag{3}
$$
For the inverse it is the negative. At each fixed order $m$, on a sufficiently high finite-norm neighborhood of the datum, the change in $p_m$ tends to zero with $B\to0$ in sufficiently high finite orders of (2), uniformly for all sufficiently large $R$.

*Geometry of the strip.* We recall the local estimate used in the tilt construction of the critical-ends note, §2. At initial radius $r$ put space and time in units of $r$. On balls of a fixed small scaled radius the initial metric and scaled second form differ from $(e,0)$ by $O(1/r)$ in every given finite order with a corresponding initial bound. The local smooth Cauchy theorem, in wave coordinates with lapse one and shift zero initially, gives the same estimates in a smaller uniform slab, using sufficiently many initial orders for the output in question. Existence of the slab depends on a fixed low order only. Higher orders use differentiated energy estimates there. The normalized Gaussian map and its inverse obey these same scaled estimates by the geodesic equation and its variations. This yields a uniform Gaussian collar of scaled thickness $\epsilon_0>0$ on each smaller ball. In particular the spatial coordinate speeds relative to normal time of causal curves there are bounded by two, after reducing the collar if necessary. On further smaller balls no causal segment starting on the slice and ending near the center at time of magnitude $\ll\epsilon_0$ can leave the collar. In the backward direction toward the slice, the spatial speed bound keeps it in the coordinate ball, and bounded speed gives a limiting point if the curve would stop before reaching normal time zero. The analogous assertion holds in the past. The initial Cauchy intersection is unique. This also establishes consistency of normal labels wherever two small collars are used for the graph. An alleged second normal preimage is connected to the image point by such a causal segment and has to be in the same local Gaussian chart.

By (2) the graphs are inside those collars. In scaled coordinates they are small $C^1$ perturbations of the central slice. The inverse construction using $V$ has the same property, being a small perturbation of the normal flow there. For clarity, in computing its image in the normal chart of the given slice the spatial projection has derivative $I+o(1)$ uniformly on the end, by the equation of variations applied for the times in (2). It agrees with the identity off the changing region in the graph step and is proper, hence is a global diffeomorphism for large $R$. Both surfaces in the graph step are thus single-valued spacelike graphs in the relevant collars.

These changes give genuine Cauchy surfaces even for logarithmically unbounded heights. For the future graph follow an inextendible causal curve from its unique old slice point. If that point is on the unchanged part it already meets the new surface. At a far changed point it remains in a controlled ball until well above the graph, since on this ball all scaled heights are uniformly $o(1)$ and the speed is bounded. Therefore it crosses. If two graph points were causally connected, the past of the later one to the old slice would be in one of the small collars just described. The graph has uniformly small slope in the intervening ball, which excludes that connection. The argument for a past graph uses the time reverse, with the inverse graph expressed over the old normals as above. The pullback has no effect on this property. As a result the maximal developments are identified by geometric uniqueness and the Cauchy property, as in the compact-change argument. More explicitly, if a larger development of the new slice existed, every inextendible causal curve there would meet the new slice and its component in the original open subdevelopment would be inextendible there, hence meet the old slice. There is only one component since every such component has to meet the new slice. The larger development would contradict maximality on the old slice.

*Data estimates.* In the Gaussian coordinates the spatial metric at normal time $t$ differs from the initial one by $O_l(|t|/r^2)$ on annuli, for ordinary scaled spatial derivatives, and the second form by $O_l(|t|/r^3)$. This follows from the scaled spacetime bounds on their time derivatives. Upon evaluation at $t=F_R$, add the differentiated graph contributions. The first form is exactly $g(F_R)-dF_R\otimes dF_R$ in the normal labels. For the second form the unit normal is $(\partial_t+\operatorname{grad}_{g(F_R)}F_R)/\sqrt{1-|dF_R|_{g(F_R)}^2}$. The flat Hessian term in the chosen convention is $-\partial^2 F_R$. All remaining changes have an extra decay power from a connection times the slope, a normal derivative times the height, or products of at least two slopes and a differentiated field. Similarly $\psi_R^*g$ adds $2\operatorname{sym}\partial X_R$ and changes the decaying part by one extra power up to a logarithm. Thus the output minus input has, on each annulus of radius $r\ge R$,
$$
   \left(2\operatorname{sym}\partial X_R+
           O_l\!\left(\frac{C_B(1+\log(r/R))^2}{r^2}\right),
         -\partial^2 F_R+
           O_l\!\left(\frac{C_B(1+\log(r/R))^2}{r^3}\right)\right).     \tag{4}
$$
Here the derivatives in the errors are in scale-one spatial variables, and $C_B=O(B)$ for small $B$ under fixed bounds for the starting data. In the inverse, after undoing the spatial map, the backward trajectories have spatial error of size $O_l(C_B(1+\log(r/R))^2/r)$ in unscaled positions compared with fixed normal labels. This follows from the initial spatial velocity $-\operatorname{grad}_h F_R=O_l(B/r)$ and the geodesic equation in the same normal coordinates, in which the curves with zero spatial velocity are geodesics. The time is $-F_R$ up to $O_l(C_B(1+\log(r/R))^2/r^2)$. Substitution gives (4) with opposite leading signs. In particular both estimates are uniform in the cutoff radius at the critical weights. They prove (3) and the smallness assertion.

For continuity at fixed $R$, the leading terms depend continuously on the potentials with the derivative norms in (2). On a convergent sequence the errors in (4) are uniformly little-oh at the critical weights for each specified order. On each compact part use compact Cauchy stability and the geodesic equations. This gives weighted continuity without a continuity assumption on whole maximal developments. On the domains considered the explicit inverse applies to all sufficiently close outputs, since the estimates persist on finite-norm neighborhoods. This proves the open-image assertion as well as Lemma 2.

## 3. Carrying the actual affine experiment forward

**Lemma 3.** Suppose $d$ satisfies $W$ with $\overline B_0\subset B_{R/4}$, and $F_R\ge0$. For large $R$ as in Lemma 2 the output $G_R(X,f)d$ satisfies $W$. The threshold on the end here is independent of the **enclosing** domains and of the requested affine lengths. For a fixed successful datum and a bounded family of the changes it suffices to take $R$ sufficiently large.

Ignore the final spatial relabeling, which preserves the claim with arbitrary shapes. Identify the two maximal developments. The reference and a neighborhood of it are unchanged as spacetime subsets. Its positive outgoing front has the same causal definition, rim normalization and full generation. Consider an old successful enclosing domain $B$ and its actual incoming normal generators $\eta_x$, with initial velocities $T-N_B$, up to and past their crossings by more than $A$. A generator with foot in the unchanged part meets the new slice at parameter zero. Otherwise the foot has radius $r\ge R$. It meets the graph at a nonnegative affine parameter of size $O_B(1+\log(r/R))$ in (2), where this bound denotes the potential norm bound, **not** the enclosing shape. This follows from the small heights and causal speed in the scaled collar and the initially normalized null velocity. All initial shadows of this short segment lie at radii $>r/2$ by the same collar estimate. It cannot yet have reached the reference future. The geodesic therefore meets the graph strictly **before** its required crossing. This argument applies also to the graphs with heights $t F_R$, $0\le t\le1$, with common bounds.

To see what the new domain is, use the closed exterior $E=\Sigma\setminus B$ on the old initial slice. On a later graph $\Sigma'$ take
$$
                 B'=\Sigma'\setminus J^+(E).
$$
The set is open there by compact initial shadows. Its rim consists exactly of the intersections just described. Indeed at a positive-time boundary point a first arrival from $E$ must be from the rim by an inward normal, by compactness, push-up and first variation. This normal has a unique intersection with the new Cauchy surface, already identified before the crossing. Conversely the entire used portion of any tested generator is on the true incoming frontier. Near a strictly pre-cut point it is a smooth separating null hypersurface, transverse to the spacelike graph. At points on the old slice one uses the ordinary normal collar at the rim and the vanishing of the height and its first derivative at a zero of the nonnegative graph. This proves the rim description, including the unchanged points.

The sections for $t F_R$ are a smooth isotopy of embedded compact rims in normal labels by transversality, uniqueness before cut and the regular collar at the base. Their bounded domains are carried along by this isotopy. For example extend the velocity of the rim in a tubular neighborhood to a compactly supported smooth time-dependent vector field and use its flow. The included side is preserved by the local signs and the starting side at $t=0$. The domain is bounded also directly, since a point whose old normal label is in $E$ is already reached. It is connected, with $\overline B_0$ in its interior. This does not require the old enclosing domains to be star shaped, connected at infinity, or eventually contain any given larger ball.

On the open future of $\Sigma'$,
$$
                  J^+(\Sigma'\setminus B')=J^+(E)
$$
by intersection of old reaching curves with the intervening Cauchy surface and by concatenation in the reverse implication. This equality holds on an open region and therefore gives equality of the actual lateral frontiers there. The later portion of the old incoming ray is the inward normal from the new rim by the frontier description. If $k_x=\dot\eta_x$ at the new intersection, its new affine parameter is
$$
          \lambda'=\beta_x(\lambda-\lambda_{\Sigma'}),\qquad
                         \beta_x=-\mathbf g(k_x,T') .
$$
On the unchanged part $\beta_x=1$, and uniformly on the changed part $\beta_x=1+o(1)$ as $R$ grows by the scaled geodesic equation over this short segment and the small graph slope. Thus $\beta_x\ge1/2$ for all the feet. Starting with length greater than $2A$ gives the required new post-crossing length $A$. This proves the lemma. The proof uses no survival assertion about **backward** prolongation of an incoming front through its old rim.

## 4. A product neighborhood of gauge changes

The linear map from the potential spaces onto $\mathcal A$ is a continuous open surjection of Fréchet spaces. Normalize each potential by its value zero at the origin and give it the seminorms on its first derivatives in (2). These spaces are complete by integration from the origin and local smooth convergence. The range and its Fréchet topology follow from §2 of the chart note and the open mapping theorem. We will use a **continuous**, possibly nonlinear, section with value zero at zero. One can use the convex-valued Michael selection theorem. Here is a direct construction for clarity.

For a continuous open linear surjection $L:E\to A$ between Fréchet spaces choose convex open zero neighborhoods $U_i$ in $E$ shrinking sufficiently rapidly that a series with $i$th term in $U_i$ converges uniformly in a compatible translation-invariant metric. Choose convex symmetric zero neighborhoods $V_i\subset L U_i$ shrinking to zero in $A$. For $y\in V_i$ choose $x_y\in U_i$ with $Lx_y=y$, and use a locally finite partition of unity on $V_i$ subordinate to the neighborhoods where the error $z-Lx_y$ is in $V_{i+1}$. The convex average gives a continuous map into $U_i$ whose error is in $V_{i+1}$. Start on all of $A$ with the same construction without an $E$ bound on the first term and target error in $V_1$. Iterate on the error. The uniformly convergent corrections give a continuous section, from which one may subtract its value at zero. This uses metric paracompactness, with no separability requirement.

Fix a small $c>0$. Let $\gamma_c=(0,[-\partial^2(c\log\rho)])$. On an open neighborhood $V$ of $\gamma_c$ in $\mathcal A$, represent $\gamma$ by
$$
                  (X(\gamma),f(\gamma))=(0,c\log\rho)+s(\gamma-\gamma_c)
$$
using that section $s$. Shrink $V$ so the correction has first derivative bounds in (2) less than $c/10$ through any required finite order. Then $\partial_r f\ge c/(3r)$ for $r\ge1$ and the oscillation on any sphere $r\ge1$ is bounded by $2c$. Taking $c_*=3c$ in (1) ensures $F_R\ge0$ on every such graph. The constants in the finite-order estimates of Lemma 2 tend to zero with $c$. For these choices write $G_{R,\gamma}$ and $H_{R,\gamma}$.

Let $\gamma_0$ be a fixed starting gauge. On any uniform open patch where the above changes apply the map
$$
     (d,\gamma)\longmapsto G_{R,\gamma}d,\qquad
                    d\in\mathcal D_1^{\gamma_0},\quad\gamma\in V      \tag{5}
$$
is a homeomorphism onto an open subset of $\mathcal D_1$. Indeed the inverse first reads off the parameter as $\gamma=\pi_\mathcal A(d')-\gamma_0$, and then uses $H_{R,\gamma}d'$. The parameter is continuous by (2) of the chart note. Both operations persist in a neighborhood of every point of their domain by Lemma 2, and imposing the original open patch condition after inversion is open. The same statement holds with **ending gauge** fixed. In that case the inverse parametrization of the earlier slice is
$$
    (d',\gamma)\longmapsto H_{R,\gamma}d',\qquad
                         d'\in\mathcal D_1^{\gamma_0},\quad\gamma\in V ,
                                                                         \tag{6}
$$
and the parameter at the output $d$ is $\gamma_0-\pi_\mathcal A(d)$. Consequently $d\mapsto G_{R,\gamma_0-\pi_\mathcal A(d)}d$ on its open domain is an open continuous map to the ending gauge slice. We can work on smaller common domains for all large integers $R$ by choosing finite bounds as in Lemma 2. We have used only a local continuous choice of actual representatives of the gauge displacement. A linear section of the tail quotient was not needed.

## 5. Proof of Theorem 1

Suppose $W$ is residual on $\mathcal D_1$ but fails to be residual on $\mathcal D_1^{\gamma_0}$. Take a nonempty relatively open patch $O$ there with residual failure and $d_*\in O$. Choose a finite-order ball about $d_*$ within that relative patch and a smaller ambient ball with a strict margin, imposing sufficiently many additional finite bounds for Lemma 2. Choose $c$ sufficiently small and $R_*$ sufficiently large. There exists a nonempty open ambient patch $U$ of earlier data such that for every $d\in U$ the difference $\gamma_0-\pi_\mathcal A(d)$ is in $V$ and
$$
                 G_{R,\gamma_0-\pi_\mathcal A(d)}d\in O
                        \quad\text{for every integer }R\ge R_* .      \tag{7}
$$
Indeed start at $H_{R_*,\gamma_c}d_*$ in the smaller ball. Uniform smallness of the forward changes in the finite norm controlling $O$, and a finite number of input bounds on a neighborhood of the starting point, give (7). The bounds on the inverse needed to put the starting point in the smaller ball use the higher but finite orders of the fixed datum $d_*$ and the central potential $c\log\rho$. This ordering of the choices avoids assuming a common bound for the unknown successful references.

Each map in (7) is open and continuous into $O$ by (6), so the pullback of its residual failure set is residual on $U$. Intersect over all those integers and with the ambient residual $W$. The Baire theorem gives one $d\in U$ with a successful reference and failure on **all** the indicated later graphs. Now choose $R$ sufficiently far beyond that bounded reference. Lemma 3 gives success on that graph, a contradiction. This proves 1 implies 2. Notice that a later graph was selected **after** obtaining the full success on a single earlier datum. Choosing independent earlier data as $R$ increases would not give this argument.

Next assume 3 and suppose there is a nonempty open patch $O$ of $\mathcal D_1$ on which failure is residual. Fix $d_*\in O$, choose a finite margin and the same small-$c$ family. Choose $\gamma_0$ from the dense set in 3 so that $\gamma_*=\pi_\mathcal A(d_*)-\gamma_0\in V$. This can be done as close to $\gamma_c$ in this expression as needed. Shrink $V$ about $\gamma_*$ if necessary. For a sufficiently large $R_*$ there is a nonempty relatively open neighborhood $U$ of $H_{R_*,\gamma_*}d_*$ in $\mathcal D_1^{\gamma_0}$ such that
$$
           G_{R,\gamma}d\in O\quad
           (d\in U,\ \gamma\in V,\ R\ge R_*).                        \tag{8}
$$
As before impose the needed finite bounds on the section and on $U$, and use smallness independent of $R$ with the finite margin in $O$. The map at each $R$ is open by (5). Pull back the residual failures for all large integer $R$ to the completely metrizable open product $U\times V$. The product also contains a residual set with $d\in W$ by the open projection to $U$. Intersect and apply Lemma 3 at a sufficiently large $R$ for the one selected pair, a contradiction. Since 2 implies 3, this proves the first three equivalences.

For the last equivalence a spatial change alone realizes any displacement of $\mathcal S$ by a fixed diffeomorphism, using (1) with $f=c_*=0$ and sufficiently large cutoff radius. It gives a homeomorphism on the entire marked space, preserves the TT and charge coordinates, and preserves $W$ by covariance. Thus only $S=0$ need be tested. For fixed $\gamma$, project $\mathcal D_1^\gamma$ onto $\mathcal U\times\{|P|<1\}$. This is a continuous open surjection with separable completely metrizable fibers. Openness follows from (3) of the chart note since the restrictions are preimages of subspaces of the base. The category theorem of [critical-ends.md](critical-ends.md), §7, applies. It gives residual success on residual fibers if $W$ is residual, and on failure gives a nonempty open patch in the base with **residual** fiber parameters having nonresidual success. Apply the forward category statement once more to the open projection of the base to $\mathcal U$, whose fibers are now separable Euclidean balls. This gives exactly the iterated quantifiers of 4 in the first case, and contradicts them in the second. This use of the converse needs the Baire property of $W$ on the starting space, not a claim that an arbitrary class of good parameters is Borel. The proof is complete.

## 6. A countable list of temporal gauges with exhausting enclosures

Let $W^{\rm ex}$ require that for each length and each compact set on the slice an enclosing domain can also be chosen to contain that set, still with the one fixed reference. Equivalently include $\overline B_n$ in the enclosing interior for the strict length-$n$ test. This property has the same Baire measurability by the same proof. Lemma 3 carries $W^{\rm ex}$ forward. Indeed the initial shadow of a compact subset of the later slice is compact, so an old enclosure containing that whole shadow puts the compact set in the new domain. Theorem 1 therefore holds with $W^{\rm ex}$ in place of $W$.

**Lemma 4.** In carrying $W^{\rm ex}$ forward one can drop the requirement $\overline B_0\subset B_{R/4}$ in Lemma 3. The change of slice and all the short end estimates must still be valid.

*Proof.* Let $\Sigma'$ be the later slice before relabeling and now let the reference itself move. Use the open set $B'_0=J^+(B_0)\cap\Sigma'$ with the open old domain $B_0$. This is open in $\Sigma'$ by the strict initial room of points in $B_0$ and spacelike variation, including the initial collar at a common point. It is bounded in the new labels. At radii sufficiently large compared with the old bounded reference, the initial shadow of a graph point lies entirely in the exterior collar away from $B_0$. Its rim consists of the intersections of the old outgoing generators with $\Sigma'$. In fact use the closed starting side to extract boundary arrivals, and the open side for the interior. Every such normal is complete, generates forever, and meets the new slice exactly once by the Cauchy property, allowing parameter zero if unchanged. The same transversality, initial collar and isotopy argument as in Lemma 3, now applied to outgoing generators, gives a smooth rim and connected domain, with no extra components. The intersections occur on a compact regular part of the original outgoing front. For instance the intersection parameters are locally smooth in the initial foot and graph interpolation parameter by transversality, hence bounded on their compact product. In the strict future of $\Sigma'$ the old reference future agrees with the new one by the intervening-slice argument, so the new reference has the required complete outward normal front. Normalization on the compact rim rescales each generator by a positive finite factor.

Choose the old enclosing domain to contain the initial shadow of $\overline B'_0$, the shadow of any requested compact set in the new slice, and an arbitrarily large ball about the origin. At feet beyond this ball the short part to the new slice has initial shadow disjoint from $B_0$, regardless of whether the original graph cutoff radius was larger than the old reference. The crossing of the reference has therefore not occurred on this short part. All the incoming arguments of Lemma 3 apply, with uniform lower bound on the affine rescaling. The new enclosing domain contains $\overline B'_0$ and the prescribed compact set. This proves the lemma.

For $n=1,2,\ldots$ put $N_n=[-\partial^2(-n\log\rho)]$.

**Theorem 5.** Residual $W^{\rm ex}$ on $\mathcal D$ is equivalent to residual $W^{\rm ex}$ on every $\mathcal D_1^{(0,N_n)}$. It is enough to use an unbounded subsequence of positive integers. Thus a countable prescribed list of temporal gauges suffices for this stronger test of the original conjecture.

*Proof.* Necessity follows from Theorem 1 for $W^{\rm ex}$. For sufficiency fix a target gauge $(0,N)$ and a representative $f_N$ of $N$. For sufficiently large $n$, $f=f_N+n\log\rho$ has radial derivative $\ge1/r$ on the far end and uniformly bounded spherical oscillation, by the weight on $\partial f_N$. Choose $c_*$ larger than that oscillation. The graph (1) with $X=0$ and this fixed potential has nonnegative height for all large $R$ and sends the earlier gauge $(0,N_n)$ to $(0,N)$. Near any target datum, a fixed sufficiently large $R$ gives a homeomorphism from a relatively open neighborhood by $H_R$ to an open subset of the earlier slice, by Lemma 2 and the exact shift of classes. It need not be a small perturbation. Pull back the residual successful set and apply Lemma 4. This gives local residuality near every target datum, hence residuality there by the Baire property and localization. Spatial changes give all $S$. Apply Theorem 1 for $W^{\rm ex}$.

For example, when the uniform exterior input of [exterior-delay.md](exterior-delay.md), §2 holds, exhausting enclosures allow one to take a sufficiently large outgoing coordinate reference containing the original reference. The crossing with its larger causal future is no later. This observation needs neither a bound on the angle for the reverse comparison nor a fixed upper bound on the radius of the original reference. Neither observation was needed in Lemma 4. Without exhaustion, an old enclosing front might already have crossed the outgoing front on a changed part of the slice. We have **not** identified $W$ with $W^{\rm ex}$. Lemma 3 and the countable intersection argument of §5 deliberately avoid that assumption.

**Corollary 6 (one gauge if the energy is left free).** There is a single prescribed coordinate and slice class that suffices:
$$
   W^{\rm ex}\text{ residual in }\mathcal D
      \quad\Longleftrightarrow\quad
   W^{\rm ex}\text{ residual in }
           \{d\in\mathcal D_+:\pi_{\mathcal A}(d)=(0,N_1)\}.          \tag{9}
$$
In particular one can restrict the initial coordinate variables on the right of this sufficient test for $W$ to zero spatial class and the second-form term $+\partial^2\log\rho$, leaving all TT variables and all timelike four-momenta free.

In fact the equivalence of 1–3 in Theorem 1 holds without normalizing energy, with the same proof using $\mathcal D_+$ throughout. Dilation $d_\lambda$ takes $(0,N_1)$ to $(0,N_\lambda)$, since the rescaled potential is $-\lambda\log\rho(x/\lambda)$, differing from $-\lambda\log\rho(x)$ by an asymptotic constant with Hessian $o_\infty(r^{-2})$. The chosen monopoles transform to the corresponding scaled monopoles off a compact set, and TT pairs stay TT under dilation. Thus residuality on the right of (9) gives residuality for every earlier test class in the unnormalized version of Theorem 5. The transfer there and the unnormalized equivalence prove sufficiency. Necessity follows directly from that equivalence. Neither a Kuratowski–Ulam argument in two nonseparable variables nor a projection to a prescribed energy level of a residual set is used.

## 7. Remaining problem

The reduction leaves the **full range of physical TT tails**. Even a single temporal gauge in (9) is not an asymptotic stationarity hypothesis. The family's second form includes an unrestricted TT part and the momentum monopoles in addition to the displayed Hessian. Satisfying the tests on a residual subset of this space still requires estimates or an instability argument for the post-crossing true front. Completeness on a different development obtained by a large change between the compact data and the prescribed tail does not give density here.
