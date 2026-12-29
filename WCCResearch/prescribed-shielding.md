# Arbitrary compact restrictions and an assigned exact timelike end in the same open black hole class

**Conditional paper argument for audit, 29 December 2026.** This combines the gluing in [bounded-bridges.md](bounded-bridges.md), the proposed change to the near-Kerr exterior estimates in [bounded-kerr.md](bounded-kerr.md), and *Preserving arbitrary compact vacuum data inside stable one-ended black hole exteriors* (universal-shielding.md, abbreviated US). The change of the exterior hypotheses needs review. In particular the near-Kerr preprint by itself does **not** supply the asserted exterior stability for arbitrarily large leading tails. We do not infer weak censorship from inextendibility.

## 1. Assertion

Use the marked smooth vacuum data space $\mathcal D$ on $\mathbb R^3$ with critical weights $p_{m,1}$ and the affine condition $W$ in [stable-fillings.md](stable-fillings.md) §1. In particular a single outward reference must work for arbitrarily long tests of the **actual** incoming boundary, with initial normalization $T-N$. Let $\mathcal C$ be $W$ together with existence of a smooth closed strictly future trapped surface to the future of the initial surface in the maximal globally hyperbolic vacuum development. Write $I=\operatorname{int}_{\mathcal D}\mathcal C$. Vacuum ends are as in the bridge note and need only be given outside some ball. The ADM convention here uses $k=-\tfrac12\mathcal L_T g$ on spatial tensors.

**Proposition subject to the inputs below.** For every $d\in\mathcal D$, compact $K\subset\mathbb R^3$ and vacuum end $b$ of future timelike ADM vector $(E,P)$, there is $d'\in I$ such that
$$
              d'=d\quad\text{near }K,\qquad
              d'=b\quad\text{outside a compact set}.                  \tag{1}
$$
Both equalities refer to the given markings. The compact set in the second equality is chosen in the construction. Neither equality is required of every perturbation in the neighborhood. There is no relation required between $(E,P)$ and the energy-momentum of $d$.

In particular for each such **fixed exact end** $b$, the data in $I$ agreeing with $b$ near infinity realize every compact restriction in $\mathcal D$. They are dense in the topology of smooth convergence on compact sets. The interior $I$ itself is taken in the **strong** topology in the question. In that topology (1) does not establish density even in a single leading-tail class. The annulus between the prescribed regions can have very large norm.

The inputs used from US are its §1 construction of a common scalar-flat compact region with disjoint positive jump gluings, its §2 far-region lemma (including the use there of [Shen, Theorem 3.3](https://arxiv.org/abs/2405.00735v2) for general constraint data), the finite comparison and trapped-surface arguments of §3, and the extraction of lab bounds in §3.4. We spell out how their hypotheses are supplied. From [QK, 23 September 2026](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Quantitative-Near-Kerr-Evolution-and-Generic-C2-Future-Inextendibility-September-23-2026/paper.pdf) use the exterior and join with the modification in the companion note, and the unmodified Proposition D.1. We use local well-posedness, Cauchy stability on compact domains with a margin, geometric uniqueness and maximality for the smooth vacuum equations. The annular input in both gluings is [Mao–Oh–Tao, Theorem 1.7 with Remark 1.9](https://arxiv.org/abs/2308.13031).

## 2. The rest case

Suppose first $P=0$. Fix a rotating subextremal Kerr center of mass $M=E$ with, for example, $a=M/2$. Choose the axis and an oriented Cartesian chart on the observed right end. Use the smooth family of bridges obtained by scaling the center, with the coordinates and radial scale fixed at infinity. In a common smooth identification the differences from the center in every fixed order are $O_m(|1-\lambda|)$ for $\lambda$ near one. For example on each end use the normalization $x\mapsto x/\lambda$ in the pullback of the scaled solution, extending both maps over fixed collars by cutoffs. The right charge is $(\lambda M,0)$.

**First make a complete two-ended comparison.** Apply Theorem 1 of the bridge note on the right with $p=2$, $m=16$, the above center family as the inside and $b$ as the outside. Retain the whole remaining scaled bridge including the other end. This gives data $c_L$ converging on fixed compacts to the center, equal to the prescribed data on $r>L^2$ in the right chart, with
$$
       p_{10,1}(c_L-d_K)\le B_1,\qquad
       p_{10,1-\alpha}(c_L-d_K)\longrightarrow 0 .                    \tag{2}
$$
Here $d_K$ denotes the stationary center, $\alpha$ is fixed by the exterior note, and the norms are on both ends in the QK conventions. Fixed unit changes, coordinate derivatives versus the reference connection and compact extensions of the weights cost bounded constants by the stationary symbols. The left and bounded parts of the bridge contribute only $O(|1-\lambda_L|)$ in (2). In particular $B_1$ can be fixed without specifying how much of the left end will be kept.

Choose $B>1+B_1$ before the bootstrap radii and choose the constants in the modified exterior estimate. Choose the smallness threshold to allow modulation speed at most $1/100$, a small perturbation in the fixed trapped-sphere neighborhood, and the collar and time margins in the join. Fix the finite matching time and the corresponding left reach of the comparison construction.

Here is the reach argument. The right late exterior of QK Proposition 8.2 has no past escape through the future wedge entry by its spacelike sign. The inner face of the computing cylinder has the outflow sign in the future. Tracing to the past therefore reaches the finite matching region, with finite speeds and continuation on finite time ranges. On the right matching section, points sufficiently far to the right have their remaining past to the initial surface entirely in the right end by the uniform speed bound on the fixed time interval. For the remaining bounded piece, uniform temporal margins on the compact region and finite speeds on either end bound the reach down the left end by a fixed constant. This also covers the past of the finite right slab. These are the uniform finite-time properties of US §3.3, which require low controls and the perturbed Cauchy join, regardless of the time of the original late point. Increase a fixed $L_*$ beyond this reach and the fixed neighborhood of the strictly trapped sphere, allowing margins and the smallness needed for the left constraint solve below.

**Retain only a finite left length.** Now choose $L$ so large that (2) meets the weak threshold with room to spare. On the left take the whole region through radius $2L_*$ of $c_L$ for retention. These choices allow $L$ to be enlarged further before the compact insertion. In particular the smallness needed on this fixed left reach can be imposed even with constants depending on $L_*$.

Use US §1 with the two-ended $c_L$ in the role of the bridge and with a marked ball of $d$ containing $K$ in its interior. For clarity, on the left AF end of $c_L$ and on the end of $d$, after scaling by a common large length the inner annuli tend to flat data. The two poles of the compact Berger construction provide outer annuli near a time-symmetric Schwarzschild annulus of small mass $2/c$, where $c$ is a large fixed number independent of that length. With MOT normalizations the limiting energy jumps are $16\pi/c+O(c^{-2})$, the other limiting jumps vanish and the squared norms are $O(c^{-2})$. The two gluing radii increase from the retained sets toward the compact joining region, so both signs are positive. Choose the parameters in this order and the common length large compared with the prescribed ball and retained reach. Undoing the common scaling restores both retained data exactly. The result is complete on $\mathbb R^3$. The identification between the marked ball and the far right chart may be interpolated along a product collar of spheres, with matching orientations as in US §1. This preserves the right marking outside a possibly larger compact set. Call the result $d_*$. The retained part of the bridge is fixed geometrically even when its coordinates on a bounded region differ from the original markings.

**Perturbations.** For one-ended data sufficiently close to $d_*$ on the retained part of the bridge alone, construct a comparison extension on the left as follows. Measure the difference from $c_L$ there in $p_{16,1}$. In the fixed rescaling $y=x/L_*$ interpolate the left data to the complete left end of **$c_L$** between $1.2$ and $1.8$, keeping the given data down to $|y|=1$. Artificially cut to flat inside the latter sphere with a fixed inner annular cutoff. The exterior constraint error extended by zero is small in $H^{12}_4$ of QK (D.1), tending to zero with the perturbation. The background on the auxiliary copy of $\mathbb R^3$ is small in $H^{14}_1\times H^{13}_2$ by left decay, the fixed scaling and the choice of $L_*$. QK Proposition D.1 corrects the exterior error with the same small norm for the correction, supported in $|y|\ge1$, smooth with all higher symbol bounds finite. Discard the artificial ball. The new complete bridge tends to $c_L$ in $p_{10,1}$ as the perturbation tends to zero by scaled Sobolev embedding and fixed rescaling. Hence it satisfies both inequalities needed in the exterior note. No smallness at higher orders is imposed. Using $c_L$ in the interpolation avoids any fixed discrepancy at zero perturbation.

In the comparison development the entire lab region
$$
   t\ge0,\qquad s=|z|\ge s_b+t/5                                     \tag{3}
$$
with a margin is present on the right for sufficiently large $s_b$. By the reach argument all past footprints down to the initial slice of this region, and those of the fixed trapped-sphere neighborhood, lie in the common open retained part. Local geometric uniqueness on domains of dependence thus puts the same regions in the one-ended maximal development. In particular this assertion controls the past down to the **one-ended** Cauchy surface. It does not impose a condition on the future evolution of the compact filling.

The low estimates (6.11)–(6.12) and (6.6) of QK with the input change, two angular derivatives for taking suprema and $|c'|\le 1/100$ give the bounds of US §3.4 there. Explicitly $q=t-|z-c(q)|$, $c(0)=0$, $r=|z-c(q)|\asymp s$, $|q|\le Cs$. In lab coordinates the first derivatives of the residual are bounded by a constant times
$$
             r^{-2+2\eta_*}
              +r^{-1+e/2}\langle q/r^\delta\rangle^{-A_H/2}.
$$
The second derivatives cost $O(r^{-1+2\eta_*+e})$ by a further lab-time or emitter derivative, and the residual itself is $O(r^{-1+2\eta_*})$. The background carries its symbol bounds. Thus
$$
 |\mathbf g-\mathbf m|+|\partial^2\mathbf g|\le C s^{-.99},
       \qquad |\partial\mathbf g|\le C s^{-.99}\langle q\rangle^{-.48},
$$
where $\mathbf m$ is the Minkowski metric. The far-region lemma of US §2 supplies $W$ with an arbitrarily far fixed right coordinate sphere as reference and all sufficiently large coordinate spheres as inward cuts, with at least $R^{1/12}$ extra affine length. At $t=0$ the far lab and initial right charts agree. The strictly trapped surface just inside the stationary outer horizon persists by compact Cauchy stability as in US §3.1. These are open conditions on our retained data and give the required neighborhood of $d_*$.

The choice of constants was $B$ first, then the exterior and finite-time comparison constants, then $L_*$, then $L$, then the two compact-side gluings and finally the perturbation size. The critical bound on the right in (2) is essential to this order.

## 3. Changing the ADM frame on a general end

Let $0<|P|<E$. Write $d_0=P/|P|$, $\beta=|P|/E$, $\gamma=(1-\beta^2)^{-1/2}$. Use subscripts $\parallel$ for scalar components along $d_0$ and $\perp$ for orthogonal projections. All choices below may depend on $\beta$. There is no assertion uniform up to a null frame.

On the original end use wave coordinates $(t,x)$ with initial lapse one and shift zero and the normal derivatives determined by the harmonic constraints. For any fixed $\beta<c<1$ the reduced evolution is defined for large $|x|$ on $|t|\le c|x|$ with
$$
 \partial^j(\mathbf g-\mathbf m)=O_j(|x|^{-1-j}).                      \tag{4}
$$
Indeed, after scaling by a large radius $R$, the past or future flat footprint to $t=0$ of any such point at $|x|=R$ is in a fixed annulus away from zero. Choose a speed $v>1$ with $vc<1$ and allow a margin in the annulus. Cut off the reduced initial data to the flat background outside a still larger scaled annulus separated from zero. Standard finite-time stability of Minkowski on the fixed scaled interval gives $O_j(1/R)$ estimates for the metric difference in scaled variables, with speeds below $v$. Low Sobolev smallness gives the common lifespan, and any fixed additional derivative count uses the corresponding finite higher initial estimates on this same interval. Cone uniqueness and propagation of the harmonic constraints give (4) without using the artificial constraints of the cutoff. The same argument on overlapping scales proves compatibility. This construction uses only an exterior germ of $b$.

For $0\le s\le \operatorname{arctanh}\beta$ use the planes
$$
  t=\sinh(s)\xi_\parallel,\qquad
  x_\parallel=\cosh(s)\xi_\parallel,\qquad x_\perp=\xi_\perp .         \tag{5}
$$
The induced data in $\xi$ are vacuum ends with the original decay, smoothly depending on $s$ in each finite weighted seminorm by (4). Write $(E_s,P_s)$ for their charges. We claim
$$
          E'_s=-(P_s)_\parallel,\qquad P'_s=-E_s d_0 .                \tag{6}
$$
In fact the variation of (5) is the flat normal times $\xi_\parallel$. The physical lapse is $f=\xi_\parallel+O(1)$, the shift $Z=O(1)$ with symbol derivatives by (4). On this plane the first variations are
$$
\begin{split}
 \dot g&=-2 f k+\mathcal L_Z g,\\
 \dot k&=-\nabla^2 f +f\big(\operatorname{Ric}_g+
                   (\operatorname{tr}_g k)k-2 k\circ_g k\big)+\mathcal L_Z k .
\end{split}
$$
Compare with [critical-ends.md](critical-ends.md) Lemma 2 for $f=\xi_\parallel$, $Z=0$. In $\dot g$ the new terms other than $\mathcal L_Z e$ are $O_1(r^{-2})$. The flat linear scalar constraint kills $\mathcal L_Z e$ identically. In $\dot k$ the terms other than the extra $-\partial^2(f-\xi_\parallel)$ are changed by $O(r^{-3})$. The flat momentum constraint kills this Hessian identically. Both exceptional terms have identically zero corresponding flux by extending their potentials arbitrarily across the ball. The same extension of the spatial perturbation in the linear integration by parts in Lemma 2 is harmless because only its asymptotic flux and the vanishing surface term $r\,L_H(g-e)=O(r^{-3})$ enter. Differentiation of the limiting flux is valid by weighted differentiability and the bounded linear surface functionals. This proves (6), with no parity or first-moment convergence requirement.

It follows that the last plane has charge $(\sqrt{E^2-|P|^2},0)$. Denote its end by $b_0$. In coordinates
$$
 t=\gamma(\tau+\beta\xi_\parallel),\qquad
 x_\parallel=\gamma(\xi_\parallel+\beta\tau),\qquad x_\perp=\xi_\perp,
                                                                    \tag{7}
$$
this is the plane $\tau=0$. The original end is the graph $\tau=-\beta\xi_\parallel$ with $x_\parallel=\xi_\parallel/\gamma$. The metric in (7) is again in wave coordinates. Given any $c_1<1$, the region $|\tau|\le c_1|\xi|$ near infinity maps into $|t|\le c_2 |x|$ for some $c_2<1$ with radii comparable. This follows by compactness on $|\xi|=1$ and preservation of the strictly spacelike Minkowski square. Thus the original construction can take $c$ sufficiently close to one to supply any of the fixed wider regions needed below.

## 4. A common Cauchy neighborhood of two slices

Apply §2 to $d,K,b_0$ and work in the resulting one-ended development with rest slice $\Sigma_0$. Choose the compact ball on which the marking is fixed to include $K$. On the rest end use $(\tau,\xi)$ of (7), extending the coordinate data smoothly over $\Sigma_0$ with positive initial lapse. The wave-coordinate normal derivatives are fixed by the harmonic constraints. On compact subsets there is some positive lifespan in both directions. On the end the solution has (4) in the rest chart with any prescribed fixed slope below one, by the same scaling argument. It agrees with (7) near infinity on the smaller regions needed, by wave uniqueness from the common data, choosing the original exterior wide enough. In particular the induced data of its tilted graph there, in the original marking, agree exactly with $b$.

Here are details on the uniform neighborhood used to make this an **open** construction. Choose
$$
          \beta<\eta<c_0<c_1<1,\qquad v>1,\qquad v c_1<1.
$$
Keep a margin at all choices. Choose $D$ so large that for $r=|\xi|\ge D$ the estimates and causal speed bound $|d\xi/d\tau|\le v$ hold on the larger exterior. Pick a smooth $g_D(r)$ equal to zero up to $D$, with $0\le g_D'\le1$ and $g_D(r)=r-O(D)$ with derivative one beyond $2D$. For small fixed $h_0>0$ use the slab and upper graph
$$
 \mathcal S=\{|\tau|<h(\xi)\},\quad h=h_0+c_0 g_D(r),\qquad
 H=\{\tau=h_0/2+\eta g_D(r)\}.                                       \tag{8}
$$
Allow a strictly larger slab with a small increase of $h_0,c_0$ still within the available region. On the bounded part $\tau$ is temporal, $\partial_\tau$ timelike by a suitable initial choice of the shift and a short lifespan, and causal speeds are bounded. The heights in (8) are constant on the core. On $r\ge D$ their slopes times $v$ are less than one.

Take a radial cutoff $\chi$ starting much farther out, zero on a large ball and eventually identically one, nondecreasing from zero to one with $\beta(1+\sup r|\chi'|)<\eta$. A fixed smooth profile on a sufficiently long log interval works. Start it where $\eta g_D(r)>\beta r$. Use the lower, possibly sign-changing graph
$$
                 \Sigma_b=\{\tau=-\chi(r)\beta \xi_\parallel\}.       \tag{9}
$$
It is within (8) and below $H$, coincides with $\Sigma_0$ on the core and is spacelike. The three graphs in this construction are Cauchy in $\mathcal S$. Indeed $\tau$ minus any of the graph heights, including those of the bounding slabs, has strictly positive derivative with respect to $\tau$ along every future causal curve, bounded below by a fixed positive constant. A causal curve in the slab cannot remain there for unbounded $\tau$ by the same estimates on $\tau\mp h$. At finite endpoints the spatial speed bound gives limits. Thus inextendible curves run from the lower to the upper slab boundary. The slab is itself a vacuum Cauchy development. It embeds into the maximal development of any of its Cauchy graphs. In the maximal development of one graph, every component of any inextendible causal curve inside the slab is inextendible there, so meets that graph. Hence there is exactly one such component. This proves causal convexity of the slab and that the other graphs are Cauchy in the maximal development. In particular the maximal developments are identified by Cauchy uniqueness and maximality.

Use the marking $y\mapsto \xi$ on (9) given by $\xi_\perp=y_\perp$ and $\xi_\parallel=(1+(\gamma-1)\chi(|y|))y_\parallel$. This is a diffeomorphism, since the scalar derivative along each fixed transverse line is positive and the line map is onto. It is identity on the prescribed compact ball. Beyond a compact set $y=x$ by (7). The data on (9) are therefore complete, smooth, have the original decay and satisfy both marked equalities (1).

**Perturb from the tilted slice.** For all sufficiently close data on the marked (9), solve the vacuum problem in the same graph coordinates. More precisely choose the same initial coordinate values and normal derivatives of $(\tau,\xi)$ as for the constructed solution on (9), and impose the harmonic constraints for the missing metric jets. The Cauchy character of these coordinates persists. The fixed initial values specify the graph in this gauge for every perturbation. On the far end the change (7) is constant linear, (9) is $t=0$ and the marked coordinates there are $x$. In that frame we may equivalently solve the usual reduced problem with initial unit lapse and zero shift. The reference gauge there was constructed this way.

We record why the resulting solutions exist on the entire slab (8) and recover nearby rest data in the **critical** topology. For a point with $|\xi|=R$ large and $|\tau|<h(\xi)$, its flat initial footprint on the far plane of (9) is contained in a comparable annulus uniformly in $R$, by (7) and strict spacelikeness of the displacement relative to the vertex. In the original frame $|t|\le c_2|x|$ with $c_2<1$. Enlarge the footprint using a speed $v_2>1$ with $v_2 c_2<1$. The full causal cone to $t=0$ of enlarged speed stays on an annulus of size comparable to $R$. Its base lies on the linear part of (9) for large $R$. The rescaled data there are $O_j(1/R)$ from flat and differences for the finite base orders are $O(\epsilon'/R)$ for a small difference $\epsilon'$ in sufficiently many original seminorms. Standard reduced wave estimates on this fixed scaled interval give $O(\epsilon'/R)$ for the difference in any desired fixed number of scaled derivatives, taking finitely many extra initial derivatives. For instance to recover $p_{16,1}$ one may take $p_{30,1}$ at the input. Use the first-order energy for the difference of the wave systems, putting the undifferentiated coefficient difference against second derivatives of the smooth reference solution, and Sobolev embedding in three spatial dimensions. This leaves more than the one additional derivative needed for the second forms. Every higher symbol bound is finite by the higher order estimates without a common smallness threshold at higher orders. The same cone argument gives uniqueness on overlaps, and the constant Lorentz change preserves these scaled estimates.

On any remaining compact portion of the closed slab take its compact causal footprint down or up to (9) in the slightly **larger** slab. Compact Cauchy stability with a margin gives existence in these coordinates and convergence in the same needed finite orders. In applying it one can enlarge the compact portion to include the transition from the cutoff and the bounded part of the far estimates, and its domain of dependence to include the relevant past and future cones. Local wave uniqueness matches the solutions on the overlaps. Thus (8) remains a Cauchy slab, with slightly weakened strict speed margins if necessary. The resulting rest data tend to $d_*$ in $p_{16,1}$ as the tilted perturbation tends to zero in the stated finite orders. In particular they lie in the neighborhood in §2. The strictly trapped surface lies in the future of the bounded common piece of the slices and remains strictly trapped under these perturbations.

## 5. Transfer of the actual affine test for finite tilt

For the rest data in §4 use §2 with the initial reference radius sufficiently large. The following argument applies to each of the two signs $\sigma=+1$ (outgoing) and $\sigma=-1$ (incoming). It applies separately for each nearby datum. In particular the radii need not work uniformly for the whole neighborhood.

Launch the normalized null normals in the rest frame from $|\xi|=R$ on $\Sigma_0$. On any fixed scaled annular region of the slab the metric tends in $C^3$ to Minkowski. In the flat limit the rays are
$$
     \xi=(R+\sigma\tau)n,\qquad n\in\mathbb S^2 .
$$
Their intersections with (9) and $H$ have limiting radii divided by $R$
$$
        \frac1{1+\sigma\beta n_\parallel},\qquad
        \frac1{1-\sigma\eta},                                      \tag{10}
$$
respectively. The portions between either starting graph and $H$, including any extension to negative $\tau$, stay on a compact scaled annular set for fixed $\beta,\eta$, with angular and time margins in the slab. Indeed $|\tau|/|\xi|$ on these segments is at most $\eta$ in the limit, the radii in (10) have positive lower bounds, and the fixed additive height on $H$ is negligible at that scale. Both intersections are transverse, with limiting time derivatives of the graph defining functions at least $1-\max(\eta,\beta)$. The geodesic ODE and its differentiated equations therefore give actual transverse intersections whose scaled positions converge in $C^1$ in $n$ to these limits. Each intersection is a smooth radial graph by the local inverse theorem and degree one of the angular map. In particular they bound smooth connected compact sides on their Cauchy slices. The geodesics are normal to all these sections by preservation of orthogonality to the variation fields. The sign on (9) is the indicated one. In the limit the derivative of $r-\sigma\tau$ along increasing radius at fixed angle of this graph is $1+\sigma\beta n_\parallel>0$, so the assertion is stable.

Here it matters that the rays are on the **global** boundary. On either starting graph use the closed bounded side $F$ of the rim for $\sigma=+1$, the closed unbounded side for $\sigma=-1$. The set $J^+(F)\cap H$ is closed by compactness of initial shadows of compact sets. Its relative frontier is contained in the smooth sphere just constructed on $H$. In fact a connector to a frontier point is null without corner by push-up, starts on the rim, and has the specified sign and normality by first variation. Every such ray intersects $H$ exactly at the calculated sphere, by its constructed segment and the Cauchy property. This rules out missing frontier components from another portion of the development.

For an explicit check of the sides, on $r\ge D$ write $r_0,r_1$ for the starting and final radii of a causal path to $H$. If the path stays in that region,
$$
         |r_1-r_0|\le v(h_0/2+\eta r_1+\beta r_0).
$$
If it reaches the core, the same speed bound applies on the end portions to and from radius $D$. In particular, extending to arbitrary endpoints, one has
$$
       |r_1-r_0|\le 2D+v(h_0/2+\eta r_1+\beta r_0).
$$
For two exterior endpoints and a radial minimum $r_{\min}\ge D$, the stronger bound is
$$
 2r_{\min}\ge(1-v\eta)r_1+(1-v\beta)r_0-vh_0/2 .
$$
A path through the core would satisfy this latter inequality with $D$ in place of $r_{\min}$. These estimates use the causal convexity already proved. Thus sufficiently far points of $H$ are not reachable from the bounded starting side, and a fixed central point cannot be reached from the unbounded starting side for large $R$. Vertical timelike lines give the opposite inclusions at the test points. The two connected open sides of the radial graph on $H$ have no relative frontier of the trace in them. Therefore the trace consists exactly of the designated side and its edge. This proves equality of the two traces on $H$ and shows every constructed normal segment up to $H$ is on its corresponding boundary by push-up.

Above $H$ the futures agree by concatenation of causal curves. The lateral boundaries agree as well. The bounded **open** starting region gives the same lateral boundary as its closure, by approximation and push-up. For the other sign the closed exterior is the complement of the open ball, giving exactly the dependence boundary at positive times. The outgoing rays from the single fixed new reference therefore remain on the boundary with infinite affine length. For enclosing cuts $R\to\infty$ the earlier parts of the incoming rays lie on annuli of scale $R$, separated from the bounded portion up to $H$ of the fixed reference. Thus the rest crossings occur above $H$ for large $R$ and are also genuine crossings for (9).

Finally, the rest affine tangent at the new rim has energy against the new future unit normal tending uniformly to
$$
               \mathfrak e(n)=\gamma(1+\sigma\beta n_\parallel).
$$
Its positive minimum is $\sqrt{(1-\beta)/(1+\beta)}$. Unit-energy normalization on (9) divides the tangent by the actual energy, hence **multiplies** the remaining affine lengths by it. The extra interval is at least $\tfrac12\min\mathfrak e\,R^{1/12}$ for all sufficiently large incoming radii. Since the new bounded domains contain the closure of the fixed new reference for such radii, this is $W$ on (9). Together with the common trapped sphere and the perturbation argument, it proves the conditional proposition.

## 6. What this leaves open

In the rest case the construction necessarily permits a large change somewhere in the intervening region. For example, full critical closeness implies closeness of ADM vectors by the uniform linear flux bound in [critical-ends.md](critical-ends.md) §2. The compact prescription here permits a fixed nonzero difference of those vectors. Even for **equal** charges and even when $d=b$ outside a compact set, the common joining region does not supply a bound tending to zero in $p_{m,1}$. The construction therefore leaves the fixed-tail perturbative problem intact. It rules out an obstruction based solely on the combination of an exact compact restriction and an exact asymptotic germ, subject to the stated analytic inputs.
