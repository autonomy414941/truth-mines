# Timelike polar flux collapses the null side of a finite minimal past

**Research argument for audit, 29 December 2026.** This gives a restriction in the finite-height case of the compact-trace obstruction. It uses a timelike vertex on the initial slice and flux through an achronal boundary in the actual development. There is no regularity assumption at a terminal point.

## 1. Statements

Use [minimal-limits.md](minimal-limits.md), §§1–4. In a smooth time-oriented four-dimensional globally hyperbolic vacuum spacetime let $Q$ be a minimal terminal indecomposable past set (TIP) with compact trace on the marked Cauchy surface $\Sigma$. Write $H$ for its height above $\Sigma$, $u$ for remaining proper time to $Q$, $Q^+=Q\cap J^+(\Sigma)$, $\mathcal N=\partial Q$, and $\mathbf g$ for the spacetime metric. Suppose
$$
                              0<H<\infty.
$$
Choose any $p\in Q\cap\Sigma$ with $u(p)=H$ and put $\tau(y)=D(p,y)$ for Lorentzian time separation. Such a point exists by compactness, continuity, and the identity $\sup_{\Sigma}u=H$, obtained by maximizing to points of $Q^+$ from $\Sigma$.

**Theorem 1.** There are constants $C,s_*>0$ such that for $0<s<s_*$ the following hold.

* All maximizing segments from $p$ to $\{\tau>H-s\}\cap\overline Q$ start in a hyperbolic ball of radius $C\sqrt{s}$ about the future unit normal at $p$. On any remaining-time band of width $b$, the spacetime volume in this region is at most $C s^{3/2} b$. In particular
$$
                 \operatorname{vol}\{y\in Q:\tau(y)>H-s\}
                           \le C s^{5/2}.                         \tag{1}
$$
* The null side satisfies
$$
       \int_{\mathcal N\cap\{\tau>H-s\}}
                    (K\tau)\,d\lambda\,dA_\lambda\le C s^{3/2}.    \tag{2}
$$
Here $K$ is the future generator velocity and $dA_\lambda$ is screen area along its flow. The density is independent of the parameter $\lambda$. The meaning on a Lipschitz horizon is given in §3.
* On any smooth spacelike section, at area almost every point interior to a generator, the corresponding forward transverse area Jacobian tends to **zero** along the generator. That generator has finite remaining affine length. In particular it attains strictly negative future expansion and remains contracting thereafter. More quantitatively, for a section in a fixed compact region and with $\tau\le H-s_*$, let $j_x$ be its transverse area factor, normalized to one at the section. At the unique point of this generator with $\tau=H-s$ put $j_x(s)$ equal to this factor. Then for almost every such initial point
$$
           j_x(s)=o(s^\alpha)\qquad\text{for every }\alpha<1/2 .   \tag{3}
$$
The same conclusions apply on almost every level of a smooth spacelike Cauchy foliation at almost every point of its cut with $\mathcal N$. Rates in (3) use the **timelike separation deficit**, not an affine parameter on the null generator.
* The volume distribution of remaining time on $Q^+$ satisfies, for some $c>0$ and all sufficiently small $s>0$,
$$
       c s^2\le V_Q(s)=\operatorname{vol}\{y\in Q^+:u(y)<s\}
                       =o(s).                                     \tag{4}
$$
Moreover the lower bound can be realized inside a fixed compact region of spacetime, with a matching local upper bound. The lower bound is also uniform for the selected companion pasts of [the selection theorem](minimal-limits.md), after possibly decreasing $c$ and the allowed range of $s$.

Only timelike convergence is required in the polar comparison. Null convergence is used in the generator argument, and the compact comparison of the squared time with an exterior spatial support uses the product null convergence condition. Vacuum gives all three. These are restrictions on actual terminal pasts. Strictly negative expansion along the **inward** generator alone does not give a closed trapped surface.

## 2. Quadratic cost of initial tilt

First, $\tau<H$ at every point of $\overline Q$. At interior points with $\tau>0$ one can advance timelike, and at boundary points one can advance along a future null generator in the boundary. In the latter case a positive-length maximizing segment from $p$ followed by a nonzero null piece has a timelike corner improvement. The upper bound $\tau\le H$ on the closure uses continuity. By cofinality for minimal pasts, $\tau\to H$ on every sequence escaping to the future in $\overline Q^+$. In particular $\tau$ increases strictly to $H$ along each side generator once it is positive.

Let $y\in\overline Q$ have $\tau(y)>H-s$ with $s$ small. Near-maximal initial velocities from $p$ are bounded. Here is a direct proof. Normalize them by their normal component, obtaining initial vectors $T+v$ with $|v|_g<1$, where $T$ is the future unit normal and $g$ the induced metric. Flow them a common short affine time $r_0$ within a fixed normal neighborhood. This is possible by compactness of the closed unit ball and the lower bound $H/2$ on the total proper time to $y$. The endpoint $q$ of this short piece has separation from $\Sigma$ bounded below by some $d_0>0$ even for the limiting null initial directions, since the endpoints are in a compact subset strictly above the slice. The prefix proper time is $r_0\sqrt{1-|v|^2}$. By concatenation,
$$
       D(\Sigma,q)-r_0\sqrt{1-|v|^2}
                            \le H-\tau(y)<s .
$$
Thus the normal component of the original unit velocity is bounded once $s<d_0/2$.

Let $w$ be the spatial component of that unit velocity. For $x$ near $p$ on the initial slice, use the smooth distance from $x$ to $q$ in the local normal neighborhood, plus the remaining segment length. This gives a smooth function $l$ with
$$
             l(p)=\tau(y),\qquad D^g l(p)=w,\qquad l(x)\le H .
$$
The Hessian is bounded uniformly on a common small spatial ball, by the preceding compact timelike bounds. Evaluating $l$ a small fixed multiple of $w$ away from $p$ in the induced exponential coordinates gives $c_0|w|^2\le H-\tau(y)$ for some $c_0>0$. This follows by making the linear gain dominate the quadratic error, with the ball condition guaranteed by the bound on $w$. Hyperbolic radius is $\operatorname{arsinh}|w|$. The volume of a hyperbolic 3-ball of radius $a$ is $\pi(\sinh(2a)-2a)=O(a^3)$ at zero.

The timelike polar Jacobian from $p$ up to cut is at most $r^3$, by Raychaudhuri and the point initial conditions. Along each such unit radial geodesic the time $u$ decreases by at least elapsed proper time until exit. A band of width $b$ therefore contributes at most $H^3 b$ per unit angular measure. The previous cap bound proves the band assertion, and the radial band $H-s<r<H$ proves (1). This works for all maximizing segments irrespective of uniqueness. The constants can be taken uniform for the selected finite-height companions because their heights converge in $(0,\infty)$, their maximizing feet stay in a fixed compact on the marked slice and their initial collars converge smoothly.

## 3. A flux comparison including cut points

At a differentiability point of the achronal Lipschitz hypersurface $\mathcal N$ its tangent space is null because there is a future generator. For any choice of its future null direction $K$, put
$$
                 d\mu_K=\left|\iota_W\mathrm{vol}_{\mathbf g}
                                      \big|_{T\mathcal N}\right|,
                       \qquad \mathbf g(W,K)=-1 .
$$
The density is independent of the choice of $W$ with this pairing. On a frame comprising $K$ and two spacelike vectors in the tangent hyperplane it evaluates to their transverse screen area. Hence $(K\tau)d\mu_K$ is independent of the normalization of $K$ as well, and in generator coordinates it has the meaning used in (2). On $\{\tau>0\}$ the separation is locally Lipschitz on spacetime by compactness of the relevant diamonds, velocity bounds and local short distance supports. Use the almost everywhere derivative of the restriction to $\mathcal N$. It is nonnegative on $K$ by monotonicity. This definition does not require differentiability of ambient separation at cut points.

Write $G(r,\omega)=\exp_p(r\omega)$ on its open polar domain, with unit future timelike $\omega$. Consider all pairs mapping to the portion in (2) with $r=\tau(G(r,\omega))$. They cover the portion by global hyperbolicity. They form a subset of a single graph $r=R(\omega)$ because the image of each radial curve is timelike and $\mathcal N$ is achronal. The graph is locally Lipschitz in angular charts, including at critical pairs of $G$. Indeed near any such pair $\partial_r G$ is uniformly timelike and $D_\omega G$ is bounded in a fixed chart. If two close pairs on the graph had radial difference greater than a sufficiently large constant times the angular difference, the straight segment in parameter coordinates between them would map to a timelike curve. Work on small convex parameter boxes, and use ordinary Lipschitz extension on each if needed. The graph subset is Borel by continuity and may equivalently be covered by countably many compact pieces by exhaustion and imposing closed margins.

The image on $\mathcal N$ of the critical pairs in this graph has zero three-dimensional measure. Indeed at almost every parameter of the projected set the Lipschitz map $\omega\mapsto G(R(\omega),\omega)$ on a local extension has a derivative, and that parameter is a density point. The derivative cannot have timelike range vectors by achronality, using approximating secants in each direction from the parameter set. If $DG$ has rank at most three and the restricted derivative has rank three, their ranges coincide and contain $\partial_rG$, a contradiction. Thus the restricted derivative has rank at most two on the critical subset almost everywhere. Apply the area formula in smooth charts. In particular this argument does not discard a spacetime null set on the unsupported assumption that its intersection with a null hypersurface is negligible.

For regular pairs use countably many polar coordinate neighborhoods on which $G$ is a diffeomorphism. Split the graph into disjoint measurable pieces subordinate to them. On each image piece, $\tau$ agrees with the smooth local coordinate $r$ in value. Their tangential derivatives agree almost everywhere on the piece by density and Lipschitz regularity of both restricted functions. The future unit radial vector $U=\partial_r G$ has
$$
                         -\mathbf g(U,K)=Kr=K\tau .
$$
It follows that the pullback of the flux density on the angular graph is exactly
$$
                    \left|\iota_U\mathrm{vol}_{\mathbf g}\right|
                                =J(R(\omega),\omega)\,d\omega .
$$
Indeed the terms of the graph derivative parallel to $U$ drop out. All pairs used are maximizing from $p$, so the point comparison $J\le r^3$ holds. Different image pieces may overlap on the side but counting them all only increases the bound. Their parameter projections are disjoint by the single-graph property. The cap in §2 gives (2). The proof also gives the same upper bound on the flux through any achronal Lipschitz null sheet contained in the indicated part of $\overline Q$.

## 4. What the flux bound forces along generators

Here are the horizon regularity inputs used for the change of variables. The side $\mathcal N$ is closed, achronal, a topological hypersurface, and future null ruled without future endpoints in the spacetime, as follows from the limiting generator observation in [the selection argument](minimal-limits.md), §2. It is a future horizon in the sense of [Chruściel, Delay, Galloway and Howard](https://arxiv.org/abs/gr-qc/0001003v2). We use their semiconvexity in local time graph coordinates, Theorems 5.1 and 5.6, and Remark 5.7. On the portion of a smooth spacelike cut consisting of interior generator points, almost every point has its entire generator interior Alexandrov regular, with the null Weingarten map satisfying the ordinary optical equation. Here Alexandrov regularity includes the second-order Taylor expansion and the associated first-order expansion of differentials at differentiability points. For almost every level of a transverse spacelike foliation the initial endpoints in the section have zero cut area. No area theorem with a completeness assumption is invoked.

We detail why the change of variables uses the ordinary transverse Jacobi factor. Work locally on a spacelike cut $S$ and normalize the generator there to $T_S-N$, with $N$ outward from $Q$ on the cut. At an interior point there are both a past and a future generator piece, and the two short cones provide upper and lower supporting time graphs with the same slope. In particular the side is differentiable there. On pieces where both lengths in local time coordinates are bounded below, the common differential is Lipschitz along the piece. For example use fixed short cone pieces with uniformly bounded second derivatives, compare the upper Taylor bound at one point with the lower one at another, and test one interpoint distance in each coordinate direction from the second point. This bounds the difference of the two gradients by a constant times the interpoint distance. Countably many such patches cover all interior points. The cut is locally a Lipschitz graph near them. In coordinates with the slice horizontal, the null graph has a nonzero spatial gradient at the point, and all nearby supporting gradients are close by semiconvexity and differentiability there. Solving in that spatial direction proves the graph assertion. The same reasoning works in a local smooth spacelike foliation through the cut.

On each piece the initial velocity is Lipschitz. Flow by the smooth geodesic equation and use the area formula on countably many compact parameter patches, extending Lipschitz maps locally for differentiation. At almost every cut parameter of the piece, the initial position and velocity derivatives are the cut tangent and the derivative prescribed by the Alexandrov second form, by the first-order expansion of the differentials and density in the graph parameters. The null geodesic variations therefore have screen Jacobi tensor $A$ with $A(0)=I$, $A'(0)=B(0)$ in parallel screen frames, where $B$ is the null Weingarten map for the transported affine velocity. The derivative of the flow with respect to affine time is $K$. For the variation derivatives the pairing with $K$ stays zero by the geodesic equation and the null initial family. Thus their transverse area factor is the determinant of the screen tensor. This determinant is positive on every finite pre-end piece since the solution of $A'=BA$ satisfies the Jacobi equation by the optical equation and stays invertible. This establishes
$$
                    j_x=\det A,\qquad (\log j_x)'=\theta_x,
                              \quad \theta_x=\operatorname{tr}B .
$$
The parametrization of the flowing pieces is injective for a spacelike achronal cut. A crossing would give a broken null curve with a timelike shortcut in the horizon, and coincidence along the same generator forces the same starting point. For a general local section work on achronal patches separately. The area formula with the density in §3 therefore gives the asserted generator integral, with $dA_\lambda=j_x(\lambda)\,dA_0(x)$. All of these arguments are made before the end, followed by monotone exhaustion. They require no limiting screen at the singularity.

Take a compact section patch of initial $\tau$ at most $H-s_*$. Use any smaller $s_*$ needed for this margin. For each of the above generators change variables to $z=H-\tau$ for the late part. Cofinality gives the whole interval $0<z<s_*$, after decreasing $s_*$ to be below $H$. On compact subintervals with positive $\tau$ the change is strictly monotone and locally Lipschitz. The derivative along the future null velocity is positive, also seen by timelike first variation on a short final piece of a maximizer from $p$. In particular ordinary one-dimensional substitution in the flux applies. Equation (2) gives
$$
                   \int_S\int_0^s j_x(z)\,dz\,dA_0(x)
                                  \le C s^{3/2}.                  \tag{5}
$$
Here and below use only the interior generator points of the cut under consideration. In (5) $j_x(z)$ denotes evaluation using the deficit variable, as in the theorem.

Raychaudhuri gives $\theta'_x\le-\theta_x^2/2$ in the affine parameter. If $\theta_x$ never becomes negative along a positive-measure set of the generators, the left side of (5) is at least $s$ times this measure, impossible for small $s$. Thus almost every generator in the patch reaches a negative expansion. Its remaining affine interval is bounded by $2/|\theta_x|$ from any such point since the Weingarten map is regular on every remaining interior piece. After the expansion is negative, $j_x$ is increasing as a function of $z$ near zero. Its limiting value must be zero almost everywhere by (5) and Fatou's lemma applied to the averages.

For the rate take dyadic $s_n=2^{-n}s_*$ and a rational $0<\alpha<1/2$. Then
$$
       \sum_{n\ge1}\int_S s_n^{-1-\alpha}
                    \int_{s_n}^{2s_n} j_x(z)\,dz\,dA_0(x)<\infty .
$$
The eventual monotonicity gives $j_x(s_n)=o(s_n^\alpha)$ almost everywhere. Monotonicity fills in the other scales and a countable choice of exponents proves (3). Exhaust the section by countably many compact patches with positive margin, using $\tau<H$ at every regular spacetime point in the closure.

## 5. An upper barrier for remaining time at a contracting contact

On a smooth spacelike slice use $g$ for its spatial metric, $T$ for the future unit normal and $k(X,Y)=-\mathbf g(\nabla_X T,Y)$. Suppose near a contact with the trace of $\mathcal N$ a smooth spatial function $d$ has $|Dd|_g$ bounded below and the positive trace of $Q$ lies on the $d>0$ side. With outward normal $N=-D^g d/|Dd|_g$ suppose also that the nearby leaves of $d$ have
$$
                   H_{\rm leaf}+\operatorname{tr}_{\rm leaf} k
                             \ge\gamma>0 .                         \tag{6}
$$
Here $H_{\rm leaf}=\operatorname{div}_g N$. This is strict negativity of the expansion of $T-N$.

Consider a compact local region of the slice with $u$ bounded there and the part of its boundary meeting the positive trace separated by $d\ge d_0>0$. The same argument applies if this separation is only needed on a chosen outer box and $u=0$ on the remaining boundary. Then, with a constant $L$ depending just on these bounds, the margin in (6), the smooth geometry and the first two derivatives and gradient lower bound for $d$, one has
$$
                      u^2\le Ld\quad\text{where }u>0.              \tag{7}
$$

For the proof set $f=-\sqrt{Ld}$ and write
$$
  W_L=(|Dd|_g^2+4d/L)^{1/2},\qquad
  \nu_f=(1+|Df|_g^2)^{1/2},\qquad P_f=g^{-1}-D^gf\otimes D^gf/\nu_f^2 .
$$
On the positive side,
$$
 \frac{D^g f}{\nu_f}=-\frac{D^g d}{W_L},\qquad
      \nu_f\sqrt{Ld}=\tfrac L2 W_L,\qquad
 \mathcal J_k(f)=\operatorname{div}_g(D^gf/\nu_f)+P_f:k
                       \ge\gamma-O(L^{-1}).                       \tag{8}
$$
Indeed all coefficients, and the one derivative needed in the divergence, differ from those of the unit normal and the tangential projection by $O(L^{-1})$, uniformly down to $d=0$.

If (7) fails for sufficiently large $L$, $f+u$ has a positive maximum in the interior where $u,d>0$. To see attainment just take the closure of the positive trace in the region, using $d\ge0$ there and continuity at its boundary. At the maximizing point $a$ follow the calibrated timelike ray (4) of [the selection argument](minimal-limits.md) to a point $y$ at proper time $u(a)/2$. Then $f+D(\cdot,y)$ also has a local maximum at $a$ since $D(\cdot,y)+u(y)\le u$ near $a$ with equality there. The [product graph inequality](shadow-time.md) gives
$$
                \mathcal J_k(f)(a)\le \frac{6}{\nu_f(a)u(a)}
                               < \frac{12}{L W_L(a)} .
$$
This contradicts (8). In particular no smoothness of $u$ at $a$ is needed.

## 6. A positive measure family of contacts and the lower volume bound

The side has a nonempty open horizon patch strictly above $\Sigma$. Indeed a boundary foot on the initial slice exists by nonempty bounded open trace and noncompact connected slice, and its future generator supplies such a patch. Some smooth spacelike cut there has positive area in interior generator points. In local time graph coordinates the spatial gradient of the graphing function is nonzero almost everywhere by the null tangent condition. Apply coarea and the almost-every-section conclusion of §4. By that section there is an Alexandrov generator reaching a strictly contracting point $q$ above the slice, with Alexandrov regularity there.

Use coordinates $(t,z,h)$ near $q=(0,0,0)$ with smooth spacelike $t$ levels, $z\in\mathbb R^2$, and $h$ the outward spatial coordinate. In a small cylinder the positive trace is
$$
                  h<b(t,z),\qquad \mathcal N:\ h=b(t,z).
$$
The function $b$ is Lipschitz, and as a function of the two spatial coordinates it is uniformly semiconvex on this cylinder. One way to see this is to start with the semiconvex horizon time graph $t=F(z,h)$, the past being $t<F(z,h)$. At $q$ the nonzero outward spatial derivative $F_h$ is negative. On a smaller box all supporting gradients have that component bounded away from zero on the negative side. This follows by semiconvexity and differentiability at $q$. Thus $F$ is uniformly strictly decreasing in $h$ there. The implicit functions at level $t$ are Lipschitz. Substituting their graphs into the lower quadratic support for $F$ and dividing by $-F_h$ gives uniform lower quadratic supports for $b(t,\cdot)$.

At $t=0$ the spatial graph has a second order expansion at zero, by the corresponding expansion of $F$ and the nonzero derivative. Its second form gives the generator expansion, using the future inward null normal $T-N$ of the spatial cut with the positive rescaling appropriate to that normal. Take a quadratic $\psi(z)$ equal to this Taylor polynomial plus a small positive multiple of $|z|^2$. Then $b(0,z)-\psi(z)$ has a strict local maximum zero at the origin and the surface $h=\psi(z)$ satisfies (6) there, by strict contraction and continuity in the two-jet. Shrink a closed disk $|z|\le R$ and the time and height intervals. There is a common positive margin in (6) throughout the box for all nearby spatial graphs
$$
                h=\psi(z)+v\cdot z+c+\beta|z-z_0|^2                 \tag{9}
$$
and their nearby vertical translates, with $|v|,|c|,\beta\ge0$ small, $|z_0|\le R$, and $\beta$ allowed to be zero. This uses the smooth spatial metric and second form on the foliation. In this argument take $\beta$ strictly positive and fixed for the barriers.

For all small $|t|$ and all slopes $v$ in a fixed small disk of positive area, the maximum of
$$
                  b(t,z)-\psi(z)-v\cdot z
$$
on $|z|\le R$ is attained in $|z|<R/2$ with small value $c$. Use the strict margin on the outer annulus at $t=0,v=0$ and uniform continuity. Denote the union of these contact locations by $E_t$, using a closed slope disk. The areas $|E_t|$ have a common positive lower bound. At any such contact $z$ the semiconvex function $b(t,\cdot)$ is differentiable since it has a smooth upper support, with
$$
                        v=D_z b(t,z)-D\psi(z).
$$
This slope map is uniformly Lipschitz on the contact set. The lower quadratic supports have common constants and the upper supports have the fixed Hessian of $\psi$. For clarity, at two contacts separated by $r$ subtract the common upper bound at the first from the lower bound at the second, evaluated a distance $r$ from the first in the direction of the gradient difference. The resulting bound is $r$ times the gradient difference at most $C r^2$, using the lower bound at the first for the value at the second. For $r$ comparable to the disk margin use the gradient bound. The image of this Lipschitz map covers the slope disk, proving the area claim. The sets of contacts are compact by the closed maximum condition.

For each contact use (9) with $z_0$ the contact, and let $d$ be the right side of (9) minus $h$. Then $d\ge\beta |z-z_0|^2$ on the closed trace. The uniform gradient lower bound follows from $\partial_h d=-1$. Work on a small fixed vertical box around the entire trace graph over the disk, with a positive margin at top and bottom. The top misses the positive trace, the bottom has $d$ bounded below, and the lateral wall has $d\ge \beta R^2/4$ there. The constants in §5 are uniform. At $z_0$ itself the result is
$$
                  u(t,z_0,h)^2\le L\,(b(t,z_0)-h)
                          \quad(h<b(t,z_0)).                        \tag{10}
$$
Thus for every such $t$ and every $z_0\in E_t$ a vertical interval of length $s^2/L$ immediately below the side belongs to $0<u<s$, up to endpoints. The volume density in the box is bounded below. Integrate the measurable band by its vertical sections, using the common area bound and a fixed time interval. This proves the lower bound in (4). On that same box the local upper bound $C s^2$ follows from the compact estimate (13) in [minimal-limits.md](minimal-limits.md), using a finite cover by smaller boxes if necessary. The global upper bound in (4) is (11) there.

For the selected companions take the same fixed spacetime comparison box and a slightly enlarged one around it, both strictly above the initial slice. The time graphs $F_i$ converge uniformly to $F$. Indeed the strictly past and future parts of the box persist on compact subsets by the two inclusions of the selection theorem, and vertical lines are timelike. The time graphs have common local Lipschitz and semiconvex constants. For the latter take the past cones of fixed short future pieces of their null generators, with uniform constants from the compact comparison. All supporting gradients on a smaller box therefore have the same strict sign bound on the outward component by uniform convergence and differentiability of $F$ at $q$. The implicit graphs converge uniformly and have common spatial semiconvexity bounds. The strict margin of the background quadratic on the outer annulus, the margin in (6), and the small interval of times and disk of slopes all persist, taking smaller common margins if necessary. The barrier uses only the bounded heights, the local geometry and calibrated rays, so all constants in (10) and in the volume lower bound are uniform. This completes the proof. $\square$

## 7. Tests, scope and use in the generic problem

For the excised Minkowski example of [minimal-limits.md](minimal-limits.md), §8, put the initial vertex at $(0,0)$ and the removed vertex at $(H,0)$. On the side let $r$ denote **spatial** radius. Then
$$
       t=H-r,\qquad \tau^2=H^2-2Hr,\qquad
       K=\partial_t-\partial_r,\qquad K\tau=H/\tau .
$$
On $\{\tau>0\}$ the timelike polar angle is $a=\log(H/\tau)$, $r=\tau\sinh a$. The flux in (2) is exactly
$$
    4\pi\int_{H-s}^H \left(\frac{H^2-\tau^2}{2H}\right)^2\,d\tau
             =4\pi\left(\frac{s^3}{3}-\frac{s^4}{4H}
                                      +\frac{s^5}{20H^2}\right).
$$
This agrees with $\int \tau^3 d\omega$ using hyperbolic angular measure. It decays faster than the estimate in (2). At a cut sphere of radius $R$, $d=R-r$ gives $u^2=2Rd-d^2$. The barrier has $\mathcal J_0(f)=2/(r W_L)+2/(L W_L^3)$, whose limit at the edge is $2/R+2/L$. At formal equality $u=\sqrt{Ld}$ the full length graph threshold there is $6/L$, giving the correct crossover $L=2R$. The half-length argument of §5 uses a less sharp constant. [The checks](check_terminal_flux.py) include these identities and isotropic focusing examples.

This is a different restriction from the supported point-Jacobi bound in [terminal-directions.md](terminal-directions.md), §6. On an Alexandrov generator the **section** Jacobi tensor is regular at all interior times and its determinant collapses almost everywhere at the end. The **point** tensor starting on that generator still obeys the inverse-energy bound of that note by reduction of order from the regular section tensor. In particular the collapsing area need not arise from a conjugate point to the initial point. In flat space the point tensor is $tI$ in affine time from a cut, while the section tensor is $(1-t/R)I$.

A minimal finite-height branch selected as in [minimal-limits.md](minimal-limits.md) thus comes with a genuine area collapse estimate, incomplete generators, and a common regular compact region accounting for at least a quadratic lower bound on small remaining-time volumes. For each nearby past the contracting generators are intrinsic to its own horizon. No matching of individual generators across perturbations is asserted here. In the vacuum maximal developments the missing step is to turn terminal breakdown into a **future** trapped surface where required, or to defeat it by small constraint-preserving perturbations. The excised example tests what is possible for smooth vacuum developments without maximality. It has no bearing on generic incompleteness in maximal developments.
