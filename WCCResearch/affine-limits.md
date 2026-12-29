# Stability in measure of actual affine ends on minimal terminal sides

**Research argument for audit, 29 December 2026.** For the finite-height minimal pasts in [minimal-limits.md](minimal-limits.md), we compare the complete remaining affine intervals of their side generators under perturbation of the constrained data. A single limit past and a single sequence of companions work throughout. This uses the timelike flux bound of [terminal-flux.md](terminal-flux.md), with a backwards area comparison which allows the *starting* cut to pass through a crease. In particular it gives a statement on the marked initial slice itself.

## 1. A relative affine error estimate

Use the notation of [the flux theorem](terminal-flux.md), including the maximizing initial foot $p$, the time separation $\tau$ from $p$ and the finite height $H$. Let $S$ be a smooth spacelike achronal slice and take a compact portion $A$ of $S\cap\partial Q$. The argument works in one patch of a local spacelike slice as well. Normalize each future side generator from $x\in A$ by $\mathbf g(K,T_S)=-1$. If there are several generators at $x$, keep **all** of them. Define
$$
    \ell(x,K)=\text{full remaining affine lifetime},\qquad
    r_s(x,K)=\text{affine time to }\tau=H-s .
$$
The second quantity exists uniquely for $0<s<H-\max_A\tau$ and $s<H$. Indeed the generator remains on the side through its entire lifetime by achronality and future generation. It sees every compact subset of $Q$ eventually in its chronological past by minimality, and $\tau$ increases strictly once positive. Set $r_s/\ell=0$ for infinite lifetime.

**Theorem 1.** For $s>0$ with $2s$ sufficiently small, the sum over all starting directions satisfies
$$
           \int_A\ \sum_K
                 \left(1-\frac{r_s(x,K)}{\ell(x,K)}\right)^2\,
                     d\mathcal H_g^2(x)\le C\sqrt s .              \tag{1}
$$
Here $\mathcal H_g^2$ is cut area in the spatial metric of $S$, with Euclidean normalization. Infinite sums of nonnegative terms use the supremum over finite subsums. In particular for area almost every starting point **every** side generator there has finite remaining affine lifetime, and for any $0<\alpha<1/4$
$$
              \sup_K\left(1-\frac{r_s(x,K)}{\ell(x,K)}\right)
                             =o(s^\alpha)\quad\text{a.e.}          \tag{2}
$$
This concerns a fixed spacelike slice without a genericity assumption on its position. The constant in (1) is uniform along the companion sequence of finite minimal pasts for data converging to a parameter in the residual set of [the selection theorem](minimal-limits.md), for cuts in a fixed compact comparison with common height margin. One may take the entire marked initial trace boundary along that sequence.

### Proof

Start with an achronal patch and flow the points on its side generators a short way to a later smooth spacelike slice $S_1$. Such an intermediate slice can be chosen uniformly on a compact starting patch by temporal coordinates, using a small positive time between the slices, and every chosen generator crosses it. Choose it before $\tau$ reaches $H-2s$, possible by the compact margin. The points $a$ so obtained on $S_1$ are interior generator points. The generator is unique at each $a$, including its backward part down to $S$. The image in $S_1$ is compact for compact $A$ by closedness of the starting direction relation and ordinary finite geodesic flow. The map $\pi:a\mapsto x$ along the generator is locally Lipschitz on this image. The starting velocity at $a$ depends Lipschitzly there by the two cone supports with a common prehistory and future interval, as in §4 of the flux proof. Then use smooth finite backward flow and transversality. Each different starting generator gives a different point $a$ by achronality.

On the cut at $S_1$ use the almost everywhere generator regularity and area formula in [terminal-flux.md](terminal-flux.md), §4. For almost every $a$ let $j_a(t)$ denote the screen area factor normalized to one at $a$, with affine parameter $t$ measured from $x$ in the chosen initial normalization. Use the Jacobi equation for the transported tangent variations also for decreasing parameter back to $t=0$. On $0<t<\ell$ the determinant stays positive and its square root is concave by null Raychaudhuri. At zero the Jacobi tensor has a finite limit, by smoothness along the finite spacetime segment, so $j_a(0)\ge0$ exists. Moreover the area Jacobian of $\pi$ is $j_a(0)$, even if it vanishes. To see this use the Lipschitz patches of the cut at $S_1$ and differentiate the backward flow at almost every density point. The change in parameter needed to land on $S$ adds a multiple of the null direction, with no effect on the screen area. The resulting vectors are tangent to the spacelike $S$ and orthogonal to the null direction, so their ordinary spatial area equals screen area. No regularity of the original cut at $x$ is needed for the area formula for $\pi$.

Concavity on the full interval gives
$$
             j_a(t)\ \ge\ \left(1-\frac{t}{\ell}\right)^2 j_a(0)
                    \qquad(0<t<\ell),                             \tag{3}
$$
by comparison with chords to times increasing to $\ell$. At infinity use the same convention as in the theorem. On the generator portion $H-2s<\tau<H-s$ we have $t\le r_s$. The flux over this portion from a unit area at $S_1$ is thus at least
$$
                            s\,(1-r_s/\ell)^2 j_a(0).
$$
Integrate and use the area formula for $\pi$ counting multiplicities. The null flow from $S_1$ has no multiplicity on the later side, so the result is at most the flux of that side with $\tau>H-2s$, which is at most $C(2s)^{3/2}$ by [the flux bound](terminal-flux.md). Division by $s$ proves (1). All weights used are measurable by smooth finite flow, continuity of the level-hitting times on the closed direction relation and lower semicontinuity of geodesic lifetime. The area formula supplies the measurable multiplicity sums on the image. Exceptional area-zero sets on the later patch have area-zero images by Lipschitz continuity. One may also split into countably many disjoint pieces on the intermediate cut and sum. For a compact starting set requiring more than one intermediate patch, split the starting set into disjoint pieces. The later flows from distinct starting points cannot meet on an achronal side. This retains the same total flux bound.

At $s_n=2^{-n}s_0$ and $\alpha<1/4$ the series of integrals in (1) with weights $s_n^{-2\alpha}$ converges. This gives (2) for that sequence, then for all scales by monotonicity in $s$, and for all exponents by countability. The conclusions include all directions at almost every point. Uniformity follows from the uniform polar constants and height margin. On the initial slice all cuts are inside a common compact by the selection theorem and $\tau=0$ there. $\square$

## 2. Stability of actual endpoints in measure

Consider a background and the sequence of selected minimal companions $Q_i$ with finite heights $H_i\to H$ from [the selection theorem](minimal-limits.md). This section only uses its geometric conclusions. Let $S$ be a smooth spacelike slice on a compact comparison, including possibly the initial slice itself. Use a compact graph patch on it in smooth spatial coordinates $(z,h)$, $z$ in a closed disk $D\subset\mathbb R^2$. Suppose the side cuts are
$$
            h=b_i(z),\qquad h=b(z),
$$
with $Q_i$ and $Q$ on the lower side, common Lipschitz bounds and uniform convergence on a slightly enlarged patch. Such patches exist around any background point of spacetime differentiability of the horizon, by the semiconvex time graph and implicit argument in [the flux proof](terminal-flux.md), §6. We assume no strict expansion sign. Use the unit-energy normalizations of Theorem 1.

**Theorem 2.** For almost every $z$ the limiting and all approximating generators from these graphs are unique and have finite lifetimes $\ell(z),\ell_i(z)$. One has
$$
                \ell_i\to\ell\quad\text{in measure on }D .          \tag{4}
$$
The reciprocal lifetimes converge strongly in every finite $L^p(D)$. For each fixed $0<\delta<1$ the geodesics in the fractional parameter $v=t/\ell_i(z)$, their parallel frames from converging initial frames and all fixed finite curvature jets along them converge in measure on the label disk, as smooth curves of $0\le v\le1-\delta$ in compact comparisons. Equivalently, from each subsequence one can extract a subsequence with smooth convergence on each such interval for almost every label, allowing the comparison compact to depend on the label and interval. No assertion of convergence on the final missing part is used.

*Proof.* The graph functions are differentiable almost everywhere. At any differentiability point a future side generator is orthogonal to the cut plane. In fact a short future point gives an interior cone support to the trace with this generator normal. Its tangency to the differentiable graph determines the velocity, with spatial component the inward unit normal. This proves uniqueness, and Theorem 1 gives finiteness at almost every label since the graph area measures there dominate a fixed positive multiple of $dz$. At almost every common label the initial velocities converge. Any subsequential limit generates the background side by compact convergence of the closed sides and finite geodesic flow, and the limiting initial direction is unique.

Pass from an arbitrary subsequence to a further one on which the maximizing initial feet $p_i$ converge to $p$. The limit is a maximizing foot for $Q$ by uniform convergence of the remaining times on the marked compact. On every fixed compact comparison, $\tau_i=D_{d_i}(p_i,\cdot)$ converges uniformly to $\tau=D_d(p,\cdot)$, using compact diamonds and lower persistence of timelike connections. In particular the small $s$ range in (1) can be taken common, since $\tau<H$ on the compact background graph. For every fixed such $s$ we have $r_{i,s}\to r_s$ almost everywhere: take two pre-end parameters straddling the strictly increasing positive level, and compare the geodesics and time separations on these compact prefixes. Arbitrarily short brackets suffice.

For clarity, the hitting times for each fixed $s$ in fact stay bounded above on the whole compact family, including all possible starting generators. If a sequence violated this, take convergent initial points, normalized directions and maximizing feet. The limiting geodesic stays on the limiting side for all existing times. It has a point with $\tau>H-s$ by cofinality, and that point can be compared before the end. This contradicts the violation. A positive lower bound on these times follows from the compact margin and regular initial collar. These facts require no uniform bound as $s\downarrow0$.

A robust way of passing to the endpoint is to use $F(t)=t/(1+t)$ on the extended half-line, $F(\infty)=1$. For $0<r\le\ell$,
$$
                        |F(\ell)-F(r)|\le 1-r/\ell.                \tag{5}
$$
Thus $F(\ell_i)$ is approximated in $L^2(D)$ by $F(r_{i,s})$ to within $C s^{1/4}$, uniformly in $i$ on the chosen subsequence. The analogous estimate holds for $F(\ell)$. For each fixed $s$ the intermediate functions converge in $L^2$ by bounded convergence. Taking $s\downarrow0$ gives convergence of the compactified lifetimes in $L^2$, hence (4) since the limit is finite almost everywhere. The limiting $\ell$ does not depend on the maximizing foot, so the conclusion holds on the original sequence. The common collar gives a positive lower bound on all lifetimes, and the reciprocal assertion follows by boundedness.

Along a further subsequence with almost everywhere convergence of lengths, the limiting geodesic on any strictly shorter fractional interval lies in a compact comparison, even on a slightly longer interval. Smooth dependence on the initial direction, metric on that comparison and length multiplier gives all the asserted convergences. For parallel frames one may work on finitely or countably many angular patches with smooth choices. Taking a countable exhaustion of fractions proves the equivalent subsequence formulation. $\square$

**Full side patches.** There is also an assertion on three-dimensional labels without choosing any spatial cut. In a fixed compact temporal box write the sides as time graphs $t=f_i(y)$ and $t=f(y)$ over a common compact spatial box, with timelike verticals and temporal coordinate $t$. Then (4), the reciprocal convergence and the fractional-prefix conclusions hold in measure in $dy$. Normalize the initial velocity by the future unit normal to the $t$ slice through the point. Indeed the graphs converge uniformly and have common Lipschitz bounds. The spatial gradient in these coordinates has a uniform positive lower bound almost everywhere by the null tangent condition and the compact timelike margins. Apply (1) to the spatial level cuts $f_i=t$ and integrate by coarea in the spatial variables. The constants are uniform over the box by the single flux comparison, compact height margin and uniform metric bounds on the slices. This gives the same $L^2$ error for (5). At almost every common label the limiting time graph is differentiable, so the future generator is unique and initial directions converge as before. The hitting-time argument then applies unchanged.

## 3. Extending the curvature comparison to the full interval

There is a strong convergence statement for *weighted distributions* of tidal curvature which does reach the missing end. Use a parallel orthonormal screen, and now work on $0<v<1$ with
$$
     R(v)=\ell^2\mathcal R(\ell v),\qquad
     d(v)=v(1-v),\qquad
     w(v)=d(v)^\beta\log(e/d(v))^{-\gamma}.
$$
Here $\mathcal R$ is the original affine tidal operator in the equation $\ddot A+\mathcal R A=0$. The power of the lifetime in $R$ is important for scale invariance. Choose converging screen frames on the common labels as in Theorem 2.

**Theorem 3.** In the settings of Theorem 2, $wR_i\to wR$ strongly in $L^p$ in the common labels for every $1\le p<\infty$, taking values in the following distribution spaces.

1. Use $H^{-1}(0,1)=(H^1_0(0,1))^*$ if $\beta>1/2$ with any $\gamma$, or $\beta=1/2$ and $\gamma>1/2$.
2. Use $(H^1(0,1))^*$, allowing nonzero test values at both endpoints, if $\beta>1$ with any $\gamma$, or $\beta=1$ and $\gamma>1$.

In both cases the distributions are limits in the indicated dual norm using smooth cutoffs of both endpoints at scale $\epsilon$ with derivative bounded by $C/\epsilon$, equal to one between the two transition layers. This convention in case 2 specifies the extension and leaves no arbitrary endpoint masses. Neither statement asserts absolute integrability of the tidal field. The weights at the initial end allow a uniform bound even when the lifetimes have no common upper bound.

*Proof.* Achronality excludes conjugate points to the initial point on the open interval of generation. Let $A$ now denote the point Jacobi tensor in the fractional parameter with $A(0)=0,A'(0)=I$, and put $Z=A'A^{-1}$. It is symmetric and
$$
        R=-Z'-Z^2,\qquad m=\operatorname{tr} Z,\qquad
         m'=-|Z|^2,\qquad -\frac2{1-v}\le m(v)\le\frac2v .          \tag{6}
$$
These follow from vacuum and the Riccati equation, using $m'\le-m^2/2$ and regularity throughout the open interval. Norms of screen matrices here are Frobenius norms. On any dyadic interval $I_n$ at distance comparable to $a=2^{-n}$ from an endpoint, with length comparable to $a$, we get
$$
            \int_{I_n}|Z|^2\le C/a,\qquad \int_{I_n}|Z|\le C.
$$
One uses a bounded-overlap decomposition, with a fixed central interval handled by the same inequalities. In distribution notation
$$
        wR=-(wZ)' + B,\qquad B=w'Z-w Z^2 .
$$
Consequently on each such interval
$$
  \|w Z\|_2\le C a^{\beta-1/2}(1+n)^{-\gamma},\qquad
  \|B\|_1\le C a^{\beta-1}(1+n)^{-\gamma}.                          \tag{7}
$$
These estimates are independent of the geometry of the particular ray. They also hold with a smooth cutoff included in $w$, by the same derivative bound on its transition scale.

In case 2 the first bounds are square summable and the second are summable. Use $H^1\subset C^0$ on the unit interval. In case 1 the first are still square summable. For a test $\phi\in H^1_0$ use
$$
             \sum_n a^{-1}\sup_{I_n}|\phi|^2\le C\|\phi'\|_2^2 .
$$
Indeed the scaled interval estimate bounds each term by a constant times $\int_{I_n}|\phi'|^2+a^{-2}\int_{I_n}|\phi|^2$, and the endpoint Hardy inequality bounds the sum. Cauchy–Schwarz against the second estimate of (7) now uses exactly the square sum of the first numerical bound. This proves a common norm bound in each case, and a common error tending to zero for the endpoint tails, by applying the same argument to differences of cutoffs. In particular the cutoff convention gives the stated limits.

On each fixed central compact interval, convergence for a subsequence almost everywhere in the labels follows from Theorem 2 and the finite comparison of ordinary curvature along geodesics. For cutoffs supported in such an interval the dual norms are bounded by (7) and the preceding estimates independently of all labels. Bounded convergence and the common endpoint error give convergence in the asserted $L^p$ norms on that subsequence. The same argument starts from every subsequence and proves the result. $\square$

**An index-level sharpness check.** Take the local vacuum plane wave of [terminal-tides.md](terminal-tides.md), §5, with fractional-parameter tidal matrix
$$
                       R(v)=\frac{1}{(1-v)^2}
                            \begin{pmatrix}c&0\\0&-c\end{pmatrix},
                         \qquad 0<c<1/4 .
$$
The central generator is achronal by the scalar Hardy inequality and has smooth support by the explicit optical graph there. On the first component, the weighted curvature near the end is comparable to $r^{\beta-2}\log(e/r)^{-\gamma}$, $r=1-v$. A smooth test constant and positive there already gives divergence for $\beta<1$, or $\beta=1,\gamma\le1$. For the zero-trace dual use disjoint nonnegative bumps of height $\sqrt a$ on successive dyadic intervals $a<r<2a$, scaled from one fixed interior bump. Their $H^1_0$ norms are bounded and they are orthogonal in that space. The pairings are comparable to $a^{\beta-1/2}(1+n)^{-\gamma}$. The sequence must be square summable for a bounded functional, which fails precisely in the excluded range of case 1. Thus achronality, smooth support and the vacuum Jacobi equation alone do not improve these thresholds. We make no claim that such a plane wave gives a minimal compact-trace past of an asymptotically flat maximal development.

## 4. A patch on the original data and what remains open

For any minimal finite-height past considered here there is at least one common graph patch as in Theorem 2 **on the initial slice**. Enclose its compact trace closure in a marked Euclidean ball touching it at an outermost point. The trace contains a nonempty open set, and the contact point is on the side. Every future generator starting there has the same inward null direction. Indeed its short future point gives an interior tangent ball in local smooth coordinates on the initial slice, or equivalently a smooth past cone tangent from inside. That cone's initial tangent plane must agree with the spatial enclosing plane. The sign is fixed by containment.

Here are details passing from this tangency to a common radial graph under perturbation. In a time chart with $\Sigma$ horizontal, the horizon time graph is semiconvex. Its gradients at nearby differentiability points have a unique possible limit at the contact, since the corresponding null generators limit to generators there and the null tangent plane determines the time graph gradient. For a locally semiconvex function every supporting gradient is in the closed convex hull of such limiting gradients. This follows locally by adding a smooth quadratic to make the function convex and bounding the one-sided directional derivatives by the nearby almost everywhere directional bounds along parallel segments. Hence the time graph is differentiable there. The compact implicit graph argument of [terminal-flux.md](terminal-flux.md), §6, now applies on the original marked slice. The initial comparison can be chosen to keep the spatial marking fixed.

In particular at every residual datum of [minimal-limits.md](minimal-limits.md) and for **each** finite-height minimal compact-trace past there, choose such a disk $D$ once. For any $\epsilon>0$ there is a finite number $L$ and a neighborhood of that datum such that for every datum in the neighborhood some minimal compact-trace past has a cut on the same disk with the following properties.

* Apart from a set of planar label area at most $\epsilon$, the actual affine lengths from the cut are below $L$ and within $\epsilon$ of the original lengths at the same labels.
* The weighted tidal distributions for any prescribed finite list of the norms in Theorem 3 can be required to differ by less than $\epsilon$ in those norms, simultaneously, including the indicated integration over the disk.
* The compact-trace containment, height cap and finite exterior avoidances from the residual selection can be kept in the same choice whenever they are chosen there with slack.

Indeed first choose $L$ using the almost everywhere finite limiting length. If the simultaneous assertion failed, take a sequence of violating parameters tending to the datum. The single sequence of companions contradicts the violation by Theorems 1–3 and the selection result. The neighborhood depends on the prescribed accuracies and on the chosen past. One can further require a uniform positive lower bound on the physical area of the retained initial feet by taking $\epsilon<|D|/2$. This follows from the common metric and graph area comparisons. This conclusion uses quantifiers over initial data, with no restriction to symmetric perturbations.

The shapes used as true initial cuts of these pasts are allowed to be nonsmooth and to vary with the perturbation. The fixed disk does not give a fixed open set of null directions. Neither the uniform estimate in measure nor the weighted distribution bound controls one prescribed exceptional ray or implies the positive-curvature-norm control in a vacuum continuation criterion. The local trapping problem and the generic affine experiments at infinity therefore remain open. [The checks](check_affine_limits.py) test the area, lifetime, cutoff and threshold calculations.
