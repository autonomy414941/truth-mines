# A uniform positive logarithmic threshold on every compact-trace past

**Research proof for audit, 30 December 2026.** This gives a quantitative strengthening, on paper, of the conclusion about divergence in [PR 1826](https://github.com/autonomy414941/truth-mines/tree/54674b1b4/TruthMines/Results/VacuumPastContinuation). Its input is the full variation density from that theorem in any one global orthogonal splitting. No cone regularity, bounded lapse, metric comparability at the end, or surviving set of labels of positive volume is assumed. We use [the curvature growth estimate](past-curvature-growth.md), then construct an outflow chart at a putative missing point and apply the merged [cumulative continuation theorem, PR 1796](https://github.com/autonomy414941/truth-mines/tree/4be46f3b1/TruthMines/Results/VacuumCumulativeContinuation).

## 1. Result

Use exactly the notation of [curvature growth, §1](past-curvature-growth.md) and take the spacetime to be a maximal globally hyperbolic vacuum development, with the hypotheses on the spacetime and the marking in the two merged results. In particular the splitting is global with range $(-\infty,0)\times\mathbb R^3$. Let $D$ be saturated under causal predecessors and have relatively compact initial trace. All suprema and accumulated variations below are those for $D$. In symbols,
$$
 A(s)=\sup_{x:(-s,x)\in D}\ \sup_{V,W\ne0}
            \frac{n\,|(\partial_W g)(V,V)|}{|W|_G|V|_G^2},
       \qquad F(s)=\int_s^1 A(r)\,dr,\qquad 0<s\le1 .
$$

**Theorem 1.** There is an absolute $\epsilon_0>0$ such that
$$
   \sup_{0<s\le1}\big(F(s)-\epsilon_0\log(1/s)\big)<\infty
       \quad\Longleftrightarrow\quad
       \overline{D\cap J^+(\Sigma)}\ \text{is compact in }M.       \tag{1}
$$
Consequently at every terminal past with compact initial trace in every such splitting the excess over the allowance is unbounded. In particular the infimum, over the splittings, of $\limsup_{s\downarrow0}F(s)/\log(1/s)$ is at least $\epsilon_0$. The splittings are fixed individually before taking the limit superior.

The reverse implication in (1) follows at once from compactness. For the forward implication suppose there is no compact future closure. The spatial labels all stay in a fixed compact set $K$ since vertical lines are timelike. Hence a sequence in $D$ has $s\to0$ and convergent labels $x_i\to x_*$. Every point $(-s,x_*)$ with $0<s\le1$ is strictly to the past of points of that sequence. Indeed the point precedes a fixed slightly later point of its own vertical line, hence also those at the same later time with labels $x_i$ for large $i$. Thus
$$
                    P=I^-(\{(-s,x_*):0<s\le1\})\subset D
$$
has the future continuation property used in the curvature estimate, all the way down to zero. In particular it contains all the indicated vertical points. Work on $P$, retaining $A,F$ as upper bounds there. Write $C,C_j$ for universal constants, $C_*,C_{*,j}$ for constants allowed to depend on the initial compact region, regular compact strips and the additive constant in (1). The finite list of universal constants in the exponents of §2 will determine how small $\epsilon_0$ is taken.

## 2. Transported frames and all curvature derivatives

Choose a smooth future oriented orthonormal frame $E$ on the initial slice with $E_0=N$ there and transport it parallel along the time lines. In writing norms $|\cdot|_E$ use the positive Euclidean norm of components in this frame. Let $\theta=E^{-1}$ be the coframe and $\omega$ the connection form of $E$. Use operator norms in the original coordinates on the lower index of $\omega$.

The boost between $N$ and $E_0$ is bounded in hyperbolic distance by $C F(s)$ by (5) of the curvature estimate along the time lines. Thus $E,\theta$ in coordinates and the frame-change matrices between $E$ and a normal orthonormal frame have norms bounded by $C_* e^{C F(s)}$. By the same estimate's Theorem 1, for $i=0,1$,
$$
           \sup_{P_s}|\nabla^i\mathrm{Rm}|_E\le C_* e^{C F(s)}.     \tag{2}
$$
The time component of $\omega$ vanishes, so the curvature equation gives
$$
                 \partial_t\omega_i=\mathrm{Rm}_E(\partial_t,\partial_i).
$$
Its right side has the same type of bound. Hence if $\epsilon_0$ is sufficiently small the right side is integrable in time uniformly on the surviving labels. We get $|\omega_i|\le C_*$ and $|\nabla E|_E\le C_* e^{C F(s)}$. In particular all the coefficients in these bounds can be made $O(s^{-1/16})$ by taking the universal logarithmic allowance sufficiently small. We next check that **all** curvature derivatives in $E$ are actually bounded. This step does not require shrinking the allowance at each order.

Put $Z_j^E=|\nabla^j\mathrm{Rm}|_E$, $U_j^E=\sup_{P_s}Z_j^E$ and let $W_j$ be the square root of the slice flux of the ranked current used for (6) of the curvature estimate, now with multiplier $E_0$ and all spectator pairings made with the positive metric of $E$. The slice conormal is still the one determined by $N$. A future causal current has energy relative to two observers differing by a factor between the exponentials of plus and minus their relative rapidity. Relative to $E_0$ its density is $(Z_j^E)^2$. Thus
$$
  C_*^{-1}e^{-CF} W_j\le \|Z_j^E\|_{2}\le C_*e^{CF}W_j,
$$
with a universal exponent **independent of $j$**. There is only one change of the observer evaluating the flux. No change is made in any of the spectator indices.

The divergence argument of (6), with this multiplier, gives
$$
 -W_j'\le C_{*,j}e^{C F}
   \left(W_j+\sum_{\substack{i+k=j-1\\i\le k}}U_i^E W_k\right).     \tag{3}
$$
Again the exponent is independent of order. The derivative of the frame pairings and multiplier costs $C_j|\nabla E|_E$, the spacetime volume costs $n$, and the flux conversions just described cost fixed powers of the boost. All curvature algebra is in $E$.

Along the same earlier segments as in §4 of the curvature estimate one has
$$
      |(Z_i^E)'|\le C_{*,i}e^{C F}(Z_i^E+Z_{i+1}^E)
$$
using $|\dot q|_E\le C_*e^{CF}$ and the connection estimate. Grönwall costs a constant depending on $i$ since $\int_0^1 e^{CF}<\infty$. Applying the two segment integrations with $d=1/4$ gives
$$
    U_i^E(s)\le C_{*,i} e^{C F(s)}
     \left(1+\int_0^{1/4} r^{-1/2} W_{i+2}(s+r)\,dr\right)
                                      \qquad(s\le 1/2).             \tag{4}
$$
Indeed the far endpoints are in a regular strip, the averaging radius at distance $r$ is $c_*e^{-F(s)} r$, and converting each remaining spatial $L^2$ norm to coordinate measure uses (4) of the curvature estimate. There are just two integrations for each $i$. The universal exponent can be enlarged once to cover all these estimates. Choose $\epsilon_0$ so all the exponentials in (2)–(4) and the preceding fixed-order comparisons are at most $C_*s^{-1/16}$.

Now (3) yields bounded $W_0,W_1,W_2,W_3$ successively by (2), since even the product of two factors $s^{-1/16}$ is integrable. For $j\ge4$ each smaller product order $i$ satisfies $i+2\le j-1$, so (4) gives $U_i^E\le C_{*,i}s^{-1/16}$ from energies already controlled. This proves bounded $W_j$ for all $j$ and then the same mild power bound on every $U_j^E$. Along a vertical line the frame is parallel, so time differentiation of the components at order $j$ costs at most $|\partial_t|_E U_{j+1}^E$. This is integrable uniformly. Vertical integration from the initial slice proves
$$
                     \sup_{P^+}|\nabla^j\mathrm{Rm}|_E<\infty
                                              \quad (j=0,1,\ldots). \tag{5}
$$
Here and below $P^+=P\cap J^+(\Sigma)$.

## 3. Backward exponential maps

Fix vertices $q_j=(-s_j,x_*)$ with $s_j\downarrow0$. From each shoot the past causal geodesics with initial frame components $(-1,\xi)$, $|\xi|\le1$, using affine distance $\sigma\ge0$. They remain in $P$ backwards to $\Sigma$ and hit every intervening time level. This follows from the Cauchy property by past extension as causal curves, or by compactness and the finite geodesic energy estimate on every positive compact strip. A geodesic cannot end in a regular strip with unbounded velocity while the integral of the smooth normal deformation and lapse there stays bounded.

The total original spatial coordinate length of any one such arc through $s\le a$ is at most $C_* a^{1-1/16}$ by the causal speed bound from (4) of the curvature estimate, with our choice of allowance. Since $\omega_t=0$ and $|\omega_i|\le C_*$, the parallel transport matrices in $E$ from the vertex differ from the identity by at most $C_* a^{1-1/16}$. Thus the frame velocity at a hit of level $s\le a$ is
$$
                (-1,\xi)+O_*(s^{1-1/16}).                         \tag{6}
$$
On a sufficiently late fixed strip $0<s\le a_0$ we therefore have
$$
         c_*s^{1/16}\le d\sigma/ds\le C_*s^{-1/16}.                \tag{7}
$$
Indeed $d\sigma/ds=n/|\mathbf g(N,\dot\gamma)|$. The future energy of the past vector in $E$ is bounded above and below in absolute value by (6), and the change to $N$ costs the boost. The product with the lapse is one more fixed power of the exponential in §2, included in our choice of $\epsilon_0$.

All segments on this strip have affine duration at most $C_*a_0^{1-1/16}$. In frames parallel from $q_j$ all curvature derivatives are uniformly bounded there by (5) and (6). It follows by the Jacobi equation that there is no conjugate point anywhere along any of these segments if $a_0$ is small. In detail use the exponential differential with initial vector $u=\sigma(-1,\xi)$ in frame components, and parameter $0\le l\le1$. Its columns are Jacobi fields with zero initial value and initial derivative the corresponding frame vector. Integrating twice, the coefficient of the field is $O_*(\sigma^2)$. The endpoint matrix differs from the parallel identity by $O_*(\sigma^2)$. This works on the full tangent space, also at null directions. The same bound holds on all shorter segments.

We record also that the exponential maps on these causal parameters have uniform covariant derivative bounds of every positive order, using the flat parameter connection and $E$ at the image. To see this, vary the geodesic equation in the four components of $u$. Each first variation satisfies the Jacobi equation above. Repeatedly commute a parameter derivative with the derivative in $l$ by
$$
                [\nabla_i,\nabla_l]Y=\mathrm{Rm}(X_i,\dot X)Y.
$$
At each subsequent order the equation is the same linear Jacobi operator on the new variation with a source made of curvature and its covariant derivatives, lower variations and their first $l$ derivatives. For example differentiation of $\dot X$ gives $\nabla_l X_i$, and the commutation through two $l$ derivatives differentiates the displayed curvature term once. The added initial data at orders above one vanish at $l=0$ since the vertex is fixed and initial velocity is linear. Induction and the linear ODE bound give the assertion. Derivatives at null parameters are the ordinary smooth variations at a fixed finite segment. Bounds only on the segment itself enter these differential equations.

## 4. A base where the whole null sky is embedded

Nonconjugacy alone would permit crossings. To rule them out choose a late base $s=a\le a_0$ such that
$$
                  \int_v^a A(r)\,dr\le\eta\log(a/v)
                                            \quad (0<v<a).         \tag{8}
$$
Here $\eta>0$ is a sufficiently small universal number and $\epsilon_0<\eta$. There are arbitrarily late choices. The continuous function $F(e^{-u})-\eta u$ tends to minus infinity as $u\to\infty$. On each half-line it attains a maximum, whose parameter gives (8). In the following take $s_j<a/2$.

For one of the null geodesics ending at $q_j$, let $x$ be its label at the base $s=a$, and $v(s)$ its spatial coordinate velocity with respect to future time $t$. In the optical norm of $h/n^2$ at its current point the velocity has norm one. Denote by $|\cdot|_a$ the optical norm at its own base point, on the constant spatial coordinates. By the nonaffine geodesic equation and (5) of the curvature estimate,
$$
           |v'(s)|_{h/n^2}\le C A(s).
$$
Indeed the coordinate spacetime acceleration with $t$ as parameter is minus the Christoffel term plus its time component times the parametrized velocity. Its $G$ norm is at most $C A(s)n$. The change to the fixed base optical norm costs at most $\exp(C\int_s^a A)$ by (3) of the curvature estimate along the path. Hence
$$
       |v(s)-v(a)|_a\le C\left[(a/s)^{C\eta}-1\right],\qquad
       |x_*-x-(a-s_j)v(a)|_a\le C'\eta a .                         \tag{9}
$$
In the second estimate use $\int_0^a((a/s)^\beta-1)\,ds=a\beta/(1-\beta)$ for $0\le\beta<1$, and take $C\eta<1/2$. Decrease $\eta$ so $C'\eta<1/4$. In particular $x\ne x_*$ and the base radial vector $x_*-x$ has strictly positive optical inner product with $v(a)$.

Consider the map from $|\xi|=1$ at $q_j$ to the null hit on the base. It is an immersion by §3, since the time slice is transverse to the radial geodesic. Its spatial tangent plane is perpendicular to $v(a)$ in $h$, by the null Gauss lemma. The radial vector is transverse by (9). Thus composition with ordinary Euclidean radial projection about $x_*$ is a local diffeomorphism $S^2\to S^2$. Compactness, connectedness and simple connectivity of the target make it a diffeomorphism. In particular the hit image is an embedded radial sphere with center $x_*$.

This sphere is exactly the boundary of the closed causal past of $q_j$ on the base. Indeed the causal past there is compact, since it is closed and contained in the fixed compact set of labels. Its boundary is contained in the null image by existence and characterization of maximizing causal segments. Its interior contains $x_*$ by the vertical segment. The radial sphere has just the bounded and unbounded complementary components. On each the causal past is relatively open and closed. Compactness excludes the outer component, and the center includes the entire inner component. Closedness then gives the claim.

Every null ray from $q_j$ therefore remains on the actual boundary as far back as $a$. An earlier loss of generation, including any nontrivial meeting before the base, would yield a timelike comparison on the base by push-up. It follows that the sky on every intermediate slice is an embedded sphere giving the actual boundary there as well. This reasoning only used (8) on the one base. It did not assume small variation on every short interval.

## 5. A limiting chart with a null side

For each fixed intermediate slice, the full closed direction ball $|\xi|\le1$ maps to the causal past on that slice by hitting along the geodesics. The map is smooth and locally invertible even at the boundary, by transversality and the exponential differential of §3. Timelike directions map to chronological points, and all chronological points are covered by timelike maximizers. The map from the open ball to the chronological part is proper, because null hits are boundary points. It is a covering, with one sheet near any boundary point by compactness of the closed ball, boundary injectivity and local invertibility there. The chronological part is connected as the image of the open ball. Thus there is only one sheet everywhere. This gives exponential coordinates on the entire truncated causal past from the vertex back through the base. In particular the coordinate $T_j=-\sigma$ on this set is smooth in the sense of restrictions to a neighborhood of each point.

By (7) the affine times to reach $a$ have a common positive lower bound for all large $j$. Fix $R>0$ so that $4R$ is below that bound. For $-2R\le T<0,\ |X|\le -T$ put
$$
             \Phi_j(T,X)=\exp_{q_j}(T E_0+X^i E_i).
$$
The metrics $g_j=\Phi_j^*g$ are uniformly close to the Minkowski metric, with error $O_*(T^2)$, by §3 and parallelism. They have uniformly bounded first and higher derivatives there by the covariant estimates of that section. In particular the gradient of $T_j$ is uniformly timelike in the exponential coordinates and $T_j$ increases to the future. We take $a_0$ small so the same properties, with a fixed small closeness bound, hold on the entire truncated causal past used above, including outside this fixed cone.

On parts with $T$ bounded away from zero, the images lie in a common compact strip of $M$ by (7), the compact spatial bound and the global coordinates. All derivatives of $\Phi_j$ there are bounded in original coordinates by §3 and smoothness on this compact strip. By diagonal extraction obtain a smooth limit $\Phi$ with all derivatives on every such part, up to and including the side. The pullback $g_\infty$ retains the nondegeneracy and uniform derivative bounds. The differential has full rank, so the map is a local diffeomorphism in the interior. From (7), with $s$ the original parameter at the limit image, there are constants independent of direction with
$$
       c_*s^{1+1/16}\le -T\le C_*s^{1-1/16}.                       \tag{10}
$$
In particular these points leave every compact set uniformly at the tip.

Here are details of injectivity in the limit. Two interior points cannot map to the same event, since on two disjoint parameter neighborhoods the approximating diffeomorphisms would both cover a common open neighborhood of that event by $C^1$ convergence and local invertibility of the limit. The same argument with a single interior neighborhood excludes coincidence with a boundary point, using convergence at that point. We may work strictly inside the bottom cutoff $-2R$.

The limit of a null hit at each fixed affine parameter is on $\partial P$. Indeed all finite hits lie in $P$ by vertical advancement of the vertex. If a limiting hit lay in $P$, it would be strictly earlier than one fixed vertex and hence, for large $j$, the approximating hits would be strictly earlier than their own vertices. This contradicts §4. Two limiting radial null geodesics meeting at a point interior to their parameter intervals must have the same future null direction there by achronality of $\partial P$, using extensions on both sides of the point. They then agree as unparametrized geodesics toward the tip by uniqueness. Each runs through the entire remaining original time interval by (10). Their past affine velocities are constant positive multiples of one another on that interval. By (6) and smooth convergence at each fixed positive affine distance, these velocities in the common frame $E$ tend to $(-1,\xi)$ and $(-1,\xi')$ as $s\downarrow0$. The multiplier must therefore be one and $\xi=\xi'$. Strict temporal monotonicity on the geodesic implies the two parameters coincide. This proves injectivity on the closed side through the needed bottom $-R$.

## 6. The chart neighborhood, the base and continuation

The map on $\{-R\le T<0,\ |X|\le -T\}$ is a restriction of a smooth diffeomorphism on an open neighborhood. We include the details because uncontrolled geometry immediately outside this set could otherwise affect the application of a window theorem.

First work in the original global coordinates of the target. Smoothness up to each compact piece of the side, established by convergence with all derivatives, permits extension across the smooth side, for example by the local Seeley extension theorem and a smooth partition of unity. We have already defined the map below the required base, and need no extension at $T=0$. The differential is invertible there on the closed cone by the metric comparison. Shrink the open extension inside $T<0$ so that it is locally invertible and the image original time parameter $s$ satisfies (10) with the two constants relaxed by a factor of two. The restriction on the closed cone is proper into $M$ by (10).

For precision, a locally invertible extension of this type can be made globally injective by a further shrinking. Take compact bands of target time $s$ bounded away from zero covering the image, with slightly larger compact bands still locally finite for $s>0$. For each larger band the part of the closed cone mapping into it is compact. The extension is injective on some neighborhood of that compact part. Otherwise take pairs with the same image converging in distance to the compact part. Subsequence limits are equal by injectivity on the cone, and local invertibility is a contradiction. For each smaller closed band remove from the extension domain all points mapping into that band outside the chosen open neighborhood. These removals are locally finite and relatively closed, and none meets the required cone. One may start with bands covering all positive $s$ and ignore larger bands disjoint from the cone by removing their smaller closed preimages. Two retained points mapping to the same event must lie in one common injectivity neighborhood. This gives the asserted chart. Choose the initial frames to respect orientation.

The bottom disk $T=-R$ of the limit cone is acausal in the full spacetime. Suppose that distinct images $p,q$ on this disk satisfy $p\le q$, and let $p_j,q'_j$ be their images under $\Phi_j$. Their original times satisfy $t(p)<t(q)$. Take $p'$ a little to the timelike past of $p$, strictly above $s=a$. For all large $j$, $p'\ll p_j$ and $p'\ll q'_j$. All the connecting segments to these events stay in the truncated causal past of $q_j$, since they are predecessors of their endpoints and original time is increasing. For $p'$ in a fixed small compact neighborhood of $p$ these segments stay on one regular compact strip with labels in $K$. On it there are constants $0<c<C$ independent of $j$ such that
$$
             c\,dt(V)\le dT_j(V)\le C\,dt(V)
                         \qquad(V\text{ future causal}).           \tag{11}
$$
To see this, the pullback metrics are uniformly close to Minkowski, so $dT_j$ controls the full norm of a causal vector in exponential coordinates. The exponential differentials and their inverses in the transported frame are uniformly bounded by §3 and (6). On the fixed compact strip the $E$ norm and $dt$ are uniformly comparable on the future cone. This proves (11) up to the null edge from the inside. Integration gives
$$
        c(t(q'_j)-t(p'))\le -R-T_j(p')
                                    \le C(t(p_j)-t(p')) .
$$
First send $j\to\infty$, then $p'\to p$, a contradiction. This argument includes possible null competitors between the limiting boundary points.

The disk is spacelike and compact. Its slight enlargement at fixed $T$ in the chart is still acausal. If not, a sequence of violations gives a pair on the original disk by compactness and closedness of the causal relation. A coincident limiting pair is impossible by local spacelikeness in a causally convex neighborhood. Decrease the enlargement to keep the bottom strictly to the future of the marked surface. On the closed side the null Gauss lemma gives
$$
 g_\infty((T,X),V)= -T V^0+X\cdot V^{sp}
                 =(-T)\,d(T+|X|)(V),
$$
since this identity holds for each $\Phi_j$. The radial vector on the side is past null, so the right side is nonnegative on all future causal vectors. This is exactly the outflow sign, including tangency. The pullback metric bounds give uniform positive lapse and spatial metric bounds and bounded shift. Its first derivative is bounded, hence the slice supremum of the normal deformation in the new chart is bounded.

We now have the closed outflow window with enlarged acausal base required by [PR 1796, Statement](https://github.com/autonomy414941/truth-mines/blob/4be46f3b1/TruthMines/Results/VacuumCumulativeContinuation/Statement.lean). Its small-growth hypothesis holds even with a bounded integral. That theorem puts the limiting point in the given maximal development. This contradicts (10) in the original global splitting and proves (1). $\square$

## 7. Scope of the conclusion

The threshold uses an upper bound for the excess at **every** late cutoff. The result neither identifies the optimal coefficient nor gives the same lower bound on a lower limit of the ratios. The [model and logical checks](past-log-checks.md) discuss this distinction. For a finite-time clock with an irregular edge the point of the argument is that no lower bound on the radius of an exterior collar is used. The convergence of the exponential maps is proved on the actual causal directions before any extension to open coordinates.

There is a parallel comparison to the [intrinsic past test](https://github.com/autonomy414941/truth-mines-notes/blob/notes/problems/weak-cosmic-censorship/intrinsic-past.md). Under the hypothesized slow growth, any timelike geodesic from the initial surface with a fixed initial boost bound and lying in $P$ retains a uniform bound on its velocity components in $E$. This follows from the same integrated spatial coordinate length and $\omega_i$ estimates as (6), including the compact portion of the time interval. Its duration is bounded by the lapse integral. Thus (5), or even (2) with the lapse and frame estimates, gives bounded absolute integrals of electric curvature and bounded pairwise rapidities of such arrivals. The direct chart proof above avoids using an independent paper continuation assertion.

The theorem concerns the compact-trace obstruction. A quantitative divergence test does not show formation of a closed trapped surface. In particular it cannot replace the separate late affine estimates in the primary conjecture.
