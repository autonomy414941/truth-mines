# Arbitrary large enclosures, filling holes and a uniform alternative for the reference

**Research argument for audit, 29 December 2026.** This is an application of the exterior estimates to the quantifiers of the [A26 statement](main-statement.md). The argument is conditional on the optical and spacetime harmonic comparison results identified below, which are research arguments on paper. We do not assume a complete incoming foliation beyond the known exterior. A second note [enclosure-clock.md](enclosure-clock.md) gives the needed comparison for the moving, possibly very irregular, enclosures.

## 1. Result and scope

Work in one smooth vacuum development in the question. Use $T$ for the future unit normal of its marked Cauchy surface $\Sigma=\mathbb R^3$. A bounded connected smooth open domain $B$ starts its incoming normals with velocity $T-N$ for the **outward** unit spatial normal $N$. The front means the actual future frontier from $\Sigma\setminus B$, restricted to positive times. Call $B$ successful to $A>0$ for $B_0$ if $\overline B_0\subset B$, each such normal crosses the outgoing front from $B_0$, and it stays generating up to crossing and for $A$ further affine units. We only use strict pre-end portions, so the choice at the last parameter is immaterial. The reference $B_0$ need not be a sphere. Write $B^{\rm fill}$ for filling all bounded holes, that is, deleting from $\Sigma$ the unbounded component of the closed complement.

**Theorem 1 (large enclosures).** Suppose the reference domains all lie in one fixed compact ball, allowing even a different reference for each experiment. If $B_i$ are successful to $A_i\to\infty$ and their maximum initial radii tend to infinity, then the $B_i^{\rm fill}$ exhaust the marked initial slice. Each filled domain is successful for the same reference and length. Equivalently, for each fixed ball to be included, there is an upper bound on the post-crossing lengths for successful domains reaching far enough out whose unbounded exterior still meets that ball. The bound is for a fixed development. There is no claimed uniformity over neighboring developments for the large-radius conclusion.

There is a further necessary condition. In the setting of the theorem the spacetime must have the **first** large-scale alternative of [main-rims, §5](main-rims.md). In particular there are scales tending to infinity at which the ordinary incoming spheres generate up to any fixed fraction less than one of their original radius from the slice, outside a vanishing fraction of the sky. This consequence is in measure and does not supply the experiment on every normal.

Let $W$ use one fixed reference with complete outgoing front and successful length tests for all $A$, and $W^{\rm ex}$ require in addition that a prescribed compact set can be included for each test. Both use true maximal affine domains. Let $W^{\rm bd}_r$ use a fixed reference and arbitrarily long successful enclosures all contained in the marked coordinate ball of radius $r$, still with the same complete outgoing requirement.

**Corollary 2.** With the stated comparison inputs, in each development
$$
                      W\quad\Longleftrightarrow\quad
                           W^{\rm ex}\ \lor\ W^{\rm bd}_{r_*}.      \tag{1}
$$
Here $r_*$ can be fixed **uniformly by the initial end bounds**, for example on a common bound for the first two weighted metric jets and first weighted second-form jets. The bounded alternative is not asserted impossible. For $W^{\rm ex}$ all sufficiently large round outgoing references work, still allowing arbitrary smooth enclosing shapes. Thus outside the bounded alternative, neither an arbitrary moving reference nor uncountably many possible fixed references are needed.

There is an important conditional consequence for transferring genericity across the temporal coordinate classes. Either the reference stays in the unchanged core of a far change of slice, or the prescription of an additional compact set in the successful enclosure is available. Those are exactly the two cases needed in [gauge-tests.md](gauge-tests.md), §§3, 6. We address this separately in [one-gauge.md](one-gauge.md).

## 2. Reduction to a past-closed family

First, the unbounded component of the closed complement contains the entire exterior of a large ball. The smooth compact boundary has finitely many components, and the frontier of the filled domain is a union of the old boundary components, with the same orientation. This follows from the local two-sided collars. The filled domain is open and bounded, and is connected since every bounded complementary component attaches to the original connected domain through a collar. It admits a smooth global defining function by a signed collar defining function continued by constants. A surviving normal still starts in the forbidden closed side, which has only decreased. Each positive generating point is still reachable from its foot and cannot have an earlier timelike arrival from this smaller exterior. Points strictly to its past are outside the exterior future by push-up. Thus it stays on the new frontier. The outgoing crossing is unchanged.

Use a coordinate sphere large enough to contain the closures of all references with room, and far enough for the complete exterior comparison. Write $C$ for its outgoing sheet. Let $v$ be the initial area label, strictly increasing with coordinate radius in that end, extended boundedly on the core. Put $R_i=\max_{\overline B_i} v$. For any event $y$ use $\mathfrak v(y)$ for the maximum initial label in its causal past. Only large values of this maximum are relevant. For a fixed $m$ define the following past-closed family in $J^+(\Sigma)$:
$$
 \mathcal P_m=\{y:\ \text{a continuous path in }\Sigma\setminus I^-(y)
                 \text{ joins }\overline B_m(0)\text{ to infinity}\}.     \tag{2}
$$
A path to infinity can be taken proper. Past-closed here is an order property within $J^+(\Sigma)$, with no assertion of topological closedness. If $\overline B_m(0)$ is missed even in part by $B_i^{\rm fill}$, the unbounded closed exterior supplies such a path for **every** generating point of the incoming front of $B_i$. Indeed the complement is locally path connected, and outside a fixed ball for that domain is the ordinary exterior. The full path avoids the chronological past by generation. This observation is valid for the whole generating portion, including far beyond the crossing.

For every inside event $y\in\mathcal P_m$ with $\mathfrak v(y)$ large, let $K_y=J^-(y)\cap\Sigma$, $R_{\rm e}=\max_{K_y}|x|$ and
$$
                 a_y=\left(3|K_y|_{\rm Euc}/(4\pi R_{\rm e}^3)\right)^{1/3}.
$$
Here inside means $I^+$ of the open ball giving $C$. The individual shadow theorem [main-sphere, §1](main-sphere.md) gives, uniformly on this family,
$$
                             a_y\longrightarrow 1/2.              \tag{3}
$$
In fact any subsequence with $a_y\to a>1/2$ would, after passing to a limiting maximizing direction $n$, cover every compact subset away from zero of the open ball of radius $a$ about $(1-a)n$, in **rescaled chronological** traces. That ball contains the whole round sphere of any fixed radius strictly between zero and $2a-1$. The corresponding physical sphere separates the starting ball in (2) from infinity. Mere convergence in volume or Hausdorff distance would be insufficient for this argument.

## 3. Localizing the optical input

We record the dependence in the optical argument because using a global second alternative on the strength of (3) for a subfamily would be unjustified.

**Lemma 3.** For any past-closed family $\mathcal P$ satisfying (3) on its inside events, the aperture bound
$$
       R_y^2\operatorname{dist}(n,n_y)^2\le C(1+R_y-v),\quad
       C(v,n)\le y,\quad R_y/2\le v\le R_y,\quad R_y=\mathfrak v(y)   \tag{4}
$$
holds on that family at all sufficiently large $R_y$, where $n_y$ is any maximizing incoming mark. Marks in (4) are the incoming marks at their own labels. On $C$ itself the bound follows by the known shift, or one can use angular coordinates transported along its rulings.

*Dependence check.* Use the following geometric input from the research notes.

1. The implication A to B of [main-escape, §§1–4](main-escape.md) uses the limiting tangent ball for the offending vertex, and again for the intermediate event $y$ of maximum label $ML$ in §4 there when it is inside. That event is on the connector to the offending vertex, hence belongs to $\mathcal P$. For the known side that proof uses the exterior comparison instead. The common graph estimates in §§2–3 concern the individual vertex. Thus contacts of labels at least $w$ in the past of any such vertex have angular distance tending uniformly to zero as $w\to\infty$, even without an upper bound on the ratio of labels.
2. In [main-fixed-lifetime, §§2–4](main-fixed-lifetime.md) restrict attention on the round incoming front of label $V$ to directions generating through a fixed large $T$ after $C$ whose point at $T$ belongs to $\mathcal P$. Every earlier positive point on that segment is then also in the family. The compact slab of emitters and the positive area of last contacts with $\ell\le C_1 V$ in §2 there use exactly the angular conclusion of step 1 at those points. The forward reciprocal bound (4) of that note is for arbitrary subsets of the retained round directions. The anchoring directions in the known strip need no membership in $\mathcal P$. The same change of variables (7) and count (8) there therefore bound the solid angle of these directions by $C/V$ for one fixed $T$. For endpoints use a slightly shorter strict test before counting. There is no conclusion needed about longer lifetimes of rays which have already left the family.
3. In [main-flight, §§1, 7](main-flight.md) the contradiction sequence has the small angular separation from step 1. In §7 there the projected earlier round hits on label $\lambda R$ are predecessors of the vertex. The lower bound on their available generating times is $HD/3$ with fixed $H>0$ and $D\to\infty$. Thus all the retained earlier directions counted there generate past the fixed $T$ of step 2 **in the family**. Their solid angle is bounded below by a positive multiple of $D/R$, contradicting step 2. The other estimates on available regular round segments use no global second alternative. Doubling along a causal curve to the vertex uses only predecessors. This gives the fixed-fraction localization, i.e. angle bounded by $C_\alpha/\sqrt{R_y}$ at labels above $\alpha R_y$ for every fixed $\alpha>0$.
4. Now [main-aperture-transfer, §1](main-aperture-transfer.md) applies to this family exactly as stated. Its hypothesis is the localization of step 3. This gives (4).

If measurability of the family itself is in question in step 2, take as receiving labels any compact subset of directions with the required past segments, or use the measurable superset given by the actual compact-slab incidences in §2 of the cited note on almost all of $0<s<T$. The counting argument on this superset is identical. Alternatively for (2) one may use the family with a path only to a fixed large integer ball exterior beyond each initial trace, then take a countable union in the cutoff. The finite path test is a projection with continuous-path witnesses of a Borel condition and hence universally measurable on spacetime. A path can be continued outside the trace to infinity. $\square$

## 4. A flat patch at a top point of an arbitrary rim

Here is the new geometric step. We first work independently of the localization in Lemma 3. Drop the index $i$ when no confusion can arise. Let $R\to\infty$ and $A\to\infty$, with **no relation between their rates**, for a sequence of successful enclosures. Fix a maximizing foot $x_*$ on each rim. There the spatial normal agrees with the radial metric normal by internal tangency to the enclosing coordinate sphere. Thus the corresponding incoming ray is the standard incoming $v=R$ ruling throughout the known side. Use $n_*$ for its initial angle. The first contact at $C$ is strictly before the required crossing because the ball defining $C$ contains the original reference with a margin. In particular the argument applies also when the original reference is very far from round.

Use the exterior frame and bounds of [main-zoom, §2](main-zoom.md), obtained there from the exterior theorem of [Shen](https://arxiv.org/abs/2405.00735v2). Write $C_j=\{u=u_C-2j\}$ for $j\ge0$, with $C_0=C$ in this notation. These sheets are in the **known** region, each from a larger coordinate ball for $j>0$. Use $P$ along their generators with $Pv=1$, $L=-\nabla v$ with $Lu=(2\Omega^2)^{-1}$ and $\mathbf g(P,L)=-1$. The optical rest vector is $P+L/2$. For fixed $J$ the range $0\le j\le J$ is used with $R$ sufficiently large. On each $C_j$ take the incoming angular mark at $v=R$ and extend it by outgoing transport. Use physical angular coordinates $X=R\exp_{n_*}^{-1}(n)$ near the top mark. Thus a bounded disk in $X$ has screen metric tending uniformly to $I/4$ for $v=R+O(1)$ on the specified sheets.

Let $G_j(n)$ be the first $v$ where the outgoing ruling on $C_j$ is reached by the closed exterior $\Sigma\setminus B$. It exists no later than $R$, by the standard incoming $v=R$ ray from each point of that sphere. The high part of this graph is smooth. In particular the assertion holds wherever $G_j\ge R-M$ for each fixed $M$ at sufficiently large $R$. At such a first hit the connector from the initial exterior is an inward normal from the rim. It cannot have turned into a non-generating ray since a chronological arrival would be open. Every used normal passes the reference test. This hit precedes the required crossing since the reference future is strictly inside the ball future giving $C_j$ above the slice. Thus it is strictly before cut and end of the incoming normal. The two null directions are transverse, since parallel directions would have the same backward ray and a common initial foot on the starting sphere of $C_j$ and on $\partial B$ with the same tangent. In fact the outgoing continuation would then stay on $C_j$ forever and could never hit the required reference front. A connector arriving on that very outgoing ruling at a high positive time could only start at its initial foot. Regularity, the implicit function theorem, compactness of the possible earlier connectors at fixed geometry and bending beyond a transverse hit give the claim. In this reasoning a ruling reached initially has its first label at the starting sphere, not in the high part. Away from the high region we need only the clipped functions $\max(G_j,R-M)$, which are continuous. For example closedness gives lower semicontinuity at positive labels and any transverse positive arrival gives upper semicontinuity by a slightly later timelike arrival. At an initial contact, a nontimelike arrival continuing along the ruling throughout an interval would again force a generating normal coincident with the ruling. The reference test excludes that possibility.

We have $G_j(n_*)=R$ by the generating property at the maximizing foot and transversality. An earlier arrival along that outgoing ruling would give strict chronology by bending, with the coincident case just excluded.

**Proposition 4.** On every fixed physical disk $|X|\le M$,
$$
                 \sup_{0\le j\le J}
                   \left(\|G_j-R\|_\infty+
                          \|d_XG_j\|_\infty\right)\longrightarrow0.   \tag{5}
$$
No derivative bound on the initial rims other than the individual smoothness is assumed.

### 4.1. Energy on the known side

A high first hit can in principle have a large slope. We first give bounds independent of that slope. If $k$ is its incoming affine velocity normalized on the original slice, write
$$
 k=h L+bP+V,\qquad h,b\ge0,\qquad |V|^2=2hb,\qquad
 E=-\mathbf g(k,P+L/2)=h+b/2 .
$$
Here $V$ is in the screen, $b=dv/d\lambda$ and $h=2\Omega^2 du/d\lambda$. Throughout the past segment from the slice to this hit,
$$
                              c\le E\le C .                         \tag{6}
$$
Indeed it lies in the past-saturated exterior of the starting sphere by the exterior comparison. For a small $\xi<1/8$ put $y=|u|$ and $F=v^{-1+\xi}y^{-1-\xi}$. From (4) of [main-zoom](main-zoom.md),
$$
       |(\log E)'|\le C\{ h F+b v^{-7/4+\xi}
                              + |V|(F+v^{-2+\xi})\}.               \tag{7}
$$
For the $L$ derivative use $\nabla_L L=0$ and the bound on $\nabla_LP$. For the $P$ derivative use $\nabla_P P=\kappa_4P$, the screen bound on $\nabla_PL$ and the other components from the null pairings. For a screen derivative the principal spherical terms of the two Weingarten maps cancel in $B_P+B_L/2$, and the normal connection costs $O(F)$. These give (7) by differentiating the pairing. All terms have bounded integrals, independent of the two endpoint labels. In particular use Cauchy–Schwarz on $|V| F$ with
$$
         \int h y^{-1-\xi}\,d\lambda\le C,\qquad
         \int b v^{-2+2\xi} y^{-1-\xi}\,d\lambda\le C
$$
using monotonicity of both optical labels. For the other mixed term $|V|v^{-2+\xi}$ use the square integrals $\int h y^{-1-\xi}$ and $\int b\,v^{-4+2\xi} y^{1+\xi}\le C\int v^{-3+3\xi}dv$. The initial optical energy is bounded above and below by the initial normalization and the exterior estimates. This proves (6).

### 4.2. The expansion inequality on the high cut

Let $g_v$ be the screen metric on the fixed-$v$ sections of $C_j$ in the outgoing coordinates. Use $G=G_j$ temporarily. The cut metric is $q=g_{G(n)}$ and its future transverse null normal paired to $-1$ with $P$ is
$$
                  K=L+D^qG+\tfrac12 |dG|_q^2 P .
$$
The original velocity is $k=hK$ at the hit, so by (6)
$$
                           h^{-1}\le C(1+|dG|_q^2).
$$
Since it stays generating for at least $A$ more units, its expansion at the cut is at least $-2/A$ by Raychaudhuri, hence $\theta_K\ge-2/(hA)$.

For precision use $X_a$ the fixed-label angular coordinate vectors with $[P,X_a]=0$, $G_a=\partial_aG$ and $\zeta_a=\mathbf g(L,\nabla_{X_a}P)$. The expansion from the tangent vectors $X_a+G_aP$ is
$$
 \theta_K=\Delta_q G+\operatorname{tr}B_L-2\zeta(D^qG)
                          +(\kappa_4-\tfrac12\operatorname{tr}B_P)|dG|_q^2.
                                                                    \tag{8}
$$
Indeed the fixed-section Hessian trace term before forming $\Delta_q G$ comes with $|dG|^2\operatorname{tr}B_P/2-2B_P(DG,DG)$. The change from the fixed section to the cut Laplacian adds $|dG|^2\operatorname{tr}B_P-2B_P(DG,DG)$ to the fixed-section Hessian trace, by $\partial_v g_v=2B_P$. This gives (8). Thus wherever $R-1<G\le R$, for $0\le j\le J$,
$$
             \Delta_q G\ge-\varepsilon_i(1+|dG|_q^2),\qquad
             \varepsilon_i=C_J(R^{-1+\xi}+1/A)\to0 .               \tag{9}
$$
The constants may be enlarged for any other fixed height gap.

Define $Z=(1+G-R)_+^2$ and extend the metric by $g_{\max(G,R-1)}$ below the active region. It is uniformly comparable to the Euclidean metric in physical angular coordinates. In the weak sense $\Delta_q Z\ge-2\varepsilon_i$ since the positive gradient term from the square absorbs that of (9) for large $i$. There is no negative interface term at the cutoff by vanishing of its first derivative. Now $1-Z\ge0$ vanishes at $X=0$. The interior weak Harnack inequality for nonnegative supersolutions in divergence form gives
$$
                 \int_{|X|\le M} (1-Z)\,dX\longrightarrow0          \tag{10}
$$
for each fixed $M$, uniformly in these $j$. Apply it on a larger fixed disk to $-\operatorname{div}(\sqrt{\det q}\,q^{-1}D(1-Z))\ge-C\varepsilon_i$. A bound for any positive power suffices since $0\le1-Z\le1$. The ellipticity is uniform and no derivative of a limiting graph metric is used.

### 4.3. From volume to uniform first derivatives

Suppose on a fixed disk that the slope reaches a fixed small $\delta>0$ along a straight line from the center, stopping at the first such point. Measure slope in the screen metric. Choose $\delta$ small relative to the fixed disk radius so that up to this stop $G>R-1/2$, by comparability and the zero loss at the center. This is legitimate by continuing until the first slope or height violation. At the chosen point start the normalized $K$ of (8) backwards a unit affine time in the known region. Initially $h=1$, $b=\delta^2/2$ in this normalization. Through that unit interval the pairings change by $o(1)$, uniformly for $0\le j\le J$. Indeed on a slightly larger fixed range of $u$ and $v=R+O(1)$ all the connection coefficients for the two null vectors are $o(1)$ by (4) of main-zoom. The null relation controls the screen velocity. The earlier piece exists because the causal past is in the regular exterior down to the initial slice, and bounded speeds cannot reach that slice or a margin of the enlarged optical box in the specified time, choosing it sufficiently large. Equivalently follow the actual incident segment back, using the same speed bounds. The point $z$ reached there is on the generating front from $\Sigma\setminus B$. It has
$$
       v(z)\le R-\delta^2/3,\qquad u(z)\le u(C_j)-c_0
$$
for some $c_0>0$, with bounded optical displacements and bounded physical angular displacement.

An entire disk of fixed positive physical radius on $C_j$ at $v=R-\delta^2/6$ is chronologically to the future of $z$. Indeed use paths linear in $u,v$ and short angular segments, using the uniform lapse bounds, the comparable physical screen metric and vanishing physical angular shift over bounded intervals. Use incoming coordinates along $L$ for this comparison. Conversion to marks extended along $P$ from $v=R$ costs $o(1)$ in physical positions on these intervals by the shift estimate of main-zoom. Thus on a set of fixed positive area in a larger fixed disk $G\le R-\delta^2/6$, contradicting (10). Every sufficiently small fixed slope threshold is therefore eventually unavailable. Integration from the center proves (5). $\square$

This proof does not infer small individual shear from a bound on expansion. In particular it uses an elliptic inequality on the cut and a short causal comparison to control the slopes. No assumed pointwise bound on spacetime curvature for the tilted incident rays occurs in (5).

## 5. Applying the moving-cut incidence estimate

Suppose now that all the generating points above $C$ on these incoming fronts belong to a fixed past-closed family satisfying (3). Lemma 3 gives (4). At the $v=G_0(n)$ crossings in (5) use $K$ paired to $-1$ with $P$ at $C$, and extend it affinely. Its affine interval after $C$ is at least $h A$ since $k=hK$ there, with $h$ bounded below by (5)–(6). Every point on each fixed tested segment of physical duration $T$ has
$$
                       R-o(1)\le\mathfrak v(y)\le R                \tag{11}
$$
on fixed disks about the top. The lower bound uses its own predecessor on $C$, the upper one uses generation and the containment of $\overline B$ in the outer sphere. In detail an initial causal predecessor strictly outside the outer sphere would permit a timelike arrival by varying the initial point in the open exterior. The constants and convergence may be used on disks and earlier strips of any prescribed **fixed** size. They may therefore be used on slowly increasing such sets by diagonal selection.

[The moving-cut estimate](enclosure-clock.md), Theorem 1, bounds $T$ by a fixed constant under precisely these conditions. This contradicts the availability of every fixed $T$ on whole disks. Taking $\mathcal P=\mathcal P_m$ for a fixed missed ball proves exhaustion after filling. For the additional large-scale consequence, the global second alternative of main-rims would give (3) everywhere in the inside, again a contradiction. This proves Theorem 1.

To prove (1), choose enclosures for increasing integer tests of one fixed reference. Outside a fixed radius $r_0$ the inward expansion at the point of maximum coordinate radius $r$ satisfies
$$
                   \theta_{\rm in}\le -2/r+O(r^{-2})\le-1/r .
$$
Indeed internal tangency gives the mean curvature lower bound by that of the coordinate sphere and the second form is $O(r^{-2})$. The Raychaudhuri bound is $2r$ on the total generating affine length from this point. The radius $r_0$ depends only on the indicated finite initial end bounds. This is the same outer-contact calculation as in [the maximal-radius argument](main-finite-cone-large-shear-nonexhausting-calibrated-sky-alt2-generic.md), without needing an initially spherical reference. If there are infinitely many such tests reaching beyond $r_0$, along that subsequence the radii tend to infinity. Theorem 1 then gives $W^{\rm ex}$. Otherwise choose $r_*=r_0+1$ and use the remaining enclosures for $W^{\rm bd}_{r_*}$. The reverse implication in (1) is direct. Given $W^{\rm ex}$, enlarge the fixed reference to any sufficiently large concentric coordinate sphere. Its outward normals are complete by the exterior input. The enclosing domains can include its closure, and the crossing of its larger causal future happens no later, by inclusion, strict initial separation and continuity. This proves the corollary.

In particular this argument uses **no** hypothesis that positive-energy ends admit a continuous choice of smooth near-optimal enclosing domains. The primary obstruction that remains is the actual realization of arbitrarily long tests at generic data. The moving-cut estimate addresses the geometry of successful tests and supplies no reason those tests must exist.
