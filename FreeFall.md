# A test for complete future null infinity by signed electric tides of freely falling probes

**Paper theorem for audit.** This turns the observer test of FixedWidths.md into measurements on individual timelike geodesics in a prescribed three-parameter family. Intersections of the geodesics are allowed in the hypotheses. A preliminary application of the causal delay estimate on a space of labels, followed by a time comparison in both directions, is essential for the passage to a genuine observer field.

## 1. Statement

Take the four-dimensional smooth maximal globally hyperbolic vacuum development of smooth complete data on $\mathbb R^3$ with end bounds
$$
             g-I=O_8(|x|^{-\lambda}),\qquad
                k=O_7(|x|^{-1-\lambda}),\qquad \lambda>1/2
$$
in end coordinates, gaining one inverse power per derivative. We use the known exterior of ExteriorDelay.md §2, based on [Shen, arXiv:2405.00735v2, Theorem 3.3](https://arxiv.org/abs/2405.00735v2). Recall the normalization. If $w$ is the area radius of initial coordinate spheres, $u|_\Sigma=-w$, $v|_\Sigma=w$, and $C_0=\{u=-w_b\}$ is the outgoing boundary from a sufficiently large initial sphere, put
$$
 V=-\nabla u,\quad e_3=-2\nabla v,\quad e_4=2\Omega^2 V,\quad
                   T_o=e_4+e_3/4 .
$$
The spacetime metric is $\mathbf g$. Here $V,e_3$ are affine tangents, $\mathbf g(e_3,e_4)=-2$, $e_4(v)=1$ and $T_o$ is future unit timelike. Choose the end far enough out for the small loss $\xi>0$ below. The outgoing generators are complete. The incoming generators $v=R$ from the initial sphere $w=R$ remain on the dependence boundary through $S_R=C_0\cap\{v=R\}$. In particular the labels on $C_0$ have the direct geometric meaning of initial radii.

For each $q\in C_0$ use the timelike geodesic
$$
        \gamma_q(h)=\exp_q(h\,T_o(q)),\qquad 0\le h<L(q)
$$
with maximal future proper duration $L(q)$. In parallel orthonormal frames on its rest spaces integrate the **signed** electric tidal matrix of the Jacobi equation
$$
       J''=\mathcal R_q J,\qquad
                     A_q(h)=\int_0^h\mathcal R_q(t)\,dt .            \tag{1}
$$
Any fixed orthogonally invariant matrix norm will do. The time component of a Jacobi field decouples. The only geometric measurements after the crossings will be durations and (1).

**Theorem.** Fix $1/2<\beta\le1$. Suppose for each fixed $D>0$, for all $q\in C_0$ of sufficiently large $v=v(q)$,
$$
 \begin{split}
                &L(q)>D,\\
                &\sup_{0\le h\le D}|A_q(h)|\le K_D v^{-\beta} .
 \end{split}                                                        \tag{2}
$$
The finite constants and thresholds can grow without restriction with $D$. Then future null infinity is complete in the sense of [Christodoulou, A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf). More precisely, for each $a>0$ and all sufficiently large $R$, **every** inward generator of the positive-time dependence boundary of the initial ball with rim $w=R$ crosses $C_0$ and continues on that boundary at least affine length $a$ after crossing, normalized by the initial future unit normal minus the outward unit normal of the rim.

In addition, on every fixed proper-time interval and for all sufficiently late starts, the geodesics give an embedded smooth collar. For an endpoint $p=\gamma_q(h)$ there, $h>0$, the following formula holds with a common sufficiently late cutoff $v_*$ for that interval:
$$
 \sup_{\substack{r\in C_0,\ v(r)\ge v_*\\ c:r\leadsto p}}
   \big(\tfrac12 v(r)+\mathrm{length}(c)\big)
                  =\tfrac12 v(q)+h .                               \tag{3}
$$
Use future causal curves. The unique maximizer up to parametrization is $\gamma_q|_{[0,h]}$. In particular each such segment is globally maximizing between its endpoints. There is no supposition that a congruence has already been constructed, that a normal time is global, or that there is a curvature bound on the magnetic components or the pointwise electric components. The estimate on (1) is imposed at **every prefix**, with cancellation allowed.

## 2. What is available even on the open domain of existence

Fix numbers $1/2<\alpha<\alpha'<\min(\beta,1-\xi)$ with $\xi$ sufficiently small for the optical estimates and the fixed-width argument. In this section alone suppose only the second estimate of (2), for $0\le h\le D$ with $h<L(q)$. Consider
$$
                 F(h,q)=\gamma_q(h)
$$
on those parameters, without identifying any two points. Its domain is relatively open up to the fixed truncations, by ordinary smooth dependence for geodesics.

On $C_0$, $\chi=-\mathbf g(T_o,V)$ is bounded above and away from zero and has tangential derivative $O(v^{-1+\xi})$. Also $|\nabla T_o|_{G_o}\le C v^{-1+\xi}$, with $G_Y=\mathbf g+2Y^\flat\otimes Y^\flat$, $G_o=G_{T_o}$. Use the physical chart comparisons from ExteriorDelay.md §2, with angles on $S_R$ scaled by $R$ and transported along $e_4$. For $X\in T_q C_0$, the projection $J(0)$ of $X$ on $T_o^\perp$ has norm between $|X|_{G_o}/\sqrt2$ and $|X|_{G_o}$ by nonnegative squared Lorentz length. The rest component $J$ of $dF(X)$ has $J'(0)=\nabla_X T_o$. With $Z=J'-A_q J$ it satisfies
$$
                  J'=A_qJ+Z,\qquad Z'=-A_q Z-A_q^2J .
$$
By (2) on the existing segment, Gronwall and the initial estimates give
$$
 |J(h)-J(0)|+|J'(h)|\le C_D v^{-\alpha'} |X|_{G_o}
                      \qquad (0\le h\le D,\ h<L(q)).               \tag{4}
$$
Indeed first bound $J,Z$ by $C_D|X|$, then integrate the second equation and use the first. The longitudinal component is constant, as all the geodesics have unit speed. The three rest components therefore remain an isomorphism. With $dF(\partial_h)=\dot\gamma_q$ this proves local invertibility throughout, without a bound on derivatives of $A_q$ in the labels.

Pull back the vacuum metric and use $T=\partial_h$. On this label space, equipped with its own smooth metric, the bounds just proved imply uniform coordinate comparison of $G_T$ and
$$
       |\nabla T|_{G_T}\le C_D v^{-\alpha'},\qquad
               -T^\flat=dh+\tfrac12\,d\bar v ,                     \tag{5}
$$
where $\bar v=v(q)$ is constant on the lines. The derivative follows by the Jacobi variation formula and $\nabla_T T=0$. For the one-form, pairing $T$ with transported label vectors is constant, and on the sheet the initial form $-\mathbf g(T_o,\cdot)$ is exactly $dv/2$. Thus $\tau=h+\bar v/2$ has negative gradient $T$. In particular the length of every future causal path in this region is at most its $\tau$ increment with equality only along observer lines, by the reverse Lorentz Cauchy inequality.

We record another fact for use on domains where existence is only partial. Consider a continuous path of bounded parameters with compact label range, in the range of (4), traced backwards from an existing point. Suppose wherever it exists along this continuation it maps by $F$ to a past causal path. Then it cannot stop by failure of geodesic existence at a limit parameter still in the indicated finite range. In fact all intermediate endpoints are in the causal past of the final event, and all their generating timelike geodesic segments are in the intersection of that past with the causal future of the compact set of starts. This is compact by global hyperbolicity. A smooth temporal function on this compact set controls the coordinate speeds in its own time, and integration of the logarithm of the geodesic energy in that time bounds the velocities. Explicitly for its smooth unit normal $Y$ and velocity $U$, the derivative of $-\mathbf g(Y,U)$ in proper time is bounded by $C(-\mathbf g(Y,U))^2$ and the derivative of temporal time is at least $c(-\mathbf g(Y,U))$. Initial energies are bounded by compactness. Compactness in the tangent bundle and ordinary geodesic continuation therefore give existence through the limiting parameter and in a neighborhood. Equivalently apply continuous dependence on this compact set to a sequence of starts and durations converging to the proposed first failure. This argument uses neither injectivity of $F$ nor any condition on its values outside this family.

## 3. Lifting competitors on the space of labels

Now assume (2) in full. Fix the desired inner width $D_0\ge1$. First take $B$ larger than $2D_0\sup\chi$ and one. Choose an available $D$ sufficiently large depending only on $B$ and uniform comparisons, as in FixedWidths.md §§2–4. In applying that note use an exponent between $\alpha'$ and $\min(\beta,1-\xi)$ for the observer bound, which is possible by (4) with this slightly larger exponent. Only after this choice of $D$ do we take the starting labels sufficiently large.

We explain why the past containment calculation in those sections applies **before** proving injectivity. Work entirely on the positive label slab with its pullback metric. Attach the known exterior along $h=0$. Locally the map to spacetime extends across the interface as a local isometry by the exponential formula near zero, with the ordinary exterior identification on the known side. This gives a smooth abstract collar. The local identifications on the negative side can be taken on a common variable strip. For instance on each compact interval of labels the negative exponential map is an embedding for a sufficiently small thickness by transversality and compactness. Take the thickness on overlapping unit intervals small enough that the change of the exterior $v$ is less than $1/4$, and apply the embedding check on intervals enlarged by two. Thus no remote overlap is used. There one extends $T$ smoothly, interpolating back to $T_o$ on the negative side as in SquareRootCollar.md §2. In this case the traces are already identical. Both derivatives are $O_D(v^{-\alpha'})$ on a sufficiently thin smooth strip, by (5), the known-side bound and continuity, and the difference costs the strip thickness times this bound. The interpolating cutoff has the reciprocal thickness cost as shown there.

The hypotheses of the chart and action calculations are now satisfied on this **abstract** region. In particular $G_T$ has uniform comparisons on boxes $-3L_0\le h\le D$ near $\bar v=R$, $L_0=cR^\alpha$, with the full scaled width on the known side. The label sheet is the prescribed null graph and $V$ is affine. HalfBox.md and the translated action calculation in FixedWidths.md use only these local vacuum boxes, the bounds on $T$ and the graph and the time comparison, all preserved by local isometry. The physical sizes needed are known before imposing the large-label threshold. On the inner part set
$$
                 f=\bar v-w_b+C_*h,\qquad H=\chi(q)h .
$$
The differential $df$ is uniformly temporal for $C_*$ sufficiently large as in ExteriorDelay.md §3. For a sufficiently high fixed bottom $f=f_0$, the conclusion of FixedWidths.md §4 says that a backwards causal path from $0<H\le B$ cannot cross $H=2B$ before hitting $h=0$ or the bottom. This is the loss estimate on arcs $B\le H\le2B$ in that proof. It uses no energy estimate on the label space. In particular the top $h=D$ is inaccessible and the bottom can be taken high enough to avoid the lower label edge.

Let $p=F(h,q)$ with $0<h\le D_0$. For a causal competitor from $r\in C_0$ lift it backwards from this chosen preimage as long as it stays above the bottom and $h>0$. A first loss of lifting in this range is impossible. Indeed the parameters are bounded by the two time levels, the bound on $H$ and the compact angular sections. The coordinate speed in $f$ is bounded in this compact region, giving a limiting preimage. The local diffeomorphism property continues the lift. This is path lifting only for the specified causal arcs, without any covering-map assertion.

The bottom with $0\le H\le 2B$ has compact image $K$ independent of $q$. The set $C_0\cap J^-(K)$ has bounded $v$. For the latter fact, $C_0$ lies in the future of a fixed compact initial sphere, and the optical triangles through bounded $v$ are compact. More directly each point of $C_0$ is reached by an incoming generator from the initial rim $w=v$, and $J^-(K)\cap\Sigma$ is compact by the Cauchy property. Choose $v_*$ strictly larger than this bound and large enough that all starts above it and $0\le h\le D_0$ lie above the bottom. Thus if $v(r)\ge v_*$ the lift cannot hit the bottom.

A lift arriving at $r$ must have $h=0$ there, since $h>0$ maps into the chronological future of $C_0$ and $C_0$ is achronal. If it hits $h=0$ earlier in the backward traversal, the portion from $r$ up to that hit belongs to $C_0$. Indeed the known side contains the past down to $\Sigma$ of the hit, and $u$ is nondecreasing with value $-w_b$ at both ends. Equality implies a generator segment and $v$ is nondecreasing along it. This part has a lift on the interface. Consequently the whole competitor lifts from $(0,r)$ to $(h,q)$.

## 4. Maximization, injectivity and the generator conclusion

Integrating (5) gives
$$
         \mathrm{length}(c)+v(r)/2\le h+v(q)/2
$$
with equality exactly for the indicated observer line, including the case of a putative null segment along the interface. This proves (3). If another representation $p=F(h',q')$ with the same inner width and late-label threshold exists, apply the same inequality in the two orders to these two observer paths. Equality holds, so each lifted path follows the observer. Hence $q'=q$ and $h'=h$. The interface itself is embedded and disjoint from the positive part by achronality. By taking a slightly larger inner width and passing to a smaller late region, the local diffeomorphism is thus an embedding on a neighborhood of the desired slab. Near the initial face use the known-side extension, which does not meet the positive image.

We have obtained a genuine smooth unit timelike field on the spacetime region for each fixed width, with crossing boost one, and derivative bound (5). Apply FixedWidths.md with exponent $\alpha'>1/2$, decreasing the auxiliary exponents of its proof if needed. That theorem excludes both a focal point and a competing arrival before the stated target length on the actual dependence boundary. This proves the result.

The late-time cutoff for (3) may depend on the fixed duration. No unrestricted global distance formula from the first sphere has been asserted. Also (2) is a geometric hypothesis on the development. In particular the local Riccati estimate on every existing prefix, alone, cannot be substituted for a proof that the prefixes are sufficiently long.
