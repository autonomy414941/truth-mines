# A limit law for the shortest free-fall duration on late cuts and sparse tests for A26

**Paper theorem for audit.** We remove the uniform duration hypothesis in FreeFall.md, replacing it by the existence of long segments at sparse positions and on arbitrarily separated cuts. We also obtain an asymptotic alternative for the infimum duration. The proof works on the **open** set of existing probes. In particular a duration lower bound on a half-line is deduced, never used to obtain that same lower bound.

## 1. Statement

Use the smooth four-dimensional asymptotically flat vacuum development on $\mathbb R^3$, sufficiently distant outgoing $C_0$, labels $v$, cuts $S_R$, optical fields and free-fall probes of FreeFall.md. In particular the data have the stated $O_8,O_7$ bounds with $\lambda>1/2$. Write
$$
 \gamma_q(h)=\exp_q(hT_o(q)),\quad T_o=e_4+e_3/4,\quad
       0\le h<L(q),\qquad \chi(q)=-\mathbf g(T_o,V)(q).
$$
Here $V=-\nabla u$ is affine, normalized by the initial area radius as there. Put
$$
       M(q)=\chi(q)L(q),\qquad
                     \mu(R)=\min_{q\in S_R} M(q).
$$
An infinite value is allowed. The minimum exists by lower semicontinuity on the compact label sphere. Recall $0<c\le\chi\le C$ and $|\nabla_{C_0}\chi|\le C v^{-1+\xi}$ in the known observer metric.

Fix $1/2<\beta\le1$ and an auxiliary exponent $1/2<\alpha'<\beta$. Use sufficiently small optical losses $\xi<1-\alpha'$ as in FreeFall.md. The sole tidal hypothesis is that for each fixed $D>0$, all sufficiently late $q$ and **only for the existing prefixes** $0\le h\le D$, $h<L(q)$,
$$
                \left|\int_0^h\mathcal R_q(s)\,ds\right|
                                      \le K_D v(q)^{-\beta}.         \tag{1}
$$
This is the signed electric tidal integral in parallel rest frames on the single family of timelike geodesics $\gamma_q$. No observer field, curvature bound outside those probes, quantitative lifespan or regularity of a set of missing endpoints is assumed.

**Theorem 1.** Under (1), $\mu(R)$ has a limit $M_\infty\in[0,\infty]$ as $R\to\infty$. More precisely for any $1<\sigma<2\alpha'$, any $0<B_-\le B_+<\infty$ and all sufficiently large $R$,
$$
 \mu(R)\ge B-R^{1-\sigma}
 \quad\text{if}\quad B_-\le B\le B_+,\qquad
                   B\le\limsup_{v\to\infty}\mu(v).                 \tag{2}
$$
If $M_\infty=\infty$, future null infinity is complete in the sense of [Christodoulou A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf), with the stronger all-sufficiently-large initial-ball conclusion of FreeFall.md.

**Theorem 2.** Suppose (1) holds. Either of the following tests suffices for $M_\infty=\infty$.

1. For arbitrarily large fixed $D$, on a sequence of cuts $S_R$, $R\to\infty$, there are samples forming a net of physical covering radius $o(R^{\alpha'/2})$ in the induced metric of $S_R$, with $L(q)>D$ on the samples.
2. In test 1 the segments surviving to proper time $D$ can instead be **any** future unit timelike geodesics launched at those samples with initial boost relative to $T_o$ at most a fixed $K$ independent of $D$. No regular dependence of these choices on the samples is required. The tidal measurements (1) continue to use the original family only.

The sequences may depend on $D$ and there is no restriction on successive ratios of radii. Equivalently for this conclusion, given (1), one may test the original family on **whole** arbitrarily late cuts for each desired duration. A further alternative in terms of the incoming dependence boundary is given below.

If $M_\infty<\infty$, then for every $K<\infty$, $K\ge1$, there are $D_K<\infty$ and $c_K>0$ such that **on every sufficiently late cut** there is a metric disk of radius $c_K R^{\alpha'/2}$ from which every future unit timelike geodesic of initial boost $\le K$ has duration at most $D_K$. In particular these are incomplete geodesics of the original development. This is a positive-area obstruction, with area bounded below by $c'_K R^{\alpha'}$ in physical units. It is not a positive fraction of the cut asserted uniformly in $R$.

Thus failure of complete future null infinity forces either violation of (1) or this persistent family of incomplete probes. The statement does not assert incompleteness of null infinity in every spacetime with timelike geodesic incompleteness.

## 2. A one-sided existence estimate from global hyperbolicity

Use the label domain and pullback metric of FreeFall.md §2. In any fixed range of $H=\chi(q)h$ and for all sufficiently large $\bar v=v(q)$, as long as the parameters exist, we have
$$
   T=\partial_h,\qquad |\nabla T|_{G_T}\le C_D\bar v^{-\alpha'},
   \qquad -T^\flat=dh+d\bar v/2 .                                  \tag{3}
$$
Here and below the subscript $D$ permits dependence on any fixed upper bounds for the delays used and the corresponding constants in (1), using $h\le H/\inf\chi$. At scales $|\bar v-R|\le c R^{\alpha'}$ use the uniformly comparable physical angular charts transported by $e_4$ in ExteriorDelay.md §2. These are available because $\alpha'<1-\xi$. They have bounded diameter constants for disks up to a fixed small multiple of $R$. The metric $G_T$ is uniformly comparable to the coordinate metric. Differentiating the pullback components in $h$ costs at most $C_D R^{-\alpha'}$ by (3) and the Lie derivative formula. At $h=0$ the label vector $\partial_{\bar v}$ is $e_4$, null and orthogonal to the angles, with $\mathbf g(T_o,e_4)=-1/2$.

Consider a path of labels parametrized by $\bar v$ increasing, with angular speed bounded by $a\le1$ in physical coordinates. For $H$ bounded, a slope
$$
             dH/d\bar v=C_D(R^{-\alpha'}+a^2)                       \tag{4}
$$
makes the path strictly future timelike wherever it exists and $H\ge0$, taking $C_D$ sufficiently large. In fact the squared length of its label part is bounded above by $C_D R^{-\alpha'}+C a^2$. The cross term with $h'$ is exactly $-h'$ by (3), the quadratic term $-(h')^2$, and $h'=H'/\chi+O_D(R^{-1+\xi})$. Apply the past continuation property in FreeFall.md §2. If the later point exists then the entire path back to the earlier label exists as long as its prescribed $H$ stays nonnegative. This statement includes endpoints, by compactness of the generating timelike segments in the causal diamond from their compact set of starts to the later point.

In particular for $R-cR^{\alpha'}\le v_1\le v_2\le R+cR^{\alpha'}$, along one fixed transported angle, a lower bound $M(v_2,\omega)\ge B$ gives
$$
           M(v_1,\omega)\ge B-C_D R^{-\alpha'}(v_2-v_1)             \tag{5}
$$
for $B$ in the fixed bounded range. Use heights strictly below $B$ and then take the limit. This controls sudden drops in the past but its error need not be integrable over an infinite interval. We next improve it for the minimum over all angles.

## 3. First contact with a rising barrier

Choose
$$
  \sigma/2<\alpha<\alpha',\quad 200e<\kappa<1/2,\quad
        0<e<10^{-4},\qquad \sigma<\alpha(2-\kappa-50e)              \tag{6}
$$
by first choosing $\alpha$, then a small $\kappa$, then $e$. Fix $B$ in the stated compact range. We show the following comparison with constants uniform for these $B$. Suppose $S$ is large and $\mu(S)\ge B$. For a sufficiently large fixed constant $C_*$ put
$$
    b_S(v)=B-C_* S^{\alpha-\alpha'}-v^{1-\sigma}.
$$
Then for all $v_0\le v\le S$,
$$
                           \mu(v)>b_S(v),                           \tag{7}
$$
where $v_0$ is sufficiently large independently of $S$ and $B$. We take it so large that $b_S(v)\ge B_-/2$. On $S-10S^\alpha\le v\le S$ this holds by (5) and the choice of $C_*$. Here $10$ can be increased by any fixed factor before the choice.

Otherwise let $R$ be the largest failure in $[v_0,S]$. It exists by lower semicontinuity of the minimum in the product of a compact interval with the sphere. Thus $\mu(v)>b_S(v)$ just to the right of $R$ and all the way to $S$. By (5) from above and continuity of $b_S$,
$$
             \mu(R)=b_S(R)=B_0,\qquad M(q_0)=B_0
                           \quad\text{for some }q_0\in S_R.         \tag{8}
$$
The height $B_0$ itself is missing on this line, since a finite geodesic lifespan is an open upper endpoint. At all labels in $|\bar v-R|\le 4R^\alpha$,
$$
              M(q)\ge B_0-C_D R^{-\alpha'}(R-\bar v)_+.            \tag{9}
$$
For $\bar v\ge R$ use that the barrier increases, and on the other side apply (5) to all angles. The argument so far does not infer an upper bound on the heights at other angles from (8).

## 4. A smooth subdomain below the first contact

Divide lengths by $L_0=R^\alpha$, and use a scaled label box with angle origin $q_0$, $\zeta=(\bar v-R)/L_0$, and
$$
           b=B_0/L_0,\qquad m=b^{2-50e},\qquad d=b^\kappa .
$$
Scaled proper time and delay are $h/L_0$ and $H/L_0$. The scaled unit vector and affine field are $L_0T,L_0V$ in metric $L_0^{-2}\mathbf g$ so $\chi$ is unchanged. Work over a label ball of radius two or a fixed smaller radius, with fixed margin at the bottom on the **known** side. We can restrict to the smooth top
$$
 \frac{H_{\rm top}}{L_0}
      = b-m/16-C_D R^{-\alpha'}\,\phi_b(-\zeta),                    \tag{10}
$$
where $\phi_b$ is an upper smooth approximation of the positive part within $b$ with $0\le\phi_b'\le1$, obtained by a nonnegative centered convolution of width $b$. Increase $C_D$ in (10) to dominate (9). This top is strictly inside the open domain of existence, and is at least $b-m/8-C b(-\zeta)_+$ in scaled height, since $R^{-\alpha'}=o(b)$ and $b^2=o(m)$. It is also bounded below by $b/2$ for large $R$. The proper-time top is uniformly Lipschitz in the scaled label coordinates, by the derivative bound for $\chi$.

On the negative side use the smooth observer extension in FreeFall.md §3, with $\nabla T$ of size $O_D(R^{-\alpha'})$ on the strip of scaled width a fixed constant. That construction only uses the trace and smoothness in a neighborhood of $h=0$ on a compact patch and the known exterior bounds. In particular it does not use a common duration to the future beyond (10). In the flow coordinates with depth equal to the proper-time top minus proper time, the observer is the negative time axis. Their uniform metric comparisons follow from (3), the negative extension and the top Lipschitz bound. The scaled observer derivative is $O_D(L_0 R^{-\alpha'})=o(1)$. Apply HalfBox.md with $p=4/e$ on a fixed subbox about this top. This gives the uniform smooth bi-Lipschitz coordinates, metric and observer estimates up to the top in NearTopAction.md. The graph of $C_0$, the affine field and its Hölder bound follow as in FixedWidths.md §2. Concretely, $e_4$ has a scaled covariant derivative bounded on the known side, hence a coordinate $W^{1,p}$ bound there. Morrey on the known side of the original box gives the Hölder bound on the graph. The tangential bound for $\Omega$ gives that for $V$ and the conormal gives the graph estimate. The graph projection has a uniform inverse locally by the timelike axis and the metric comparison on the sheet. A fixed graph disk is obtained by lifting spatial segments as there. These constructions can be restricted to a fixed smaller patch independent of $b$. Finally $L_0V(\zeta)=1/(2\Omega^2)\ge c$ on the graph. Thus (1) and the other hypotheses of NearTopAction.md hold with the stated scaled parameters.

## 5. A path reaching the missing point from the future

Use (2) of NearTopAction.md on $[0,d]$ and express the resulting path in the **original scaled flow coordinates**. Its speeds are bounded by the bi-Lipschitz comparison. Add the constant
$$
                         m/\chi(q_0)
$$
to its scaled proper-time coordinate, preserving the labels at each parameter. This is at first just a path in parameter space. It starts exactly at the missing height of (8). At every parameter at which the shifted point exists, the vertical segment from the old to the shifted point exists. Along it each scaled metric component changes by at most $C_D m L_0 R^{-\alpha'}$ by (3), hence by $o(b^{2-65e})$. The coordinate velocities are unchanged. Consequently the shifted path is strictly timelike and future directed **wherever it exists**, using the margin in (2) there. The orientation follows also from (3), since the pairing of $T$ with the velocity is unchanged.

At the end let $q_d$ be the label and $\bar v_d$ its crossing radius. By (2) there, the scaled label distance from $q_0$ is $O(d)$ and
$$
          c L_0 d\le \bar v_d-R\le C L_0 d .
$$
The scaled shifted height is
$$
      b-m+O(b^{2-25e})+m\,\chi(q_d)/\chi(q_0)
                      = b+O(b^{2-25e})+O(md).                      \tag{11}
$$
Here the scaled Lipschitz bound on $\chi$ suffices. On the other hand,
$$
          \frac{b_S(\bar v_d)-B_0}{L_0}
                          \ge c_\sigma R^{-\sigma}d .
$$
This is much larger than $m$ by (6) and the two-sided comparison $b\asymp R^{-\alpha}$. The endpoint is therefore available by the strict barrier inequality to the right of $R$. All shifted parameters lie at bounded physical height, well inside the fixed upper range used in (3). The past continuation property of FreeFall.md §2 applies to the shifted path, traced from this endpoint. It forces existence at the starting point of the shift as well. This contradicts (8) and proves (7).

Let $S$ tend to infinity on suitable sequences. If $B$ is strictly below the limit superior, (7) gives (2) directly. For equality to a finite positive limit superior, take $B$ increasing to it, with the constants fixed on a slightly larger compact subinterval of $(0,\infty)$. This works also at the original lower endpoint of the range. Thus the limit inferior is at least the limit superior, with the cases zero and infinity included by nonnegativity and arbitrary finite $B$, respectively. If the limit is infinite, $L(q)$ tends uniformly to infinity since $\chi$ is bounded above, so FreeFall.md applies and proves Theorem 1.

## 6. Other timelike starts and sparse nets

Here is the precise change of starting direction needed for Theorem 2. Work on fixed finite lengths, allowing constants to depend on them. Start at $q\in S_R$ with any unit future timelike velocity $U$ of boost $\le K$. If this geodesic exists up to proper time $D$, it lifts from $(0,q)$ into the observer label domain for that duration for $R$ sufficiently large. Its lifted height at the endpoint satisfies
$$
            H\ge c_K D ,
$$
and its label differs from $q$ in physical coordinates by at most $C_K D$. These constants can be fixed independently of $D$.

Indeed on an existing lift the energy $E=-\mathbf g(T,U)$ obeys $|E'|\le C_D R^{-\alpha'} E^2$ by (3). On each fixed interval the boost is thus at most $2K$ for $R$ sufficiently large. The covector $dh$ on a line at $h=0$ is future increasing null with $dh(T)=1$. At bounded positive $h$ it differs from its parallel transport by $O_D(R^{-\alpha'})$, since $Th=1$ gives $\nabla_T dh=-dh\circ\nabla T$. Hence $dh(U)$ stays between two positive constants depending only on $K$, by compactness of the allowed unit velocities in the rest frame. The coordinate speeds have a uniform upper bound depending on $K$ by the metric comparisons. Start the lift by local invertibility and strict positivity of $dh(U)$ at zero. In the bootstrap take the allowed height and coordinate displacement larger than twice the just indicated upper bounds times $1+D$. The lift cannot leave through these edges. At a possible earlier end, parameters have a limit and the image is on a **compact** given geodesic segment. The compact-diamond argument of FreeFall.md §2 for the generating geodesics with bounded labels applies here as well, with that compact segment as final set. Thus the parameter is available, and local invertibility continues the lift. No injectivity on a slab is required.

Suppose now that the samples on $S_R$ have covering radius at most $\epsilon R^{\alpha'/2}$. At each successful sample just obtained we have an available observer endpoint of height $c_K D$ or larger, at radius within $C_K D$ of $R$ and angular position within $C_K D$ in physical coordinates. Fix a desired lower bound $B$ and take $D$ so large that $c_K D\ge 3B$. We may lower the endpoint on its observer line to $H=2B$. Use an earlier cut
$$
                       R'=R-\ell,\qquad \ell=\delta R^{\alpha'}
$$
with $\delta>0$ sufficiently small. From **any** earlier label on $S_{R'}$, transport along $e_4$ to $S_R$ and select a nearby successful sample. The induced chart comparison on disks of radius a fixed multiple of $R$ lets us connect to the actual later endpoint by linear interpolation of angular labels with speed at most
$$
              a\le C(\epsilon R^{\alpha'/2}+C_K D)/\ell .
$$
For large $R$ the denominator is comparable to the actual difference of radii and $a<1$. The angular chart can be centered at the transported earlier label. Short paths in the induced metric stay in this chart by its inverse comparison and the fixed margin. Apply (4) backwards with this speed. The height loss is at most
$$
       C_{B,K,D}\big(\delta+\epsilon^2/\delta
                                +(1+D)^2/\ell\big).
$$
First choose $\delta$ small and then $\epsilon>0$ small, independently of $R$, to make the loss less than $B$ for large $R$. Thus $\mu(R')\ge B$. A sequence as in either test gives this conclusion at arbitrarily large radii for arbitrarily large $B$. Theorem 1 now proves the sufficient assertions.

Conversely if $M_\infty$ is finite, take $B>M_\infty$ positive and choose $D,\delta,\epsilon$ as above. For every sufficiently large $R$ the set of successful starts of boost at most $K$ cannot cover the sphere by disks of radius $\epsilon R^{\alpha'/2}$, since $\mu(R')<B$. A disk of half this radius contains no such successful start. The uniform physical chart comparison gives the asserted lower area bound. This finishes the proof of Theorem 2.

## 7. A converse test using sparse portions of the true dependence boundary

For $q\in S_R$ let $\ell(q)$ be the supremum of affine lengths **beyond** $q$ for which the incoming initial-ball generator from the rim $w=R$ through $q$ continues on that dependence boundary, here using tangent $e_3$ at $q$. This affine normalization differs by a factor bounded above and away from zero from the initial one of A26 by ExteriorDelay.md §2. Define
$$
                   \nu(R)=\inf_{q\in S_R}4\chi(q)\ell(q).
$$
Then under (1),
$$
                         \limsup_{R\to\infty}\nu(R)\le M_\infty .     \tag{12}
$$
More strongly, if $M_\infty<\infty$, for each $\epsilon>0$ on every sufficiently late cut there is a disk of physical radius $c_\epsilon R^{\alpha'/2}$ on which $4\chi(q)\ell(q)\le M_\infty+\epsilon$ everywhere. Consequently under (1) each of the following is equivalent to $M_\infty=\infty$.

* For each fixed affine length, every inward generator on every sufficiently large initial coordinate ball has the continuation on the actual boundary required by A26 with this $C_0$.
* For arbitrarily large fixed affine lengths there are arbitrarily late cuts on which just a net as in Theorem 2 has the required continuation on the actual boundary.

No equivalence with a restriction on arbitrary nonspherical initial domains in the **definition** of A26 is used or claimed.

To prove the assertion, lift a boundary segment of bounded $e_3$ affine length $s_0$ starting at $q$, using (3). At first $dh(e_3)=4$ by the optical normalization and (3). It cannot return to $h=0$ at a later parameter since the ray leaves $C_0$ transversely into its chronological future. For the latter fact prepend a small segment of the outgoing generator ending at $q$ and use the push-up at the corner. As in §6 the energy of the lifted affine velocity is $2+o(1)$ on this fixed interval by the estimate on $|E'|$. All label and proper-time displacements are bounded by a constant times $1+s_0$. Compactness of this given segment and the compact-diamond argument give the lift to its end, using the estimates on whatever prefixes exist. For the function $\tau=h+\bar v/2$ on the lift,
$$
               \tau(s)-R/2=2s+o(1),\qquad h(s)\le4s+o(1)            \tag{13}
$$
uniformly on the interval. The second bound uses that $dh$ differs by $o(1)$ in a parallel rest frame along each observer from a future-increasing null covector of unit time component, as in §6.

Fix any $0<c_0<1$. From an endpoint with parameters $h,\bar v$ go back to $h=0$ at fixed transported angle using $d\bar v/dh=-c_0$. The future tangent with $h$ as parameter has squared norm $-1+c_0+o(1)$ by (3) and the small component change since the crossing. The path exists back to the sheet by §2. The resulting crossing at radius $\bar v+c_0 h$ cannot have that radius larger than $R$. Such a crossing would have an incoming causal predecessor on the initial sphere of larger radius and a timelike continuation to the endpoint. This puts the endpoint in the interior of the complement of the initial ball's future dependence region, contrary to the boundary assumption. Hence
$$
   2s+o(1)=h+(\bar v-R)/2\le (1-c_0/2)h .
$$
First take $R\to\infty$ for a fixed $c_0$, then $c_0\uparrow1$. Together with (13) this gives, uniformly for bounded boundary segments,
$$
            h(s)=4s+o(1),\quad \bar v(s)=R-4s+o(1),\quad
                   H(s)=4\chi(q)s+o(1) .                           \tag{14}
$$
The last relation uses the tangential Lipschitz bound for $\chi$ and the bounded physical label change.

Suppose $M_\infty$ finite. At each $q$ with $4\chi(q)\ell(q)> M_\infty+\epsilon$ select the bounded segment of length $(M_\infty+3\epsilon/4)/(4\chi(q))$. By (14) each such sample gives an available observer endpoint of height at least $M_\infty+2\epsilon/3$ at bounded label distance. If these samples covered $S_R$ by disks of radius $\epsilon_1 R^{\alpha'/2}$ for arbitrarily large $R$, the interpolation in §6 would give $\mu(R')\ge M_\infty+\epsilon/3$ by choosing the loss less than $\epsilon/3$. Take $\delta$ small, then $\epsilon_1$ small, then $R$ large. This contradicts the limit. The disk conclusion follows by taking half the covering radius, proving (12) and the equivalences by Theorem 1. The timelike and null bad disks can also be chosen **the same**, by applying the argument to the union of the good samples, using the common height $M_\infty+2\epsilon/3$ and the larger of the two fixed label displacement bounds.

## 8. Scope of the hypotheses

The signed bound on existing segments is a specific hypothesis. In particular we have neither proved its residuality nor ruled out a finite limit by the vacuum equations alone. It is important here that it is imposed on all original probes at late radii, including those whose lifetimes shrink, while survival is tested sparsely. The true-boundary condition in §7 cannot simply be dropped in (14). Existence as a null geodesic by itself does not rule out the timelike arrival used in the proof.
