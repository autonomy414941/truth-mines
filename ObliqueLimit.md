# Sharp affine lengths for nonspherical domains at infinity

**Paper theorem for audit.** Under the signed electric hypothesis of DurationProfiles.md, the angular profile of actual timelike lifetimes gives an exact shape-dependent answer for the incoming boundaries in ObliqueExterior.md. We also prove an upper test independent of the shapes of the domains. It applies on any portion of a crossing cut that is a uniformly Lipschitz graph at its own scale. This includes families of domains whose curvatures admit no uniform bound.

## 1. Results

Use the smooth four-dimensional vacuum setting and notation of ObliqueExterior.md §1, including $C_0$, $\Theta$, the initial normalization and (1) of that note. For the observers
$$
        F_o(h,q)=\exp_q(h T_o(q)),\qquad 0\le h<L(q),\quad q\in C_0 ,
$$
assume for some $1/2<\beta\le1$ and every fixed $D$ that at all sufficiently late $q$
$$
        \left|\int_0^h\mathcal R_q(t)\,dt\right|
                  \le K_D v(q)^{-\beta}\qquad (h\le D,\ h<L(q)).    \tag{1}
$$
Here $\mathcal R_q$ is the electric tidal matrix in a parallel rest frame and $L$ is the actual maximal future proper time. Write $D_*:S^2\to(0,\infty]$ for the lower semicontinuous directional limit of $L$ of DurationProfiles.md Theorem 1. We take the exterior loss $\xi$ sufficiently small as there. In particular choose $1/2<\alpha<\alpha'<\beta$ with the restrictions of that paper, $\xi<1-\alpha'$ and $\xi<1-\alpha$.

**Theorem 1.** Fix $H$ as in ObliqueExterior.md and let $a_R(n)$ be the supremum of affine lengths **after crossing** for which the normal from $R x(n)$ stays on the future dependence boundary of $B_R$. Then
$$
        a_R\ \xrightarrow{\ \Gamma\ }\
         \frac{D_*}{P_H}=\tfrac12(1+|D\log H|^2)D_* .                \tag{2}
$$
In particular
$$
    \lim_{R\to\infty}\inf_n a_R(n)
                       =\min_n \tfrac12(1+|D\log H(n)|^2)D_*(n).     \tag{3}
$$
The same formula holds if both functions in (2) are multiplied by any fixed positive continuous function. The convergence means the lower bound along every converging sequence of labels, with recovery sequences for every direction along all sufficiently large real $R$. It need not be pointwise convergence on a fixed label.

**Theorem 2.** Let $U\subset S^2$ be open. Consider any family of graphs on $C_0$ of the form
$$
       v=G_R(\Theta),\qquad cR\le G_R\le C R,\qquad
                 \operatorname{Lip}G_R\le C R\quad\text{on }U.     \tag{4}
$$
Let $\theta\in U$ with $D_*(\theta)=d<\infty$. For each $\epsilon>0$ and $0<c_0<1<C_0'$ there is a constant $\kappa>0$ such that on each sufficiently late graph there is an angular disk of radius $\kappa R^{\alpha'/2-1}$ with center tending to $\theta$ on which the following holds. At every point $q$ in it every future null velocity $K$ with
$$
      c_0\le-\mathbf g(T_o,K)\le C_0',\qquad
                        p(q,K)=-2\mathbf g(e_4,K)\ge c_0
$$
has **achronal** affine duration $a(q,K)$ from $q$ satisfying
$$
                           p(q,K)a(q,K)\le d+\epsilon.             \tag{5}
$$
The bound applies to every true generator with such a crossing, regardless of its initial surface. The disks can also be taken to have $L(q)\le d+\epsilon$. Constants are uniform for graphs with the same bounds on a fixed neighborhood. Subfamilies on any unbounded set of radii are allowed. Here a duration ends at nonexistence or at loss of achronality, whichever occurs first.

## 2. Lower bound for a tilted rim

Use the positive observer chart with $\bar v=v(q)$ and $\tau=h+\bar v/2$. All fixed smooth targets $b(\Theta)$ with $0<b<D_*$ have several strictly larger smooth targets still below $D_*$. On these regions use the embedding, past lifting and packet estimates of DurationProfiles.md §5 and AffineLimit.md §2. In particular
$$
  T=\partial_h,\quad -T^\flat=d\tau,\qquad
             |\nabla T|_{G_T}\le C R^{-\alpha'}
$$
on fixed physical packets with $\bar v\asymp R$. Use also their negative extension near the crossings. For each packet there is a single adapted orthonormal frame with covariant derivative
$$
      O(s^{-1+e}+s^{-1}\log(2+s M)),\quad
       s=R^\alpha,\qquad M=\exp(C R^{1-\alpha}),                   \tag{6}
$$
and $|\mathbf R|_{G_T}\le M$. Here $e$ can be taken sufficiently small. Enlarging the packet by any fixed size before taking $R$ large is allowed. In particular $M$ can absorb the coefficient in ObliqueExterior.md (4) by $\xi<1-\alpha$.

At $q_R(n)$ reset affine parameter $l$ to zero, retain the affine velocity $K$, put $a_1=-\mathbf g(T,K)$ and use the normalized tangent $k=K/a_1=\partial_t$ with $t=0$ at this crossing. On the positive side $t=\tau-\bar v(q_R(n))/2$ along that ray. On bounded intervals in a larger target, uniformly,
$$
      a_1=1+o(1),\qquad dh/dl=P_H(n)+o(1),\qquad
                           dh/dt=P_H(n)+o(1).                      \tag{7}
$$
The energy estimate follows from the derivative bound and ObliqueExterior.md (2). To check the second estimate use the coordinates of AffineLimit.md (6), with physical angles transported along $e_4$. At $h=0$, $\partial_{\bar v}=e_4$, and on bounded intervals $dh=-2\mathbf g(\partial_{\bar v},\cdot)+O(R^{-\alpha'})$. In the frame of (6) the velocity components vary by $o(1)$. The components of $\partial_{\bar v}$ change by $o(1)$ from the initial ones, first along $C_0$ by the exterior derivative bound and then on the observer lines by commuting with $T$. This proves (7). Coordinate speeds are bounded, so the estimates use only fixed packets by first exit. The lower bound of $P_H$ is positive.

Consequently all rays exist individually through
$$
              0\le t\le B(n),\qquad B(n)=b(n)/P_H(n),               \tag{8}
$$
with a fixed margin by smooth continuation in a larger available profile. Here one uses $\Theta(q_R(n))=n+o(1)$ and variation $o(1)$ in the marked direction over a bounded interval. We can use any other fixed smooth positive target below $D_*$ in the same argument.

### 2.1. No loss of immersion

We detail the inputs to the variable-interval proof of AffineLimit.md §4. It is important that the initial time in this calculation can be assigned separately on the different rays. On the initial cut the two null normals are now $K,e_4$, with their pairing bounded away from zero. Unit-disk metric comparison holds in physical coordinates from $R^2\sigma$ by ObliqueExterior.md. The bounds on both derivatives in (3) there and on $|C_K|$ through any fixed negative interval are $O(1/s)$. On the cut the affine trace satisfies the oscillation estimates
$$
     \operatorname{osc}_{B_r}\operatorname{tr} C_K
        \le C \min(s^{-1},M r^{1/2})\qquad(0<r\le1)
$$
by that note. In particular a uniform small multiple of $r^{1/2}$ is unnecessary. The initial value of $a_1$ has variation $O(R^{-\alpha'}r)$ by the same derivative bounds and is bounded above and below. These are exactly the initial inputs used in the trace calculation of TangentialShear.md §5. The value $2$ on round cuts in AffineLimit.md can be replaced by these variable initial values.

For specificity bootstrap immersion and screen bound $|C_k|\le B_*=s^{-k_0}$ through $-D B(n)\le t\le\zeta B(n)$ for $0\le\zeta\le1$ with $D\inf B\ge8$ and $0<k_0<\min(1/2,1-(1-\alpha)/\alpha)$. The negative part is on the known side, and the frame bound in (6) is $o(B_*)$. The variation fields at equal $t$ from unit labels are bounded with covariant time derivative $O(B_*)$ by commuting with $k$ and differentiating its normalization. Their screen metric changes by relative $O(B_*)$. The coframe construction of TangentialShear.md §4 uses just that a cut tangent is perpendicular to both $K$ and $e_4$ at $t=0$, and the preceding estimates for the normals. In particular the time tilt $q_A$ in (8) of that note can be nonzero and uniformly bounded. Its variation on the initial unit packet is $O(B_*)$ by the same estimates. There is no requirement that the initial values of $\tau$ agree. Coordinates from the radial primitives on this disk change physical label distances by bounded factors.

With center $n_c$, use $\widehat t=t B(n_c)/B(n)$ as in AffineLimit.md §4. On a fixed packet the time change has differential equal to the identity plus $O(R^{-1})$ by smoothness of $B$ and the physical label comparison. For the spatial weak fluxes of the time equation there is no new term involving $C_k$, since $k$ still has no spatial components. The coefficient multiplying $a_1|C_k|^2$ in the affine trace transport equation is $B(n)/B(n_c)$ and varies by $O(r/R)$ on radius $r$. The other variations of $a_1$ are bounded by $C\min(s^{-1},M^2 r)$ by commuting parallel transport and integrating the observer bound, just as there. Thus the oscillation estimates (9) of that section hold with $M$ as in (6). The sum of their error minima on geometric radii is bounded by $C s^{-1}(1+\log(s M))=o(B_*)$. The angular bump means on every fixed small radius are $O_r(s^{-1}+B_*^2)$ by the time equation as in TangentialShear.md §6. Telescoping the same estimates improves to $|C_k|\le B_*/2$. These arguments use the full interval after time change, including the fixed negative strip for the reflection calculation. Cut metric comparison prevents first loss of immersion, so continuation in $\zeta$ proves the assertion.


### 2.2. Competing arrivals at unequal times

Prove the boundary property through (8), applying the preceding argument also with a slightly larger target $b_1$. Suppose there is a competing normal meeting at a last boundary point on the positive side within (8). The competitor already crossed $C_0$ at its own $q_R(n')$ by ObliqueExterior.md and past saturation. The full lift of DurationProfiles.md §5 gives a lift from its crossing to the same endpoint in a larger available profile. Indeed take the normalized height $h/\widetilde b(\Theta)$ of that proof with a smooth height $\widetilde b$ strictly above $b$ and still below $D_*$. Take further margins so the lift itself is in the frame region of (6).

The two normalized time increments need not be equal. Nevertheless the competitor has bounded increment. Otherwise apply (7) along its first fixed time $J$ with $J\min P_H/2$ larger than the maximum height of the whole lifting profile. It would have left that profile, which is impossible. This uses only fixed-size packets about its own start until the proposed time $J$. Thus the two crossing points are a bounded physical label distance apart, by the uniform speed bounds on the lifts and continuation in charts on a sufficiently large fixed disk about the endpoint. The inverse comparison for the crossing graph gives $R\,\operatorname{dist}(n,n')=O(1)$. In detail their $\Theta$ values are $O(1/R)$ apart by (5) of ObliqueExterior.md, and that note's proof of the angular diffeomorphism gives a bounded inverse differential in unit spheres. Since the common final height is at most $b(n)+o(1)$, both rays lie in the immersed family for $b_1$ by (7), with a fixed margin. This holds for reaching that height over every fixed physical label disk about $n$ as well.

Use the map at the common **height** $h$ from the initial labels to the final physical angular labels $y$ transported by $e_4$, dropping $\bar v$. The map and the inverse of its differential have uniformly bounded differential norms on every such fixed disk, with constants independent of the chosen fixed radius for large enough $R$. In fact passing from fixed $t$ to fixed $h$ adjusts a variation $Y$ by a bounded multiple of $k$ by (7), preserving $\mathbf g(Y,Y)$ and $\mathbf g(Y,k)=0$. In the plane $dh=0$ the dropped direction is $\partial_{\bar v}$, whose pairing with $k$ is $-P_H(n)/2+o(1)$ by (7). Thus the remaining component is bounded by a constant times the projected ones. Metric comparison and the uniformly positive screen metric give the desired inverse bound. The constants here use the uniform initial and time comparisons, independent of the fixed disk size.

To see injectivity for the two labels, join them in the initial physical label coordinates by a segment of bounded length. Its projected image stays within a fixed radius of its start by the differential bound. Lift radial segments over a ball of twice that radius to an inverse branch centered at the first label, choosing the original initial disk larger than the inverse bound times this diameter. The lifts exist by the inverse bound and are smooth by local invertibility. The initial segment agrees with the inverse branch on its projected path by uniqueness of lifts. Equal final projections therefore force equal initial labels. This excludes the competing arrival, and the compact-slab last-point argument of ObliqueExterior.md finishes the boundary proof. Since $dl/dt=1+o(1)$ on the bounded range we have $a_R(n)\ge b(n)/P_H(n)-o(1)$. Taking smooth targets arbitrarily close to the value of $D_*$ at any single direction from below proves the lower half of (2).

## 3. The profile on varying graphs

We first prove that directional recovery for $L$ holds on every family (4). The lower bound follows directly from DurationProfiles.md Theorem 1. Extend the graphs to the full sphere preserving the two radius bounds and a uniform Lipschitz constant after division by $R$, by Lipschitz extension and clipping. Local use on a smaller open disk suffices if the hypotheses are only local.

For a positive smooth $f$ on the sphere, write $Z(q)=f(\Theta(q))L(q)$. We claim
$$
       \lim_{R\to\infty}\min_{\bar v=G_R(\Theta)} Z
                               =\min_{S^2} fD_* .                   \tag{9}
$$
If the upper bound failed at a finite minimum, choose $B,\delta>0$ such that the graph has $Z\ge B+2\delta$ on a sequence, while $\min fD_*<B$. We claim throughout the region
$$
             v_0\le\bar v\le G_R(\Theta),\qquad
                         Z>B-\bar v^{1-\sigma_0}                  \tag{10}
$$
for a sufficiently large fixed $v_0$ independent of that sequence. Here $\sigma_0>1$ satisfies (8) of DurationProfiles.md with its $\alpha$ and auxiliary exponents. Denote the right side of (10) by $b_0(\bar v)$.

Suppose there is a last failure at $\bar v=r$ and some label $q_0$, by compactness and lower semicontinuity. The edge cannot be near this label on scale $r^\alpha$. More precisely for every fixed $A_0$ the entire box of radius $A_0 r^\alpha$ in physical transported angular and $\bar v$ coordinates about $q_0$ lies below the graph, increasing $v_0$ as needed. To see this, if $r<cR/2$ use the lower graph bound. Otherwise $r\asymp R$. Along $e_4$ near $r$ the function $\bar v-G_R(\Theta)$ has derivative $1+O(R^{-\nu})$ almost everywhere by ObliqueExterior.md (5). If the vertical gap at $q_0$ were $O(r^\alpha)$, this generator would hit the graph within $O(r^\alpha)$. The slope estimate (7) of DurationProfiles.md, applied on this one generator to $U=f(\Theta)h$, would give $Z(q_0)\ge B+2\delta-O(r^{\alpha-\alpha'})$, impossible. The same estimate is valid for single generators by its path proof. Angular differences on the whole box change $G_R$ by $O_{A_0}(r^\alpha)$ by (4) and the angular comparisons along $e_4$. This proves the asserted clearance.

The last failure therefore has $Z(q_0)=b_0(r)$ by the single-generator estimate from the right. All labels on the portion of this box at $\bar v\ge r$ have $Z\ge b_0(\bar v)$, again taking the right limit estimate at equality. On the other side in the box $Z\ge b_0(r)-C r^{-\alpha'}(r-\bar v)$ by the same estimate. These are precisely the local inputs of (9) in DurationProfiles.md, with the weight $f(\Theta)/\chi$ there and with barrier $b_0$. Its §§3–3.1 now contradict the missing height at $q_0$. Indeed that argument uses only this fixed scaled box, the positive lower and upper bounds for $b_0(r)$ and the increase $b_0'(v)=(\sigma_0-1)v^{-\sigma_0}$. The artificially lowered smooth top in its (10) is built from the smooth weight and the center value alone, so no derivative of the Lipschitz edge is taken there. This proves (10).

Applying (10) on round sections at $\bar v=cR/2$ contradicts convergence of the weighted minima there. Thus (9) holds. As in DurationProfiles.md §4 the weighted minima determine the Hausdorff limit of the compact hypographs of the reciprocals. In particular at every $\theta$ with $D_*(\theta)=d<\infty$, on these graphs there are points with $\Theta\to\theta$ and $L\to d$. Extending the graphs outside a neighborhood cannot affect this conclusion inside.


## 4. Achronal segments on the open observer domain

We need an upper test for an arbitrary null direction. Near the possible end of a probe we may lack the frame (6). We show that **achronality** still gives the correct integrated crossing rate. Fix $J<\infty$, use the velocities of Theorem 2, and suppose the null segment exists and is achronal for $0\le l\le l_1\le J$. It lifts from $(0,q)$ to the open observer domain with
$$
       h(l_1)=p(q,K)l_1+o(1),\qquad
                      |\bar v(l_1)-v(q)|+|y(l_1)|=O(1) .           \tag{11}
$$
Here $y$ is a centered transported physical angular coordinate and initial labels tend to infinity.

For the lift, use the bounds of FreeFall.md §2 on all existing prefixes. The energy against $T$ stays $a_0+o(1)$, $a_0=-\mathbf g(T_o,K)$ initially, by its differential inequality. Thus the height and all local label displacements stay bounded, choosing a sufficiently large fixed range first, by the uniform comparisons there. The initial transverse sign and the shortcut at an outgoing corner prevent any return to height zero. Failure by a missing parameter is excluded by compactness of the causal diamond from a compact set of observer starts to the actual endpoint, just as in AffineLimit.md §6. A compact set here is needed only for each individual lifted path. This reasoning does not assert injectivity on all existing parameters.

Use normal angular coordinates on the unit sphere of $\Theta$ at $v(q)$ scaled by $v(q)/2$, and transport them along $e_4$ on the crossing sheet. In these coordinates let
$$
                    \tau=h+\bar v/2,\qquad z=(\bar v/2,y).
$$
On every fixed physical box about the initial point, **wherever parameters exist**, the pullback metric is
$$
                    -d\tau^2+|dz|^2+o(1)
$$
in uniform component norm. This follows at height zero from (10) of ObliqueExterior.md and the outgoing form bound there over bounded $\bar v$ intervals. The $h$ variation is $o(1)$ by the derivative of $T$ on existing prefixes. Also $d\tau=-T^\flat$ exactly. The lifted curve parametrized by $\tau$ therefore has $|dz/d\tau|=1+o(1)$.

Its endpoint displacement has magnitude $\Delta\tau+o(1)$. Otherwise a subsequence of straight chords would be uniformly timelike in the flat metric and hence timelike wherever defined, since $\Delta\tau$ is bounded. The straight chord in $(\tau,z)$ has nonnegative interpolated $h$. Starting at the final point, past continuation in the open parameter domain of FreeFall.md §2 makes the entire chord available. Its image would be a timelike shortcut. This proves the displacement assertion. If $\Delta\tau$ stays bounded below, the integral of $|dz/d\tau-\Delta z/\Delta\tau|^2$ tends to zero by expanding the square. On an initial subinterval of fixed positive length we have $dh/dl=p(q,K)+o(1)$ by the frame argument of (7), now for this arbitrary velocity. There is a common positive target strictly below $D_*$, and all the velocities are bounded, so the subinterval can be chosen uniformly on such a subsequence. Since $h=\tau-z_1$ and $d\tau/dl=a_0+o(1)$, comparison of this initial average with the full average gives (11). For $\Delta\tau\to0$ it is automatic. This proves uniformity by subsequences. We used no parallel comparison of velocities near the missing edge.

## 5. Recovery disks and completion

Fix $\theta,d,\epsilon$ in Theorem 2. Apply §3 to the graphs shifted down to $v=G_R(\Theta)-\eta R^{\alpha'}$ for small fixed $\eta>0$. There are points $q'$ on these graphs with $\Theta(q')\to\theta$, $L(q')\to d$. Follow $e_4$ from $q'$ to the original graph. This takes an increment $(1+o(1))\eta R^{\alpha'}$ by the derivative estimate for the graph gap in §3, and changes the marking by $o(1)$. Take the asserted disk about the resulting marking. Every point of the disk on the original graph is at physical distance $O(\kappa R^{\alpha'/2})$ from the center in transported coordinates, by (4) and (5) of ObliqueExterior.md and uniform coordinate comparison on this range.

A violation of (5) would give an achronal segment of length $(d+\epsilon/2)/p(q,K)$ there. By (11) its lifted endpoint has height $\ge d+\epsilon/3$ at bounded physical displacement from the point on the graph. A violation of the observer conclusion gives such an endpoint directly. The displacement in $\bar v$ from $q'$ to this endpoint is between $\eta R^{\alpha'}/2$ and $2\eta R^{\alpha'}$ for large $R$, and the angular displacement is at most $C(\kappa R^{\alpha'/2}+1)$ in the transported physical coordinates. Interpolate linearly in angular labels with $\bar v$ as parameter from $q'$ to the endpoint, with $h$ prescribed from the endpoint backwards and slope
$$
       \frac{dh}{d\bar v}=C'\left(R^{-\alpha'}+
                  \left(\frac{\kappa R^{\alpha'/2}+1}
                                    {\eta R^{\alpha'}}\right)^2\right) .
$$
The path is future timelike wherever defined, by the pullback comparison at height zero and $O(R^{-\alpha'})$ change in the metric on all these bounded prefixes, exactly as in AffineLimit.md §6. Its loss of height back to $q'$ is at most $C''(\eta+\kappa^2/\eta)+o(1)$. Choose $\eta$ small, then $\kappa$ small so this is less than $\epsilon/6$. Past continuation forces an available height at $q'$ exceeding $d+\epsilon/6$, a contradiction. This proves Theorem 2.

Apply the result to the crossing graphs of ObliqueExterior.md. Their incidence is $P_H(n)+o(1)$ and their energy $1+o(1)$, with $\Theta=n+o(1)$. Every segment that remains on the frontier is achronal. Thus for each finite profile value we have recovery for (2) by taking $\epsilon\downarrow0$ diagonally. Infinite values require just the lower bound. Compactness and recovery at a minimum give (3) and the weighted versions. For constant $H$ this reduces to the factor $1/2$ at the round rim in AffineLimit.md.

These are statements about actual domains of dependence, under (1). In particular the graph comparison does not assert that all future null geodesics from a recovery disk terminate in finite affine parameter.
