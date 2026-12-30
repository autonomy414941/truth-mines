# Curvature growth inside a past from accumulated metric variation

**Research proof for audit, 30 December 2026.** We work with the variation of the compact-trace continuation theorem [VacuumPastContinuation, PR 1826](https://github.com/autonomy414941/truth-mines/blob/54674b1b4/TruthMines/Results/VacuumPastContinuation/README.md). We derive an exponential bound for every fixed curvature derivative in terms of this accumulated variation **up to the time being estimated**. A first derivative estimate uses spatial integration by parts on small balls completely inside the past. The balls can be chosen even at points arbitrarily close to an irregular edge. The estimates take no norm of the geometry of that edge. We then use the bound to prove a [positive logarithmic lower threshold](past-log-threshold.md) for every missing end in the setting of that theorem.

## 1. Result and conventions

Let a smooth four-dimensional vacuum spacetime have the global splitting of PR 1826
$$
       g=-n^2dt^2+h_{ij}dx^i dx^j,\quad
       n>0,\quad h>0,\quad t<0,\quad x\in\mathbb R^3,
       \qquad \Sigma=\{t=-1\}
$$
with $t$ increasing toward the future and $\Sigma$ spacelike Cauchy. Write $s=-t$, $N=n^{-1}\partial_t$, $G=g+2N^\flat\otimes N^\flat$, and for $q=(-s,x)$ set
$$
    a(s,x)=\sup_{W,V\ne0}
        \frac{n\,|(\partial_Wg)(V,V)|}{|W|_G\,|V|_G^2}.
$$
$\partial$ is the flat coordinate derivative. For a set $D$ saturated by causal predecessors with initial trace contained in a fixed compact $K$ let
$$
   A(s)=\sup_{(-s,x)\in D}a(s,x),\qquad
   F(s)=\int_s^1 A(u)\,du,\qquad 0<s\le1 ,                         \tag{1}
$$
with zero supremum for an empty slice. All its labels in this range lie in $K$, by following vertical timelike lines backwards. The supremum is locally bounded on positive compact intervals and measurable. For example each strict superlevel, away from the right endpoint, contains a right interval from each of its points by vertical persistence. It differs from its interior by at most countably many endpoints.

**Theorem 1.** For each integer $j\ge0$ there is a universal $C_j<\infty$ such that on $D$ above $\Sigma$
$$
     U_j(s):=\sup_{(-s,x)\in D}|\nabla^j\mathrm{Rm}|_G(s,x)
                            \le C_{*,j}\exp(C_j F(s)).              \tag{2}
$$
The prefactor can depend on the splitting, compact initial region and regular bounds on the initial half of the slab. In particular it does not depend on the regularity of the edge, on any later cutoff, or on $D$ once the initial compact region has been fixed. The theorem assumes no smallness of $F$ and no uniform bound on the lapse, spatial metric or their inverses at the end.

We write $C$ for universal constants and $C_*$ for constants with the indicated geometry dependence. Constants can increase. In particular in expressions $C_*\exp(CF)$ a new constant multiplying $F$ will **never** depend on the initial geometry. This distinction matters when a coefficient is used in a Grönwall inequality.

It suffices to prove the estimate on the strict past $P$ of any one event $y\in D$ at time $-b$ above $\Sigma$, using $A$ and $F$ for the larger $D$. Do the estimates on $b<s\le1$, uniformly in $y,b$, and take the limit to $y$ on its vertical line. The same proof works on an open past $P\subset D$ where each point in the slab can be continued causally in $P$ to each later level $s'>b$. We use the shorthand $P_s=\{x:(-s,x)\in P\}$. All estimates on open sections apply to their closures by smoothness on compact strips.

## 2. Elementary comparisons and curvature energies

In $P$, for any nonzero coordinate spatial vector $v$ and any direction $W$,
$$
 |\partial_W\log h(v,v)|\le A|W|_G/n,\qquad
 |\partial_W\log n|\le A|W|_G/(2n).                                \tag{3}
$$
Along vertical lines, integration from the initial slice gives the uniform bounds
$$
 C_*^{-1}e^{-F} I\le h\le C_* e^F I,\qquad
 C_*^{-1}e^{-F/2}\le n\le C_*e^{F/2}.                              \tag{4}
$$
Constant linear coordinate changes preserve the test when the flat derivative is transformed too. Polarization, the Christoffel formula and the formula for $N$ yield
$$
       |\nabla-\partial|_G+|\nabla N|_G\le C A/n.                   \tag{5}
$$
These are pointwise tensor bounds. In particular $|\nabla^h n|_h\le A/2$. The same comparisons apply along any causal arc parametrized by $t$ or $s$, using $|W|_G\le\sqrt2 n$ in (3).

Set $Z_j=|\nabla^j\mathrm{Rm}|_G$ and $w_j(s)=\|Z_j\|_{L^2(P_s,d\mu_h)}$. We use the standard vacuum energy estimates
$$
 \begin{split}
    -w_0'&\le C A w_0,\\
    -w_j'&\le C_j A w_j+
       C_j\sum_{i+k=j-1}\|n Z_i Z_k\|_{L^2(P_s,d\mu_h)}
                                                   \qquad (j\ge1). \tag{6}
 \end{split}
$$
For a derivation, regard curvature as a two-form in a pair of slots, with all remaining indices spectator slots. Commuting $j$ covariant derivatives with its curl and divergence gives sources bounded by $C_j\sum_{i+k=j-1}Z_iZ_k$ from Ricci commutation and the two vacuum Bianchi equations. In the Maxwell current use the multiplier $N$ and pair the spectator indices with the inverse positive metric of $G$. In an adapted orthonormal frame this is a sum of future causal currents. With fixed normalization the flux on the slices is $Z_j^2$. The derivatives of the multiplier and the spectator pairings contribute at most $C_j|\nabla N|_G Z_j^2$. Integrate with spacetime volume $n\,ds\,d\mu_h$ and use (5). All lateral flux is nonnegative going out of the past. This proves (6) by Cauchy–Schwarz, regularizing the square root at zero. The algebra is also provided in [RankedBianchi and RankedCurvCurrent](https://github.com/autonomy414941/truth-mines/tree/54674b1b4/TruthMines/Results/VacuumShrinkingEndContinuation).

The divergence argument may be used directly on a compact subslab. The lateral boundary of an open past is an achronal Lipschitz graph locally, with future-causal nonnegative outward flux convention. In the strict event past its points before the event are on generators. The continuation property gives the same assertion for the other pasts used here by taking limits in compact slabs. Thus the side is null almost everywhere. Its intersection with any fixed slice has zero spatial volume, for instance by the solid cone from a short later generator point. Slice integrals are locally absolutely continuous, by applying coarea on the Lipschitz graph. The spatial gradient of its time graph function has a positive lower bound almost everywhere on a compact patch by nullness. Equivalently one may integrate (6) on almost all slabs and then use continuity. We will only use the integrated form, including the corresponding form with an integrating factor. In particular
$$
                 w_0(s)\le B(s)=B_0\exp(c_0 F(s)),                 \tag{7}
$$
where $c_0$ is universal and $B_0\ge1$ depends only on the initial bounds.

## 3. A good-time estimate with a universal constant

Let $\lambda>0$ be a spatial length, $n_*(s)=C_*^{-1}e^{-F(s)/2}$ the lower bound in (4), and $\Delta=\lambda/n_*(s)$. Call $s$ good at this length if
$$
    s-b>\Delta,\qquad A(s)\Delta\le\kappa,\qquad
             \int_{s-\Delta}^s A(u)\,du\le\kappa ,                 \tag{8}
$$
where $\kappa>0$ is an absolute sufficiently small number. We prove
$$
       \|n Z_0^2\|_{L^2(P_s,d\mu_h)}
                   \le C A(s)\big(w_1(s)+\lambda^{-1}w_0(s)\big).
                                                                    \tag{9}
$$
In particular, no factor measuring the possibly very large global distortion occurs before $A(s)$ here.

### Interior balls and their averages

Give $P_s$ the intrinsic path distance of $h$, infinite across components. At any $x\in P_s$ use **constant linear spatial coordinates** making $h_s(x)=I$, and set $n_x=n(s,x)$. On the intrinsic ball of radius $100\lambda$ about $x$, $n/n_x$ and the eigenvalues of $h$ in these coordinates lie between $1/2$ and $2$. Indeed (3) integrated on paths gives this directly from (8) and the lower bound on the lapse, decreasing $\kappa$ universally. Therefore the intrinsic ball of each radius $r\le 80\lambda$ has volume at most $C r^3$, by comparison to coordinate balls using paths of length arbitrarily close to the distance.

For a lower bound, continue $x$ causally in $P$ through coordinate time $\lambda/n_x$ to the future. Denote by $c(u)$ its spatial label when the time has advanced by $u/n_x$, $0\le u\le\lambda$. Along this curve $h,n$ are comparable to the values at $x$ with ratios as close to one as desired, by (3) and (8). In particular $|c'(u)|\le2$ almost everywhere. At the **original time** $-s$ we have
$$
       c(u)+u v\in P_s\quad (|v|\le1/4,\ 0\le u\le\lambda).         \tag{10}
$$
From the point of the curve with label $c(u)$ follow the straight path backwards over the same time interval with spatial displacement $uv$. Its spatial velocity has coordinate norm at most $n_x/4$. As long as it is causal it remains in $P$, by the past property, and (3) along the two paths keeps it strictly timelike. At a first limiting point the path so far is causal and thus the point is still in $P$. The strict margin gives the result by continuation. The same argument gives metric and lapse comparison at each landing point.

At fixed $v$ the landing points (10) form an absolutely continuous path on the original slice from $x$ of $h$-speed at most $4$. Thus the balls at $u$ are inside the intrinsic ball of radius $5u$ at $x$ and have volume at least $c u^3$. This yields a volume lower bound $c' r^3$ for intrinsic balls $0<r\le5\lambda$, by taking $u=r/5$.

Let $\mathcal M$ be the centered maximal operator of averages on intrinsic balls of radii at most $5\lambda$. It has a universal $L^2(d\mu_h)$ bound. Indeed a selected disjoint subcollection of the balls with average greater than a given level covers their centers after fivefold dilation, using the metric covering lemma on each component. The bounds just proved give a universal increase in volume under these dilations. This proves weak type $(1,1)$, and the strong estimate follows by interpolation with $L^\infty$. One can take rational radii with the same estimates by convergence from below. Completeness of $P_s$ with the intrinsic distance is unnecessary.

### Spatial divergence plus one curvature derivative

In the constant coordinates normalized at $x$, use the components
$$
     Z=(R_{ijkl},R_{Nijk})_{1\le i,j,k,l\le3}
$$
on that ball. The fixed array norm of $Z$ is equivalent to $Z_0$, with universal constants, since $\operatorname{Ric}=0$ recovers the components with two normal indices by spatial contraction. Write $q=A(s)/n_x$. On the ball the Gauss and Codazzi identities give, component by component,
$$
       Z=\sum_i\partial_i U_i+V,\qquad
       |U_i|\le Cq,\quad |V|\le Cq^2,\qquad
       |\partial_x Z|\le C(Z_1+qZ_0).                              \tag{11}
$$
In fact $R_{ijkl}$ is the intrinsic Riemann tensor plus terms quadratic in the second form. For the intrinsic part use the first-kind Christoffel symbols in the derivative terms, leaving products of first derivatives times $h^{-1}$. The Codazzi derivative terms are ordinary spatial derivatives of the second form, with corrections containing one connection coefficient. All are controlled by (3) and (5). The last inequality in (11) follows by taking the covariant derivative and allowing the variation of $N$ and the coordinate fields. No derivative of the normal acceleration is used.

Let $\psi$ be a fixed nonnegative smooth bump of integral one supported in $|v|<1/4$. At the original time integrate $Z(c(r)+rv)$ against $\psi(v)\,dv$. Integration by parts **in $v$** using (11) bounds this average in norm by $C(q/r+q^2)$ for $0<r\le\lambda$. Alternatively differentiate the average in $r$. Its derivative is bounded almost everywhere by
$$
                    C\big(\mathcal M Z_1(x)+q\mathcal M Z_0(x)\big),
$$
by the speed and volume comparisons in (10). The average at zero is $Z(x)$. Hence with $D_x=\mathcal M Z_1(x)+q\mathcal M Z_0(x)$,
$$
                     Z_0(x)\le C(r D_x+q/r).                       \tag{12}
$$
Here $q\lambda\le\kappa$. If $q=0$ take $r\downarrow0$. If $D_x\ge q/\lambda^2>0$, take $r=\sqrt{q/D_x}$. Otherwise take $r=\lambda$, obtaining $Z_0(x)\le Cq/\lambda$, and multiply by $Z_0(x)$ itself. The two bounds together give
$$
        n_x Z_0(x)^2\le C A(s)
             \big(\mathcal M Z_1(x)+\lambda^{-1}\mathcal M Z_0(x)\big).
$$
We used $Z_0(x)\le\mathcal M Z_0(x)$ by continuity. The $L^2$ bound for $\mathcal M$ proves (9). No boundary integration over a spatial cut has occurred.

## 4. A bound on any slice using earlier times

For $s\le1/2$ use $0<d\le1/4$. All earlier times in the following averages have parameter $s+r$ with $0\le r\le d$. We claim
$$
 \begin{split}
 \|n Z_0^2\|_2
   &\le C_*e^{CF(s)}
       \left(d^{-3/4} w_0(s+d)+
                    \int_0^d r^{-3/4} w_1(s+r)\,dr\right)^2,       \tag{13}\\
 U_i^P(s)&\le C_{*,i}e^{C_i F(s)}
       \left(d^{-3/2} w_i(s+d)+d^{-1/2}w_{i+1}(s+d)
                     +\int_0^d r^{-1/2}w_{i+2}(s+r)\,dr\right),   \tag{14}
 \end{split}
$$
where $U_i^P$ uses only this past. These are variants of the earlier-slice averages of [VacuumCumulativeContinuation, PR 1796](https://github.com/autonomy414941/truth-mines/blob/4be46f3b1/TruthMines/Results/VacuumCumulativeContinuation/README.md). Here they use only **causal** segments inside the past.

In the original coordinates take all the segments $r\mapsto (-(s+r),x+rv)$ with $|v|\le d_*=c_*e^{-F(s)}$ for a sufficiently small positive $c_*$. They are strictly past timelike by (4), since $F(s+r)\le F(s)$, and stay inside $P$ by the continuation argument of (10). Along a segment the absolute derivative of $Z_i$ is bounded almost everywhere by
$$
                 C_i A(s+r) Z_i + C n Z_{i+1}.
$$
This follows from metric compatibility and (5), using $|\dot q|_G\le\sqrt2 n$. Apply the integrating factor once for (13). For (14) apply it also to the next norm, between each intermediate $r$ and $d$ on the **same** segment. This gives the terms at $d$ and an integral with a gain of one power of $r$ by changing order. Use (4) on any coefficients $n$. Average over the indicated velocities. At fixed $r$ the Euclidean averaging operator on slice functions extended by zero is convolution with a probability density bounded by $C(d_* r)^{-3}$. It has $L^2$ to $L^2$, $L^4$ and $L^\infty$ bounds $1$, $C(d_* r)^{-3/4}$ and $C(d_* r)^{-3/2}$, respectively. Apply Minkowski's integral inequality and convert the norms by (4) to get (13) and (14).

## 5. All times at the first derivative

We emphasize a distinction in (9) and (13). The factor $e^{CF}$ in (13) would be too expensive on every slice. We will use (13) on time sets of very small measure. Their measure is estimated by **levels of $F$**, so even spikes of arbitrarily large amplitude and frequency are allowed.

Put
$$
     \lambda(s)=\mu^{-1} e^{-k F(s)},\qquad
     X(s)=B(s)/\lambda(s),\qquad \mu\ge4,                         \tag{15}
$$
with $k$ a large universal constant. Impose the running trial $w_1(r)\le X(r)$ for earlier slices $r\ge s$. Both $X,B$ are nondecreasing in the future direction. For $s\le1/2$ formula (13) with $d=\lambda(s)$ gives, on the trial,
$$
        \|n Z_0^2\|_2\le C_* e^{C F(s)}\lambda(s)^{1/2}X(s)^2.
                                                                    \tag{16}
$$
The constant in this exponent is independent of $k$ and $\mu$. At a good time (9) instead gives $\|n Z_0^2\|_2\le C A(s) X(s)$ with **universal** coefficient.

Consider a band $m\le F(s)<m+1$ for an integer $m\ge0$. There
$$
 \Delta(s)\le d_m=C_*\mu^{-1} e^{-k m+(m+1)/2}.
$$
The part of this band where (8) fails has time measure at most $C_\kappa d_m$. Here are the three estimates.

* The final portion $s-b\le\Delta$ costs at most $d_m$.
* Where $A(s)\Delta>\kappa$, use $\int_{\{m\le F<m+1\}} A\le1$, by monotonicity and absolute continuity on compact intervals.
* Divide $[m,m+1)$ into at most $1+2/\kappa$ intervals of width at most $\kappa/2$. For each, its preimage is an interval, with total variation of $F$ at most $\kappa/2$. If $s-\Delta>b$ and $\int_{s-\Delta}^s A>\kappa$, then $s$ is within $d_m$ of the **later** end in physical time of that preimage. No count of the individual peaks of $A$ is involved.

Divide the $j=1$ inequality of (6) by $X$. More precisely, for $z=w_1/X$ it gives on the trial
$$
   -z'(s)\le -(k+c_0-C_1) A(s) z(s)+ C_2 A(s)
        +\mathbf 1_{\rm bad}(s) C_* e^{C_3F(s)}\lambda(s)^{-1/2}. \tag{17}
$$
$C_1,C_2,C_3$ are universal. The last term uses (16) and $B=B_0 e^{c_0F}$. Integrating just this term on the bad part of the band costs at most
$$
        C_* \mu^{-1/2}
        \exp\!\left(-k m+(m+1)/2+(C_3+k/2)(m+1)\right).          \tag{18}
$$
First choose $k$ universal so $k/2>C_3+2$ and $k+c_0-C_1>4C_2+1$. Then choose $\mu$ large enough for the sum of (18) to be at most $1/4$ and for $z\le1/4$ on the regular portion $s\ge1/2$. The latter follows from compactness of $[1/2,1]\times K$ in the coordinates. The choices are independent of the event $y$. Solving (17) by the integrating factor, the middle term contributes at most $C_2/(k+c_0-C_1)<1/4$. Thus $z\le3/4$ on the trial, excluding a first contact with one. This proves
$$
                        w_1(s)\le C_*e^{C F(s)} .                  \tag{19}
$$
The argument works on every compact strip and does not assume a finite integral down to zero. In particular the future-looking condition in (8) uses no extra norm on the interval after the time in (19). If that condition fails there, its full cost is included in the band estimate.

## 6. Higher derivatives

Proceed by induction. Suppose (19) with order-dependent constants holds up to $j-1$, $j\ge2$. Formula (14) with fixed $d=1/4$ supplies (2) on $P$ through order $j-3$ if $j\ge3$. Put
$$
                      W(s)=1+\sup_{s\le r\le1}w_j(r).
$$
To bound $U_{j-2}^P(s)$ apply (14) with $d=W(s)^{-1/2}/4$. The first two norms on its right are covered by the induction hypothesis, and the integral is bounded by $2\sqrt d\,W(s)$. Allowing for the initial regular strip gives
$$
             U_{j-2}^P(s)\le C_{*,j}e^{C_j F(s)} W(s)^{3/4}.
$$
In each product in (6) take the smaller derivative order in supremum. Its order is at most $j-2$ even when $j=2$. The other order is covered in $L^2$, and $n$ by (4). The integrating factor for (6), monotonicity of $F,W$ and time length at most one now give, for every $r\ge s$,
$$
              w_j(r)\le C_{*,j} e^{C_j F(s)} W(s)^{3/4}.
$$
Take the supremum and divide by $W(s)^{3/4}$, which is finite for $s>b$. This proves the energy induction at order $j$. Finally use (14) at fixed length for each desired pointwise bound. Evaluation at the original event by continuity, as explained in §1, proves Theorem 1. $\square$

The exponential bounds are in the normal frame of the splitting. The coefficient in the exponent can grow with order. For the continuation argument one must avoid taking an infimum of the allowed logarithmic rates over infinitely many derivative orders. The [next proof](past-log-threshold.md) first uses only a fixed finite number of them. The high orders are then controlled with an observer transported in the time direction.

This estimate uses the spatial derivatives in (3), both in the normalized coordinate comparison and as a primitive in (11). Replacing the variation by the normal deformation alone would require another argument. The theorem is a curvature estimate in a past. It makes no claim of smooth continuation of the chosen coordinates.
