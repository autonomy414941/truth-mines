# The same directional limit for free fall and the actual incoming dependence boundary

**Paper theorem for audit.** We identify the precise limiting shortest affine length on the boundaries used in [Christodoulou A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf), for the initial coordinate balls. The lengths stop at a loss of the generator property, including a competing arrival. On the original rim normalization, the limit is **one half** of the limiting shortest observer duration for the observer specified below. More precisely the two tests have the same directional lower epigraph after normalization. This also holds for arbitrary bounded choices of timelike starting velocities, with recovery on common expanding disks. The conclusion allows finite limits.

Use the smooth four-dimensional vacuum setup, known exterior and notation of DurationProfiles.md §§1–2. Assume its (1), the signed electric primitive decay $O_D(v^{-\beta})$, $1/2<\beta\le1$, on only existing prefixes of the unit geodesics from $T_o=e_4+e_3/4$ on the late reference cone $C_0$. Take $\alpha'$ with $1/2<\alpha'<\beta$ and the sufficiently small exterior loss of that note. Write $S_R=C_0\cap\{v=R\}$, $\theta=\Theta(q)$ for the incoming angular marking, and $D_*(\theta)\in(0,\infty]$ for the lower semicontinuous profile of Theorem 1 there.

## 1. Statement and normalization

At $q\in S_R$ let $\ell(q)$ be the supremum of affine lengths **after crossing** during which the incoming generator with velocity $e_3$ at the crossing remains on the future dependence boundary of the initial ball with rim $w=R$. Write $\ell_\Sigma(q)$ for the length with initial tangent $T_\Sigma-N_\Sigma$ at the rim, and let $L(q,U)$ be the maximal proper time of the geodesic from $q$ with unit future timelike tangent $U$. Define
$$
    c(q,U)=-\mathbf g(V,U)/\chi(q),\qquad
    V=-\nabla u,\qquad \chi=-\mathbf g(T_o,V)=1/(4\Omega^2).
$$
It equals one on $T_o$ and four on $e_3$ using the same linear form. It is the initial differential $dh$ in the observer coordinates $F(h,q)$ of DurationProfiles.md.

**Theorem.** Fix $1\le K<\infty$ and allow all $U$ with $-\mathbf g(T_o,U)\le K$.

1. Along any sequence $R\to\infty$, $q\in S_R$, $\Theta(q)\to\theta$, and any such velocities,
$$
      \liminf 4\ell(q)\ge D_*(\theta),\qquad
                \liminf c(q,U)L(q,U)\ge D_*(\theta).                \tag{1}
$$
2. For any $\theta$ with $D_*(\theta)<\infty$ and every $\epsilon>0$, **every** sufficiently late $S_R$ has a physical metric disk of radius $c_{\epsilon,K,\theta} R^{\alpha'/2}$ with center marking tending to $\theta$, on which simultaneously
$$
           4\ell(q)\le D_*(\theta)+\epsilon,\qquad
          c(q,U)L(q,U)\le D_*(\theta)+\epsilon
                    \quad\text{for all the indicated }U .          \tag{2}
$$
3. Hence $4\ell$, $2\ell_\Sigma$ and the normalized durations of any selections of the velocities all $\Gamma$-converge in this marking to $D_*$. In particular
$$
 \boxed{\displaystyle
 \lim_{R\to\infty}\inf_{q\in S_R}\ell_\Sigma(q)
     =\tfrac12\min_{\theta\in S^2}D_*(\theta)
     =\tfrac12\lim_{R\to\infty}\min_{q\in S_R}L(q,T_o).
 }                                                                    \tag{3}
$$
The same correspondence holds for infima weighted by any continuous strictly positive function of the marked direction. On any compact angular region where a prescribed continuous target is strictly below $D_*$, the lower bounds up to that target eventually hold uniformly.

The factor in (3) follows from $-\nabla v=N_\Sigma(w)(T_\Sigma-N_\Sigma)$ initially. In fact $e_3=-2\nabla v$ is affine and
$$
            \ell_\Sigma=2 N_\Sigma(w)_{\rm rim}\ \ell,\qquad
                       N_\Sigma(w)_{\rm rim}=1+o(1)
$$
uniformly by the initial asymptotics. Thus the minimum profile is infinite precisely when the full A26 generator test with this reference succeeds on all sufficiently large initial balls for each length, also precisely when it succeeds along arbitrarily late balls for each length. We make no necessity assertion here for a test allowing arbitrary nonspherical initial domains.

## 2. Interior estimates on variable heights

We first justify a localization in the earlier fixed-width arguments. Fix a smooth positive function $b$ on the marked sphere, $b<D_*$ everywhere. Choose several successively slightly larger smooth heights still strictly below $D_*$, using compactness. All estimates below through $h\le b(\Theta)$ can be obtained with such fixed margins. On the late positive region DurationProfiles.md Theorem 2 gives the embedding and the full causal comparisons. The proof there provides past containment between successive profiles for the weighted delay $h/b(\Theta)$. On positive observer times we have
$$
     T=\partial_h,\quad -T^\flat=d\tau=dh+d\bar v/2,\qquad
                   |\nabla T|_{G_T}\le C R^{-\alpha'}              \tag{4}
$$
on each fixed physical range of labels about $S_R$. In particular the time $\tau$ is an actual spacetime function there. Use on the negative side the same smooth extension as in FreeFall.md §3 and FixedWidths.md §2. We only use the exact formula for $d\tau$ on the positive side.

Fix $1/2<\alpha<\alpha'$ satisfying the exponents in DurationProfiles.md §5. Set $s=R^\alpha$, $q_0=(1-\alpha)/\alpha<1$. On every fixed-size packet of crossing labels and through the indicated heights, including a fixed negative interval in the extended chart, we have
$$
   |\mathrm{Riem}|_{G_T}\le M_R=\exp(C(1+R^{1-\alpha})),\qquad
   |\nabla E|_{G_T}\le C\big(s^{-1+e}+s^{-1}\log(2+s M_R)\big)       \tag{5}
$$
for one smooth orthonormal frame $E$ starting with $T$ on the packet, where $e>0$ is sufficiently small as in that §5. The constants can depend on the fixed heights and sizes. In particular the frame derivative tends to zero.

Here are details of the margin issue in (5).

* For curvature use the causal cutoff and ObserverEnergy.md estimate of ExteriorDelay.md §§5–6 and FixedWidths.md §5. In the observer variables use a bump in $|\bar v-R|$ supported on a slightly larger fixed interval and a height bump supported through a slightly larger profile. It can equal one through the desired region with a fixed positive margin and include any fixed negative interval. The physical derivatives are bounded independently of $R$ because $|d_{S_R}\Theta|\le C/R$, $|e_4\Theta|\le C R^{-1-\nu}$ and the flow metric is comparable. Apply the weighted loss estimate of DurationProfiles.md §5 to the positive part of the support, using the next larger profile. It confines the past to the same fixed positive-side height range and away from the upper edge down to a fixed bottom. One may use there the piecewise time $f$ of FixedWidths.md (3), which on the positive side differs from $2\tau$ by a bounded amount with uniform causal speed comparisons. The known-side cutoff and bottom estimates of ExteriorDelay.md §§5–6 are unchanged. The flow-shift proof for the causal supremum uses just a positive margin on each compact truncated support and a derivative bound on the original bump. Thus the same estimate (8) of FixedWidths.md follows on this region. The physical balls for passing from the energy bound to a pointwise estimate may have any sufficiently small fixed positive radius, chosen after the margins.
* For the frame, use the HalfBox.md chart of VisibleInterior.md §2.1 with top prescribed by the enlarged proper-time profile. In physical units a single chart contains the packet with a fixed positive distance from its boundary by uniform bi-Lipschitz comparison. It need not contain a ball about the crossing whose radius is the packet diameter. The bounds of FixedWidths.md (9) still hold on the part used. In that §6 correction of the frame connection first multiply the coordinate connection by a smooth cutoff equal to one near the packet and vanishing in a neighborhood of the chart edge. Extend it by zero to an ordinary Euclidean ball of fixed larger size containing the image of the packet with fixed margin. This keeps the $L^{4/e}$ smallness used in the Dirichlet contraction. Now on smaller neighborhoods of the packet the original curl equation is valid with the actual curvature, since the cutoff was one there. Apply the localized Newton estimates of that section on balls of a fixed small radius about evaluation points. All derivative costs of these local cutoffs are fixed. This gives the second bound of (5) on the entire packet with the **same** corrected frame, with no use of curvature beyond the larger profile.

The estimates allow a packet as wide in the tangential labels as any fixed constant. In particular in (5) one can choose a single frame containing an observer segment, a bounded-time transverse geodesic and short paths on the crossing cut, as long as they lie in the bounded region with the stated margins.

## 3. The motion of individual geodesics

On the positive observer chart the metric in physical labels transported by $e_4$ from $S_R$ satisfies
$$
 \mathbf g=-dh^2-dh\,d\bar v+\gamma_{AB}(\bar v,y)dy^A dy^B
                         +O(R^{-\alpha'})(d\bar v,dy)^2             \tag{6}
$$
in quadratic form notation on fixed ranges. This is (4) and integration of the Lie derivative, as in VisibleInterior.md §4. Here the angular metric is uniformly comparable in physical coordinates. In particular $dh$ has time component one on $T$ and spatial norm $1+O(R^{-\alpha'})$ in its rest frame.

Consider the incoming normal with initial velocity $P=e_3$ at $q\in S_R$ and a unit timelike geodesic with initial velocity $U$ as in §1. Use affine parameter $l$ starting at zero at $q$ for either. Along either lifted path the energy $a_1=-\mathbf g(T,\dot\gamma)$ stays within $O(R^{-\alpha'})$ of its initial value, on bounded intervals inside the chart. Indeed $|a_1'|\le C R^{-\alpha'}a_1^2$, and the initial value is two or at most $K$. Velocity components in fixed label coordinates are bounded. The initially transverse future paths cannot return to $C_0$ at positive parameter by achronality and the corner shortcut along an outgoing generator. The coordinate displacement from the initial label is $O(1)$, by first exit in charts of a sufficiently large fixed size. These observations include affine continuability on an interval if the proposed path stays a fixed distance below the available top.

In these regions we have more precisely
$$
 \begin{aligned}
  h'(l)&=4+o(1) &&\text{on the incoming normal},\\
  h'(l)&=c(q,U)+o(1) &&\text{on the timelike geodesic}.
 \end{aligned}                                                        \tag{7}
$$
Indeed compare the geodesic velocity components in the frame of (5) to their initial values. They change by $o(1)$ on the bounded interval. Compare also the components of the label vector $\partial_{\bar v}$ at the indicated endpoint with its initial components. At $h=0$ this vector is $e_4$. Its components change by $o(1)$ along a bounded crossing path by the exterior derivative estimate and (5). On the observer line $\nabla_T\partial_{\bar v}=\nabla_{\partial_{\bar v}}T$ is small by (4), so the same holds on the vertical part. Now (6) gives $dh=-2\mathbf g(\partial_{\bar v},\cdot)+O(R^{-\alpha'})$ in these coordinates. This proves (7). For $P$ it gives additionally $d\bar v/dl=-4+o(1)$ by (4), and hence $|dy/dl|=o(1)$ by nullity in (6).

The initial value $c(q,U)$ lies in $[K-\sqrt{K^2-1},2K]$ since $dh$ is initially null with time component one. Thus on any target strictly inside the profile, (7) and continuation with a larger profile give existence through all normalized times up to that target for the individual geodesics. The marked direction varies by $o(1)$ on their bounded length by §2. This proves the timelike lower bound in (1), using smooth target heights approaching $D_*(\theta)$ from below in a neighborhood of the specified direction. We next check the boundary property for the incoming geodesics.

## 4. Absence of focal points on a variable interval

Write $p=P/a_1$, with $P$ now the affine velocity along each normal. Let $t$ measure the parameter of $p$ from the crossing. On the positive side $t=\tau-R/2$ exactly, by (4). Also $dh/dt=2+o(1)$ by (7). Let $b(\theta)$ be any smooth positive target strictly below $D_*$. Use estimates from §§2–3 with a slightly larger target so that the individual rays through
$$
                       0\le t\le b(\Theta(q))/2                     \tag{8}
$$
have a fixed margin. Include a fixed negative interval on the known side. We show that the screen second form $C$ of $p$ has norm $o(1)$ throughout (8) and the ray map remains immersive. We give details for the varying upper endpoint since applying a result with one time interval for every label could otherwise truncate the conclusion.

On $S_R$ set $b_q=b(\Theta(q))$. In a bootstrap through $t=\zeta b_q$, $0\le\zeta\le1/2$, take the lower endpoint $t=-D b_q$ for fixed $D$ large enough that $D\inf b_q\ge 8$. Choose
$$
       0<k_0<\min(1/2,1-q_0),\qquad B_*=s^{-k_0}.
$$
Assume immersion and $|C|\le B_*$ up to the current endpoint. The estimates on the negative interval, initial angular derivatives of the two null normals and angular half-Hölder norm of the initial affine trace are $O(R^{-1+\xi})$ on unit packets by the exterior estimates used in SquareRootCollar.md §4. All these are $O(1/s)$. Equations (4)–(5) give observer derivative $O(1/s)$ and one frame over any required fixed packet with derivative $o(B_*)$, since $\log M_R=O(s^{q_0})$. Use the frame construction also on the known-side portion. The usual transported variations at fixed $t$ stay bounded in $G_T$ and the cut metric changes by a relative $O(B_*)$, using
$$
       |\nabla_Yp|_{G_T}\le C(B_*+1/s)|Y|_{G_T}
$$
on tangential fields, by normalization and the definition of $C$. At the upper endpoints one uses the smooth individual ray map, so that derivatives at fixed parameter are defined also by continuation past an individual endpoint.

Here is the coordinate change needed in the three-variable shear calculation of TangentialShear.md §§4–6 and SquareRootCollar.md §4. For a packet with initial center $q_c$ retain its angular coordinates $z$ and its screen frame. Use
$$
         \widehat t=t\, b_{q_c}/b_q,\qquad
                     \widehat I=[-D b_{q_c},\,\zeta b_{q_c}] .
$$
All labels in this packet have this same interval. On a fixed packet the derivative matrix of the change and its inverse differ from the identity by $O(R^{-1})$ because $|d_{S_R}b_q|\le C/R$ and the angular coordinates have uniform metric comparison. In particular the coframe and volume-density approximations of TangentialShear.md (8) retain their $O(B_*)$ errors. The divergence bounds for vector fields with respect to the actual coframe density are invariant under the change of parameters. The vector $p$ has just a time component $b_{q_c}/b_q$ and the product of this component with the transformed density equals the old density. Thus the weak-equation calculation there, multiplying by the density and putting coefficient errors inside the flux **after subtracting constants**, gives its (9)–(10) in $(\widehat t,z)$ with the same bounds up to constants. In particular the spatial flux in the time equation alone stays $O(1/s)$ with the observer divergence representation of curvature. For clarity these computations can be performed locally in the original variables at each point before change of coordinates. The only possible edge term is avoided by doing the reflection after the change, at constant $\widehat t$. No second derivative of $b_q$ enters.

The trace equation in these parameters is
$$
       \partial_{\widehat t}(a_1\operatorname{tr} C)
                 =-(b_q/b_{q_c})a_1 |C|^2 .
$$
The new bounded factor has oscillation $O(r/R)$ on a disk of radius $r\le1$. For the corresponding angular variation of $a_1$ use either $O(1/s)$ from transport and its initial value, or $O((1+M_R)r)$ from the curvature commutator along the ray. For the latter, differentiating the parallel velocity $P$ in an angular direction at fixed $\widehat t$ adds only a multiple of $\nabla_p P=0$ to the fixed-$t$ derivative. The variation of $T$ costs $O(1/s)$ times the length of that variation. This verifies the oscillation estimate through the changed endpoints.

Consequently, writing $E(r),L_b(r)$ for the supremum of root mean square oscillations of the two trace-free components and of the trace on the centered cylinders of radii at most $r$ truncated to $\widehat I$ respectively, the estimates (10) of SquareRootCollar.md apply:
$$
 \begin{aligned}
  L_b(r)&\le C\left(B_* E(r)+B_*^2 r+
                         \min(s^{-1},M_R^4 r^{1/2})\right),\\
  E(\rho_0 r)&\le\tfrac12 E(r)+C\left(B_*^2 r+
                         \min(s^{-1},M_R^6 r^{1/2})\right).
 \end{aligned}                                                       \tag{9}
$$
One uses the same coordinates and frame for a center at all times and scales. Each coframe estimate used for this purpose follows by transport from $t=0$ up to each parameter separately, including at labels with different physical upper endpoints. Angular comparisons in a packet can be taken along fixed $\widehat t$, where all its labels are available. The reflection and Newton estimates of TangentialShear.md §5 therefore have exactly the same cylinder shapes, with a uniform lower interval length on account of the negative segment. As in §6 there, at any fixed small angular scale an angular bump average of the trace-free components is $O_{r}(s^{-1}+B_*^2)$ by the time equation, whose spatial flux bound was checked above. The sum of the minima in (9) over $r=\rho_0^j$ is $O(s^{-1}(1+\log(s M_R)))=o(B_*)$. Telescoping the means from a sufficiently small fixed scale gives an improvement to $|C|\le B_*/2$ just as in SquareRootCollar.md §4. The metric comparison prevents a first loss of immersion. Compactness of the initial sphere and continuation in $\zeta$ prove the claim.

## 5. Excluding a competing arrival

Apply the previous section with an upper target $b_1$ slightly larger than the desired smooth $b$, keeping all heights strictly below $D_*$. We claim the normal stays on its actual dependence boundary through $t=b_q/2$. Suppose there is a last boundary point in that range. Any other boundary arrival is by an incoming normal from the same initial rim. This is the first-variation characterization recalled in ExteriorDelay.md §8, using compactness of the initial shadow and closedness of the causal relation. Such a normal crosses at some $q'\in S_R$ before any proposed meeting on the positive side. At $t=0$ uniqueness is already known from the optical exterior.

By the full lift of DurationProfiles.md §5, the second segment to the meeting has a lift from $q'$ with the same endpoint parameters as the first, staying inside a slightly larger available profile. Its $t$ length is the very same $t$, since $\tau$ increases at rate one in this parameter and initially equals $R/2$ on all of $S_R$. Hence its label displacement is bounded by (4). Both initial labels lie in the same physical chart a bounded distance apart, by the uniform coordinate speed and first exit. It follows that the common time is within $t\le b_1(\Theta(q'))/2$ for large $R$, with a fixed margin, as it is also for all labels a bounded distance from $q$. Thus both belong to the immersed family just constructed. By (7) and the angular speed conclusion there, their **initial** angular separation must even be $o(1)$ in physical coordinates.

To exclude distinct labels that close, consider the map at fixed $t$ from a fixed small initial angular disk about $q$ to its endpoint angular labels $y$, dropping $\bar v$ in the $\tau$ slice. Both its differential and inverse differential are bounded uniformly. Indeed the variation $Y$ of the ray map has $d\tau(Y)=0$, $\mathbf g(Y,p)=0$ and length comparable to the initial length in the slice by the cut metric comparison. The dropped direction is the span of $\partial_{\bar v}-T/2$. Its pairing with $p$ is $-1/2+o(1)$ by (6)–(7), since $\mathbf g(p,T)=-1$. The ray is therefore uniformly transverse to the degeneracy of that projection on the two-dimensional variation plane. Equivalently a vector in the plane with small projected components has small remaining component by the pairing equation. The comparison in (6) gives the asserted differential bounds.

Lift radial lines in the image by the inverse differential, constructing an inverse branch over a ball of fixed smaller radius with the chosen initial label at its center. The lifts stay in the initial disk by the uniform inverse bound. The segment joining the two proposed initial labels projects within this image ball for large $R$, by its $o(1)$ length and the differential bound. By local uniqueness it must coincide with the inverse branch applied to that projection. Equal final projections give identical initial labels. This excludes a competing arrival.

Finally, no unique regular boundary arrival can be the last one. Nearby boundary points have generators on the same local immersed branch. Otherwise take a sequence tending to this point and pass to a limiting generator in the compact causal slab from the rim to a common later point. A smooth temporal function and integration of the geodesic energy bound on that slab control the velocities and reciprocal time speeds in the initial normalization. The limit must be the unique arrival, contradicting escape from the local branch by smooth geodesic dependence. The boundary and the immersed branch are both local graphs along timelike lines, so the inclusion forces local equality. This is the compact-slab argument of ExteriorDelay.md §8. It proves the claim.

Since $dt/dl=2+o(1)$ on the bounded intervals, $4\ell(q)\ge b_q-o(1)$ uniformly. Taking smooth positive profiles strictly below $D_*$ and arbitrarily close at any given direction proves the remaining part of (1).

## 6. A common recovery disk

Fix $D_*(\theta)=d<\infty$ and $\epsilon>0$. We first give a uniform implication near $\theta$ for starts at large $R$. If either
$$
               4\ell(q)> d+\epsilon
       \qquad\text{or}\qquad c(q,U)L(q,U)> d+\epsilon               \tag{10}
$$
for any of the allowed $U$, then there is an **existing** observer endpoint with
$$
                h\ge d+2\delta,\qquad
           |\bar v-R|+|y-y(q)|\le C_{d,\epsilon,K}                 \tag{11}
$$
in the transported physical label coordinates, for some fixed $\delta>0$. The height is bounded above by another fixed constant.

For the first alternative take the true generator segment of affine length $(d+\epsilon/2)/4$. Equation (14) of SparseDurations.md gives $h=d+\epsilon/2+o(1)$ and the bounded label displacement. This upper test uses the fact that a timelike arrival from a larger initial sphere would contradict the generator property. It does **not** assume that an interval of this length is covered by an already embedded observer region. In the second alternative take the unit geodesic up to proper time $(d+\epsilon/2)/c(q,U)$. In either argument the segment lifts on the open parameter set of existing observers by SparseDurations.md §§6–7. For clarity, the energy bound following (6) of the present paper holds on the existing prefixes of this lift by the local estimate (4) even before global injectivity. With bounded initial energy and bounded proposed length, the lift has bounded speed and bounded displacements. If it stopped at a missing point of the parameter domain, the generating observer segments would lie in the compact causal diamond from a compact set of starts to the actual endpoint of the given geodesic. Ordinary continuation of the observer family gives a local lift past that point. A return to the initial face has already been excluded.

For the second alternative we need the sharp normalization in (11) even though a frame as in (5) need not be available on this entire lifted geodesic. Choose $\delta>0$ sufficiently small that $4\delta<d$, $4\delta<\epsilon/2$ and $4\delta<\epsilon/(16K^2)$. A smooth target strictly below $D_*$ can be chosen above $d-\delta$ in a neighborhood of $\theta$. Up to proper time $(d-2\delta)/c(q,U)$ use (7) in this target region. This gives $h=d-2\delta+o(1)$ there. For the remaining time the boost is at most $2K$ on the lift by (4). Even in the absence of a controlled frame, (6) and the unit timelike condition imply
$$
   dh(\dot\gamma)\ge a_1-(1+O(R^{-\alpha'}))\sqrt{a_1^2-1}
                           \ge 1/(4K)-o(1).
$$
The remaining proper time is at least $\epsilon/(4K)$. Thus (11) follows for both alternatives with this choice of $\delta$.

Let $R'=R-\eta R^{\alpha'}$ for a small fixed $\eta>0$. By the recovery assertion of DurationProfiles.md Theorem 1 there are $q'\in S_{R'}$ for all sufficiently large $R$ with
$$
           \Theta(q')\to\theta,\qquad L(q',T_o)<d+\delta/2 .
$$
Take the disk on $S_R$ centered at the $e_4$ transport of $q'$ with radius $\kappa R^{\alpha'/2}$, $\kappa>0$ to be chosen. Its marking converges uniformly to $\theta$ by DurationProfiles.md §2. Thus (11) would apply to any violation of (2) on this disk.

From the label of such an endpoint interpolate linearly backwards to $q'$ in the transported angular coordinates with $\bar v$ as parameter. The physical angular speed is bounded by
$$
          a_0=\frac{C(\kappa R^{\alpha'/2}+1)}{\eta R^{\alpha'}}.
$$
The coordinate disks and comparisons through this label interval are available by (6) and the exterior estimates for $\alpha'<1-\xi$. Give the path proper-time slope $dh/d\bar v=C'(R^{-\alpha'}+a_0^2)$. For a sufficiently large fixed $C'$ this is strictly future timelike wherever defined, by (6), with the sign also given by $d\tau$. The loss back to $q'$ is at most
$$
                      C''(\eta+\kappa^2/\eta)+o(1).
$$
Choose $\eta$ small, then $\kappa$ small to make this less than $\delta$. Pullback past continuation forces an available observer point at $q'$ of height at least $d+\delta$, a contradiction. This proves (2). Neither the disks nor the choice of their centers depends on an initial velocity selection.

For $\Gamma$-convergence take $\epsilon\downarrow0$ by a diagonal choice over all sufficiently large real radii, using (1) with the centers in (2). At $D_*=\infty$ the lower bound suffices. The convergence of the infima, including with fixed positive continuous weights, follows by compactness of the direction sphere, taking approximate minimizers and using the recovery assertion. The conversion at the rim gives (3).

**Limit of the statement.** This identifies a necessary and sufficient test on late initial balls under (1) of DurationProfiles.md. It gives no decay theorem for the signed tides for generic data and no proof that the common limit must be infinite. A short true boundary has a specific meaning here. Its null geodesic could still exist past a focal point or a crossover.
